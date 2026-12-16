"""A deterministic, checked name table and a bounded numeric JSON bridge."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import unicodedata

import public_pin

ROOT = public_pin.ROOT
BIN = ROOT / ".lake/build/bin" / ("transfer_audit.exe" if os.name == "nt" else "transfer_audit")
AXIOMS = ["propext", "Quot.sound"]
SIDES = ["supports", "opposes"]
SCHEMA = "target-audit/3"
MAX_BYTES = 2_000_000
INVENTORY = re.compile(r"inventory (\w+) (\d+) constants (\d+) written theorems"
                       r" \| none (\d+) ext (\d+) quot (\d+) both (\d+)")
THEOREM = re.compile(r"(?m)^[ \t]*(?:private |protected )?theorem\s")


def runtime():
    if (sys.version_info < (3, 12) or not __debug__ or not sys.flags.isolated
            or not sys.dont_write_bytecode):
        raise RuntimeError("Use Python 3.12 or newer with -I -B and assertions enabled")


def expect(condition, message):
    if not condition:
        raise ValueError(message)


def canonical(obj):
    return json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)


def strict_load(text):
    def object_from(pairs):
        d = dict(pairs)
        expect(len(pairs) == len(d), "duplicate JSON key")
        return d

    def invalid(_):
        raise ValueError("non-finite number or float")

    return json.loads(text, object_pairs_hook=object_from, parse_constant=invalid, parse_float=invalid)


def read_json(path):
    with Path(path).open("rb") as f:
        raw = f.read(MAX_BYTES + 1)
    expect(len(raw) <= MAX_BYTES, "file exceeds 2 MB")
    return strict_load(raw.decode("utf-8-sig"))


def fields(obj, keys, where):
    expect(type(obj) is dict and set(obj) == set(keys.split()), f"expected {keys} in {where}")


def seq(xs, lo, hi, where):
    expect(type(xs) is list and lo <= len(xs) <= hi, f"{where} needs {lo}..{hi} entries")
    return xs


def name(s):
    expect(type(s) is str and 1 <= len(s) <= 144 and s.strip() == s and s.isprintable()
           and unicodedata.normalize("NFC", s) == s, "invalid name (use printable, trimmed NFC text)")
    return s


def distinct(names, where):
    expect(len(names) == len({s.casefold() for s in names}), f"duplicate name in {where}")


def labels(xs, limit, where, keys, minimum=2):
    for x in seq(xs, minimum, limit, where):
        fields(x, keys, where)
    out = [name(x["name"]) for x in xs]
    distinct(out, where)
    return out


def side(s):
    expect(s in SIDES, "unknown side")
    return SIDES.index(s)


def counted(xs):
    return [len(xs), *xs]


class Table:
    """Map declarations to ordinal indices. Text, hashes and private IDs never enter Lean."""

    def __init__(self, obj):
        fields(obj, "schema horizon factors common_rules readings actions target retained_readings", "policy")
        expect(obj["schema"] == SCHEMA, "unsupported schema")
        h = obj["horizon"]
        expect(type(h) is int and h in (1, 2), "horizon must be 1 or 2")
        fs, rs, actions, target = (obj[k] for k in ("factors", "readings", "actions", "target"))
        self.factors = labels(fs, 128, "factors", "name side")
        self.readings = labels(rs, 64, "readings", "name rules")
        self.actions = labels(actions, 16, "actions", "name factors", minimum=1)
        fields(target, "name factors side", "target")
        self.target = name(target["name"])
        self.horizon = h
        sides = [side(x["side"]) for x in fs]
        factor_ids = {s: i for i, s in enumerate(self.factors)}

        def fid(s):
            expect(name(s) in factor_ids, "unknown factor")
            return factor_ids[s]

        def scenario(x):
            ids = [fid(s) for s in seq(x["factors"], 2, 24, "scenario")]
            expect(len(set(ids)) == len(ids), "duplicate scenario factor")
            expect({sides[i] for i in ids} == {0, 1}, "both sides required in each scenario")
            return counted(ids)

        def rules(xs):
            result = []
            for pair in seq(xs, 0, 128, "rules"):
                fields(pair, "prevails over", "rule")
                w, l = fid(pair["prevails"]), fid(pair["over"])
                expect(sides[w] != sides[l], "a ruling must compare opposing sides")
                result.append((w, l))
            return result

        common = rules(obj["common_rules"])
        self.books = []
        wire = [h, *counted(sides), side(target["side"]), *scenario(target), len(actions)]
        for action in actions:
            wire.extend(scenario(action))
        wire.append(len(rs))
        for reading in rs:
            book = common + rules(reading["rules"])
            expect(len(book) <= 128 and len(set(book)) == len(book), "oversized or duplicate rule book")
            expect(not (set(book) & {(l, w) for w, l in book}), "inconsistent reading")
            self.books.append(book)
            wire.append(len(book))
            for pair in book:
                wire.extend(pair)
        kept = [name(s) for s in seq(obj["retained_readings"], 1, len(rs), "retained_readings")]
        distinct(kept, "retained_readings")
        expect(set(kept) <= set(self.readings), "unknown retained reading")
        self.kept = [self.readings.index(s) for s in kept]
        self.wire = wire + counted(self.kept)
        self.sha256 = hashlib.sha256(canonical(obj).encode()).hexdigest()

    def plan(self, wire):
        tokens = iter(wire)

        def read(n):
            if n == 0 or next(tokens) == 0:
                return []
            action = self.actions[next(tokens)]
            branches = [{"ruling": self.factors[next(tokens)], "then": read(n - 1)}
                        for _ in range(next(tokens))]
            return [{"action": action, "branches": branches}]

        tree = read(self.horizon)
        expect(next(tokens, None) is None and self.encode(tree) == wire, "plan did not round trip")
        return tree

    def encode(self, tree):
        def visit(a, n):
            if n == 0:
                expect(a == [], "advice beyond horizon")
                return []
            seq(a, 0, 1, "plan")
            if not a:
                return [0]
            row = a[0]
            fields(row, "action branches", "advice")
            cols = seq(row["branches"], 1, 24, "branches")
            result = [1, self.actions.index(name(row["action"])), len(cols)]
            for col in cols:
                fields(col, "ruling then", "branch")
                result.append(self.factors.index(name(col["ruling"])))
                result.extend(visit(col["then"], n - 1))
            return result

        return visit(tree, self.horizon)

    def fault(self, fault):
        why, path, ids = fault
        reasons = ["target unmet", "premature stop", "opening unavailable", "unlisted ruling"]
        route = [(self.factors if i % 2 else self.actions)[k] for i, k in enumerate(path)]
        return {"reason": reasons[why], "path": route, "surviving_readings": [self.readings[i] for i in ids]}


def build():
    """Use Lake's local path manifest, and require an inventory row for every Lean source."""
    public_pin.verify()
    env = os.environ.copy()
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_PACKAGES_DIR"):
        env.pop(key, None)
    env["LEAN_NUM_THREADS"] = "2"
    proc = subprocess.run(["lake", "build"], cwd=ROOT, env=env, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, encoding="utf-8", errors="replace", timeout=1800)
    if proc.returncode or not BIN.is_file():
        raise RuntimeError("Lean build failed\n" + proc.stdout[-1600:])
    expect("warning: lean/" not in proc.stdout.replace("\\", "/"), "warning in lean/")
    sources = {".".join(p.relative_to(ROOT / "lean").with_suffix("").parts): p
               for p in (ROOT / "lean").rglob("*.lean")}
    sources.pop("Inventory")
    audit = {row[0]: list(map(int, row[1:])) for row in INVENTORY.findall(proc.stdout)}
    expect(audit.keys() == sources.keys() and all(r[0] == sum(r[2:]) > 0 for r in audit.values()),
           "incomplete declaration inventory")
    # The kernel's count of hand-written theorems must match the source text.
    expect(all(len(THEOREM.findall(p.read_text(encoding="utf-8"))) == audit[m][1]
               for m, p in sources.items()), "written theorem count disagrees with sources")
    quoted = sorted(s[s.index("'"):] for s in proc.stdout.splitlines()
                    if s.startswith("info: lean") and "'" in s and "axioms" in s)
    reports = sum(p.read_text(encoding="utf-8").count("#print axioms ")
                  for p in (ROOT / "lean").rglob("*.lean"))
    expect(len(quoted) == reports > 0, "missing or invalid axiom report")
    return audit, quoted


class Engine:
    def __init__(self):
        runtime()
        self.inventory, self.quoted = build()
        self.declarations = sum(row[0] for row in self.inventory.values())
        self.written = sum(row[1] for row in self.inventory.values())

    def batch(self, rows, *, allow_rejection=False, timeout=300):
        expect(1 <= len(rows) <= 100_000, "batch out of range")
        payload = "".join(canonical(row) + "\n" for row in rows).encode("ascii")
        run = subprocess.run([BIN], input=payload, cwd=ROOT, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, timeout=timeout)
        if run.returncode or run.stderr:
            raise RuntimeError("native audit failed, code " + str(run.returncode))
        reply = run.stdout.splitlines()
        expect(len(reply) == len(rows), "truncated Lean receipt")
        records = [json.loads(line) for line in reply]
        if not allow_rejection:
            expect(None not in records, "Lean rejected input or certificate")
        return records
