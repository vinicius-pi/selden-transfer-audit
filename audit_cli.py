"""Plain JSON multi-reading transfer audit. See README.md for the input and bounds."""

import argparse
import json
from pathlib import Path
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from bridge import AXIOMS, Engine, Table, canonical, expect, public_pin, read_json, runtime

# Opcodes of the native line protocol, as listed in lean/AuditMain.lean.
AUDIT, REPLAY, EACH_READING, PROFILE, WINDOW = 1, 2, 3, 4, 5


def receipt(t, record, engine, individual):
    elapsed, (checks, each, affected, witness) = record
    safe, matching, shallow, sy, sx, dy, dx, menus = checks
    expect(safe == int(witness is None), "inconsistent receipt")
    expect(len(each) == len(t.readings), "incomplete panel")
    proof = None
    expect((individual is None) == (witness is None), "missing individual replay")
    if witness is not None:
        words, (passed, failed), why = witness
        expect([passed, failed] == [1, 0], "no replay separation")
        delta, by_reading = individual
        elapsed += delta
        expect(all(by_reading[i] == 1 for i in t.kept), "retained replay mismatch")
        proof = {
            "individual_accepts": dict(zip(t.readings, map(bool, by_reading), strict=True)),
            "plan": t.plan(words),
            "retained_accepts": bool(passed),
            "full_accepts": bool(failed),
            "first_failure": t.fault(why),
        }
    return {
        "schema": "target-audit-receipt/3",
        "public_pin": public_pin.PIN,
        "public_lock_sha256": public_pin.LOCK,
        "allowed_axioms": AXIOMS,
        "checked_declarations": engine.declarations,
        "policy_sha256": t.sha256,
        "horizon": t.horizon,
        "target": t.target,
        "retained_readings": [t.readings[i] for i in t.kept],
        "verdict": "SAFE" if safe else "UNSAFE",
        "one_step_transfer": "SAFE" if shallow else "UNSAFE",
        "root_reply_rates_equal": bool(matching),
        "root_menus_equal": bool(menus),
        "single_reading_can_win": dict(zip(t.readings, map(bool, each), strict=True)),
        "retained_can_win": bool(sy),
        "full_can_win": bool(sx),
        "retained_terminal": bool(dy),
        "full_terminal": bool(dx),
        "compromised_openings": [t.actions[i] for i in affected],
        "witness": proof,
        "lean_verification_ns": elapsed,
    }


def audit_many(objects, engine, *, chunk=128):
    """Same path for the terminal, the corpus and the regression controls."""
    out = []
    tables = [Table(x) for x in objects]
    for start in range(0, len(tables), chunk):
        group = tables[start:start + chunk]
        results = engine.batch([[AUDIT, *t.wire] for t in group])
        replay_rows = [[EACH_READING, *t.wire, *r[1][3][0]] for t, r in zip(group, results, strict=True)
                       if r[1][3] is not None]
        replays = iter(engine.batch(replay_rows) if replay_rows else [])
        for t, r in zip(group, results, strict=True):
            individual = next(replays) if r[1][3] is not None else None
            out.append(receipt(t, r, engine, individual))
        expect(next(replays, None) is None, "surplus replay")
    return out


def profiles(objects, engine):
    """A sufficient all-horizon condition and a certified subset of readings."""
    tables = [Table(x) for x in objects]
    records = []
    for start in range(0, len(tables), 32):
        records += engine.batch([[PROFILE, *t.wire] for t in tables[start:start + 32]])
    for t, (ns, (selected, matches)) in zip(tables, records, strict=True):
        expect(bool(selected) and selected == sorted(set(selected)), "invalid representative order")
        yield ns, {
            "retained_matches": bool(matches),
            "equivalent_representatives": [t.readings[i] for i in selected],
            "theorem": "SemanticProfile.compression_exact",
        }


def add_profiles(objects, docs, engine):
    for doc, (ns, info) in zip(docs, profiles(objects, engine), strict=True):
        expect(not info["retained_matches"] or doc["verdict"] == "SAFE", "contradictory profile proof")
        doc["lean_verification_ns"] += ns
        doc["profiles"] = info
    # The horizon test can prove equivalence even when full profiles differ.
    for policy, doc in zip(objects, docs, strict=True):
        elapsed, (ok,) = engine.batch([[WINDOW, *Table(policy).wire]])[0]
        info = doc["profiles"]
        expect(not info["retained_matches"] or ok, "joint and projected certificates disagree")
        expect(not ok or doc["verdict"] == "SAFE", "contradictory horizon proof")
        info.update(window_matches=bool(ok), window_theorem="MenuWindow.certified")
        doc["lean_verification_ns"] += elapsed
    return docs


def verify_many(objects, receipts, engine):
    """Parse the supplied advice and replay it in Lean before comparing fresh receipts."""
    rows = []
    for obj, doc in zip(objects, receipts, strict=True):
        t = Table(obj)
        expect(type(doc) is dict and t.sha256 == doc.get("policy_sha256"), "policy digest mismatch")
        if (w := doc.get("witness")) is not None:
            expect(type(w) is dict and "plan" in w, "invalid witness")
            rows.append([REPLAY, *t.wire, *t.encode(w["plan"])])
    for start in range(0, len(rows), 128):
        checked = engine.batch(rows[start:start + 128])
        expect(all(value == [1, 0] for _, value in checked), "failed literal replay")
    fresh = audit_many(objects, engine)
    marked = [i for i, r in enumerate(receipts) if "profiles" in r]
    if marked:
        add_profiles([objects[i] for i in marked], [fresh[i] for i in marked], engine)
    for original, now in zip(receipts, fresh, strict=True):
        ns = original.get("lean_verification_ns")
        expect(type(ns) is int and ns >= 0, "invalid run time")
        # Timings are observations, never part of the mathematical certificate.
        expect(canonical(original) == canonical(dict(now, lean_verification_ns=ns)), "receipt mismatch")
    return fresh


def render(doc):
    def yn(v):
        return "yes" if v else "no"

    def show_plan(a, pad):
        if not a:
            yield pad + "stop"
            return
        row = a[0]
        yield pad + row["action"]
        for branch in row["branches"]:
            label = pad + "  if " + branch["ruling"]
            if branch["then"]:
                yield label
                yield from show_plan(branch["then"], pad + "    ")
            else:
                yield label + " → stop"

    safe = doc["verdict"] == "SAFE"
    wins = doc["single_reading_can_win"]
    individually = sum(wins.values())
    steps = f'{doc["horizon"]} step' + ("" if doc["horizon"] == 1 else "s")
    if safe:
        banner = f"SAFE · every approval transfers at {steps}"
    else:
        banner = f"UNSAFE · approval does not transfer at {steps}"
        if doc["one_step_transfer"] == "SAFE" and doc["root_reply_rates_equal"]:
            banner += " · every 1-step check agrees"
    lines = [
        banner,
        f'{doc["target"]} | {doc["horizon"]} step(s)',
        f'{len(doc["retained_readings"])} retained → {len(wins)} full readings',
        f'One-step transfer {doc["one_step_transfer"]} | '
        f'root-menu equality {"SAFE (equal rates)" if doc["root_reply_rates_equal"] else "DIFFERENT RATES"}',
        f'Single-reading feasibility {"SAFE" if individually == len(wins) else "MIXED" if individually else "NONE"}'
        f' ({individually}/{len(wins)} can win independently)',
        f'Can win · retained {yn(doc["retained_can_win"])} · full {yn(doc["full_can_win"])}',
        'Compromised openings · ' + (", ".join(doc["compromised_openings"]) or "none"),
    ]
    if (w := doc["witness"]) is not None:
        failure = w["first_failure"]
        first = doc["retained_readings"][0]
        individual = w["individual_accepts"]
        lines.append(f'Single-reading plan check · {first} · {"SAFE" if individual[first] else "UNSAFE"}')
        lines.extend(["Literal plan · retained ACCEPT · full REJECT", *show_plan(w["plan"], "  ")])
        lines.append(f'First failure · {failure["reason"]} · ' + (" → ".join(failure["path"]) or "at root"))
        lines.append("Readings on this branch · " + ", ".join(failure["surviving_readings"]))
        rejected = [key for key, ok in individual.items() if not ok]
        lines.append("Individual plan rejections · " + (", ".join(rejected) or "none"))
        if doc["one_step_transfer"] == "UNSAFE":
            lines.append("This failure is already detectable in one step.")
    elif not doc["retained_can_win"]:
        lines.append("Vacuous transfer · no retained positive strategy exists.")
    if "profiles" in doc:
        info = doc["profiles"]
        lines.append(f'Through {doc["horizon"]} step(s) · retained subset · ' +
                     ("equivalence proved" if info["window_matches"] else "no projected proof"))
        lines.append("All horizons · retained subset · " +
                     ("equivalence proved" if info["retained_matches"] else "no profile proof"))
        lines.append("Equivalent at every horizon · keep " + ", ".join(info["equivalent_representatives"]))
    lines.extend([
        f'Native Lean run {doc["lean_verification_ns"] / 1e6:.2f} ms in process · '
        "decision procedure proved sound",
        f'Public pin {doc["public_pin"][:7]} · {doc["checked_declarations"]} kernel constants '
        "within {propext, Quot.sound}",
    ])
    return "\n".join(lines)


def main(argv=None):
    runtime()
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("policy", type=Path)
    parser.add_argument("--receipt", type=Path, metavar="FRESH_FILE")
    parser.add_argument("--json", action="store_true", help="emit only the structured receipt")
    parser.add_argument("--profiles", action="store_true",
                        help="check projected menus and certify an all-horizon subset")
    parser.add_argument("--verify", type=Path, help="replay supplied receipt and repeat the audit")
    args = parser.parse_args(argv)
    try:
        policy = read_json(args.policy)
        Table(policy)  # Validate before invoking the compiler.
        engine = Engine()
        if args.verify:
            doc, = verify_many([policy], [read_json(args.verify)], engine)
        else:
            doc, = audit_many([policy], engine)
        if args.profiles and "profiles" not in doc:
            add_profiles([policy], [doc], engine)
        if args.receipt:
            with args.receipt.open("x", encoding="utf-8", newline="\n") as f:
                json.dump(doc, f, ensure_ascii=False, indent=2)
                f.write("\n")
        if not args.json:
            if args.verify:
                print("Receipt verified by fresh Lean replay")
            print(render(doc))
        if args.json or not args.receipt:
            print(canonical(doc))
        return 0
    except (OSError, RuntimeError, ValueError, TypeError, KeyError, IndexError, StopIteration,
            subprocess.SubprocessError) as exc:
        print(f"INVALID — {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
