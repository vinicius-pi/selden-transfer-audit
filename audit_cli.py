"""Do plans approved on some readings of a policy hold on all of them? See README.md."""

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


def plural(n, word):
    return f"{n} {word}" + ("" if n == 1 else "s")


def show_plan(doc):
    """The failing plan as a tree, with a note at the point where it breaks."""
    failure = doc["witness"]["first_failure"]
    under = failure["surviving_readings"]
    names = ", ".join(under[:3]) + (f" and {len(under) - 3} more" if len(under) > 3 else "")
    note = {
        "target unmet": f"the plan is over and the goal is not secured under {names}",
        "premature stop": f"the plan stops and the goal is not secured under {names}",
        "opening unavailable": f"not available under {names}",
        "unlisted ruling": f"the plan has no answer for this, and it can happen under {names}",
    }[failure["reason"]]

    def visit(plan, path, pad):
        """What follows the last answer: a short remark, or the next action on lines of its own."""
        if not plan:
            remark = " → " + (note if failure["path"] == path else "done")
            return [remark] if path else ["", f"{pad}do nothing{remark}"]
        row, = plan
        here = [*path, row["action"]]
        lines = ["", pad + row["action"] + (" → " + note if failure["path"] == here else "")]
        for branch in row["branches"]:
            remark, *more = visit(branch["then"], [*here, branch["ruling"]], pad + "    ")
            lines += [f'{pad}  "{branch["ruling"]}"{remark}', *more]
        if failure["reason"] == "unlisted ruling" and failure["path"][:-1] == here:
            lines.append(f'{pad}  "{failure["path"][-1]}" → {note}')
        return lines

    return visit(doc["witness"]["plan"], [], "  ")


def render(doc):
    kept, wins = len(doc["retained_readings"]), doc["single_reading_can_win"]
    total, alone = len(wins), sum(wins.values())
    steps = plural(doc["horizon"], "step")
    approved = plural(kept, "approved reading")
    if doc["witness"] is not None:
        lines = [f"UNSAFE. This plan passes on the {approved} and fails on all {total} together.",
                 f'Goal: {doc["target"]}', *show_plan(doc), ""]
        if doc["one_step_transfer"] == "SAFE":
            lines.append("Checking one step at a time does not reveal it: every one-step plan that passes "
                         f"on the {kept} passes on the {total}.")
        else:
            lines.append("A one-step plan already fails.")
    elif doc["retained_can_win"]:
        lines = [f"SAFE. Every plan of up to {steps} that passes on the {approved} "
                 f"passes on all {total} together.", f'Goal: {doc["target"]}', ""]
    else:
        lines = [f"SAFE, but only because no plan of up to {steps} passes on the {approved}.",
                 f'Goal: {doc["target"]}', ""]
    lines.append("Taken alone, " + ("every reading allows" if alone == total else f"{alone} of the {total} "
                 f"readings allow{'s' * (alone == 1)}") + " a plan that reaches the goal.")
    if "profiles" in doc:
        info = doc["profiles"]
        keep = info["equivalent_representatives"]
        for matches, span in ((info["window_matches"], f"plans of up to {steps}"),
                              (info["retained_matches"], "plans of any length")):
            lines.append(f"The {approved} can stand in for all {total} for {span}." if matches else
                         f"No proof that the {approved} can stand in for all {total} for {span}.")
        if len(keep) < total:
            lines.append(f"These {len(keep)} can, for plans of any length: " + ", ".join(keep))
    lines.append(f'Decided in {doc["lean_verification_ns"] / 1e6:.0f} ms by a procedure that is '
                 "proved correct in Lean.")
    return "\n".join(lines)


def main(argv=None):
    if argv is None and not (sys.flags.isolated and sys.dont_write_bytecode):
        # Restart in isolated mode, so that nothing outside this folder is imported.
        return subprocess.run([sys.executable, "-I", "-B", __file__, *sys.argv[1:]]).returncode
    runtime()
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("policy", type=Path, help="a policy file, see examples/")
    parser.add_argument("--receipt", type=Path, metavar="NEW_FILE", help="write the full result as JSON")
    parser.add_argument("--verify", type=Path, metavar="RECEIPT",
                        help="replay a receipt in Lean and repeat the audit")
    parser.add_argument("--fail-on-unsafe", action="store_true", help="exit 1 if the verdict is UNSAFE")
    parser.add_argument("--profiles", action="store_true",
                        help="also ask which readings can stand in for all of them")
    parser.add_argument("--json", action="store_true", help="print the full result as JSON and nothing else")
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
        if args.json:
            print(canonical(doc))
        else:
            if args.verify:
                print("The receipt is right. The audit was repeated from scratch and agrees.\n")
            print(render(doc))
        return int(args.fail_on_unsafe and doc["verdict"] == "UNSAFE")
    except (OSError, RuntimeError, ValueError, TypeError, KeyError, IndexError, StopIteration,
            subprocess.SubprocessError) as exc:
        print(f"INVALID — {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
