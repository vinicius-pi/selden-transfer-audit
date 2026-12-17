# Two-step transfer audit

A sign-off policy is certified on two readings of a rule, then runs against four. Every one-step check passes. The two-step plan it approved fails on one of the new readings. This repository finds the failing branch in 42.78 ms in the shipped receipt with a Lean 4 program whose decision procedure is proved sound, run as native code, and writes a receipt anyone can replay offline. For the shipped example the same verdict is also a kernel-checked theorem, [`ExportFixture.verdict`](lean/ExportFixture.lean#L76-L81).

| Check on [`agent_export_policy.json`](examples/agent_export_policy.json) | 2 retained → 4 full readings |
|---|---|
| One-step transfer | SAFE |
| Root-menu equality at equal reply rates | SAFE |
| Single-reading feasibility | SAFE, 4 of 4 can win alone |
| Can the policy still win | yes → yes |
| Two-step literal plan, native Lean run | ACCEPT → REJECT, 42.78 ms in the shipped receipt |
| Same verdict, kernel-checked fixture | `ExportFixture.verdict`, closed by `decide +kernel` |

## Replay offline

You need Lean 4.35.0 (elan reads [`lean-toolchain`](lean-toolchain)) and Python 3.12 or newer. The checker uses only the Python standard library, and nothing is downloaded. From the repository root:

```sh
python -I -B public_pin.py
lake build
python -I -B audit_cli.py examples/agent_export_policy.json --receipt .lake/replay.json
python -I -B audit_cli.py examples/agent_export_policy.json --verify .lake/replay.json --json
```

`public_pin.py` checks the 29 vendored modules in [`public/`](public) against the 32 Git objects of public SeldenLean v0.3.0 at `fa31d79`. `lake build` runs 93 jobs, about a minute cold on a laptop, and fails on any axiom outside `{propext, Quot.sound}`. The audit refuses to overwrite a receipt, so pick a new filename for each run. `--verify` checks the policy digest, replays the plan with the native Lean program, runs the audit again and compares every field except the measured time. [CI](.github/workflows/ci.yml) runs these steps, verifies every shipped receipt and checks that a tampered receipt exits 2.

A completed audit or verification exits 0 whatever the verdict, so read the `verdict` field. Invalid input and failed verification exit 2 with the reason on stderr. The third command prints:

```text
UNSAFE · approval does not transfer at 2 steps · every 1-step check agrees
Release requires sign-off for both privacy and destination · 2 steps
2 retained → 4 full readings
One-step transfer SAFE · root-menu equality SAFE (equal rates)
Single-reading feasibility SAFE (4/4 can win alone)
Can win · retained yes · full yes
Compromised openings · inspect_scope
Single-reading plan check · Compliance · aggregate · SAFE
Literal plan · retained ACCEPT · full REJECT
  inspect_scope
    if Aggregate metrics only
      export_report
        if Signed release certificate → stop
    if Identifiable customer rows
      redact_pii
        if Signed release certificate → stop
First failure · unlisted ruling · inspect_scope → Aggregate metrics only → export_report → Export manifest only
Readings on this branch · Security · aggregate
Individual plan rejections · Security · aggregate, Security · identifiable
Native Lean run 42.78 ms in process · decision procedure proved sound
Public pin fa31d79 · 995 kernel constants within {propext, Quot.sound}
```

The plan inspects scope, exports the aggregate report and expects a signed release certificate. Under `Security · aggregate`, `export_report` can return `Export manifest only`, a ruling the plan never listed. Twenty repeat runs on one laptop took 17 to 77 ms, always with the same verdict.

## Shipped receipts

| Input | Receipt | Result | Native Lean time |
|---|---|---|---:|
| [Export policy](examples/agent_export_policy.json) | [agent.receipt.json](evidence/agent.receipt.json) | UNSAFE, 2 of 4 readings retained | 42.78 ms |
| [Six-record cover](evidence/cases/cover.json) | [cover.receipt.json](evidence/cases/cover.receipt.json) | SAFE through 2 steps, 6 of 64 retained | 11.88 s |
| [Correlated six](evidence/cases/correlated.json) | [correlated.receipt.json](evidence/cases/correlated.receipt.json) | UNSAFE, 6 of 64 retained | 4.41 s |

Check any row with `python -I -B audit_cli.py POLICY --verify RECEIPT --json`. Both 64-record cases keep six readings with equal single-field frequencies and pass the one-step check. Only the cover matches the full panel's joint menus, reported as `window_matches` under `--profiles`. An edited receipt field fails with `receipt mismatch`, and an edited plan fails the Lean replay.

## What is proved

Three parametric theorems, each for every order or horizon:

| Lean declaration | Statement |
|---|---|
| [`OrderBarrier.obstruction`](lean/OrderBarrier.lean#L593-L596) | For every order *m*, two equal-size extensions agree on root menus, on one-step behavior and on every pooled product of up to *m* raw pins, yet the retained panel transfers to only one. No classifier of those statistics decides two-step transfer. The construction is the classical parity argument behind *k*-wise independence (Minsky and Papert, 1969). |
| [`MenuWindow.sufficient`](lean/MenuWindow.lean#L89) | Panels whose deduplicated joint menu rows agree on every list of at most *h* actions agree on every literal plan through *h* rounds, in both directions. [`check_iff`](lean/MenuWindow.lean#L129) ties the executable checker to that condition. This is bounded behavioral equivalence, the length-*h* testing argument known from bisimulation. |
| [`MenuBarrier.sharp`](lean/MenuBarrier.lean#L353-L363) | Lists of *h* − 1 actions do not suffice for any positive *h*, even with exact lower-order frequencies. It reuses the parity construction, and each clause is its own named lemma. |

One finite fixture certificate:

| Lean declaration | Statement |
|---|---|
| [`ExportFixture.verdict`](lean/ExportFixture.lean#L76-L81) | For `agent_export_policy.json`, every one-step approval on the two retained readings passes on all four, and one two-step plan passes on the two and fails on the four. `decide +kernel` evaluates the parser, the decider and the plan on the exact numeric request `bridge.py` sends for that file. CI checks that request and the plan against the JSON file and the shipped receipt. It covers this one input and nothing more. |

Every other verdict, including both 64-record cases, comes from the compiled program. The kernel has checked the decision procedure it runs ([`subsumes_iff`](lean/Decide.lean#L30), [`exact_inclusion`](lean/Power.lean#L219), [`leak_certificate`](lean/Strategy.lean#L120)), not each run.

[`lean/`](lean) holds 208 theorems written by hand. [`Inventory.lean`](lean/Inventory.lean) checks all 995 kernel constants in those modules, compiler-generated ones included, against `{propext, Quot.sound}` during `lake build`, and `bridge.py` checks the hand-written count against the source text. Zero `sorry`, zero `native_decide`, warnings are errors. [`evidence/axioms.txt`](evidence/axioms.txt) records the per-module counts. CI then exports every module with its full import closure, 62,928 declarations from `Init` up and `ExportFixture.verdict` among them, and re-checks them with [nanoda](https://github.com/ammkrn/nanoda_lib), an independent kernel that ships with the Lean 4.35.0 toolchain.

## Write a policy

Copy the [export example](examples/agent_export_policy.json). Schema `target-audit/3` takes a horizon of 1 or 2, 2–128 factors that each `supports` or `opposes`, common rules, 2–64 readings with their own rules, 1–16 actions, one target and a nonempty list of retained readings. A rule such as `{"prevails": "Signed release certificate", "over": "Unresolved privacy review"}` is one precedent between opposing factors. Duplicate keys, unknown names, contradictory readings, floats and files over 2 MB exit 2. Add `--profiles` to check joint menus through the horizon and to print a subset of readings that `SemanticProfile.compression_exact` proves equivalent at every horizon.

## Trust boundary

[`bridge.py`](bridge.py) validates the schema and maps names to ordinal IDs. The native Lean program reads only numbers. It rebuilds each reading's history, checks consistency, evaluates transfer, picks a compact failing plan and replays it on both panels and on every single reading. The axiom bound covers the Lean code. The Lean compiler, the name binding in Python and the policy file you supply are separate trust assumptions. For the shipped example, `ExportFixture` takes the compiler out of that list.

## Scope

Verdicts hold for the finite readings you list, for literal contingent plans up to the chosen horizon, and for the model as written. The verifier does not run tools, authorize an export or infer a policy from prose. The export policy is a constructed example with no production data. `MenuWindow.sufficient` is a sufficient condition, so a joint-menu mismatch alone leaves transfer open. Timings cover native Lean processing measured in-process and exclude process start, Python parsing and the build. The four warnings `lake build` prints come from the unchanged public v0.3.0 sources.

## Credit

The game model is John Horty's reason model of precedential constraint (Horty, 2011), as formalized in public SeldenLean v0.3.0. The parity and bounded-equivalence arguments are classical; the contribution here is their formalization inside Horty's multi-reading game, a decision procedure proved sound against it, and the receipt verifier. The Lean kernel checks every proof, and the commands above reproduce every verdict and count in this file; timings vary by machine.

Vinícius M. Pimenta directed this work and wrote it with AI coding assistants.

Apache-2.0 [license](LICENSE) · Vinícius M. Pimenta. Vendored sources in `public/` keep their license.
