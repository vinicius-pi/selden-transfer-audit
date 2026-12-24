# Transfer audit

You let an agent act under a policy. People read the policy in different ways, so you pick a few of the readings, test the agent's plans against those, and approve what passes. Then the agent goes to work, and someone applies a reading you did not test.

This tool tells you whether the approvals still hold. You list the readings and say which ones you tested. The answer is SAFE when every plan that passes on the tested readings passes on all of them. Otherwise it is UNSAFE, and you get a plan that breaks together with the reply that breaks it.

Checking one step at a time is not enough. In [the example](examples/agent_export_policy.json) an agent wants to release a report. Compliance reads the policy in two ways and Security in two others. Every one-step plan that passes on Compliance's readings also passes on all four, and each reading taken alone lets the report go out. Even so, a two-step plan that Compliance would approve breaks under Security:

```text
$ python3 audit_cli.py examples/agent_export_policy.json
UNSAFE. This plan passes on the 2 approved readings and fails on all 4 together.
Goal: Release requires sign-off for both privacy and destination

  inspect_scope
    "Aggregate metrics only"
      export_report
        "Signed release certificate" → done
        "Export manifest only" → the plan has no answer for this, and it can happen under Security · aggregate
    "Identifiable customer rows"
      redact_pii
        "Signed release certificate" → done

Checking one step at a time does not reveal it: every one-step plan that passes on the 2 passes on the 4.
Taken alone, every reading allows a plan that reaches the goal.
Decided in 29 ms by a procedure that is proved correct in Lean.
```

## Try it

You need Python 3.12 and [elan](https://github.com/leanprover/elan), which fetches the right version of Lean. There is nothing else to install. The first run builds the Lean program and takes about a minute.

```sh
python3 audit_cli.py examples/agent_export_policy.json
```

| Option | What it does |
| --- | --- |
| `--fail-on-unsafe` | Exit with code 1 when the verdict is UNSAFE, so that a CI job stops |
| `--receipt FILE` | Write the full result to a new JSON file |
| `--verify FILE` | Repeat the audit and check that a receipt is right |
| `--profiles` | Also ask which readings can stand in for all of them |
| `--json` | Print the full result as JSON and nothing else |

Input that is not a valid policy exits with code 2.

## Write your own policy

Copy the example and change it. A policy file has these parts:

- `factors`: things that support or oppose what the agent wants, such as a signed certificate or an open privacy review.
- `common_rules` and `readings`: which factor prevails over which. The common rules hold on every reading, and each reading adds its own.
- `actions`: what the agent can do, and the factors that come up when it does.
- `target`: what the agent is trying to get approved.
- `retained_readings`: the readings you tested.
- `horizon`: how many steps to look ahead, 1 or 2.

When the agent acts, a reviewer replies by naming one factor. The reply has to respect the rules of at least one reading that is still possible, and from then on it counts as a rule itself. The agent reaches its goal when no later reply could go against it. A plan says what to do after each reply.

There can be up to 64 readings, 128 factors and 16 actions.

## Why believe the verdict

The verdict comes from a compiled Lean program. Lean has checked a proof that its procedure answers exactly the question above ([`exact_inclusion`](lean/Power.lean), [`subsumes_iff`](lean/Decide.lean)) and that the plan it prints really does pass on the tested readings and fail on the full set ([`leak_certificate`](lean/Strategy.lean)). For the export example, Lean's kernel has checked the verdict itself, without relying on the compiler ([`ExportFixture.verdict`](lean/ExportFixture.lean)).

Three more theorems say what a shortcut could and could not do:

- **Statistics cannot decide it.** For every *m* there are two policies with the same tested readings, the same verdict on every one-step plan, and the same number of readings containing any given *m* rules. One is safe and the other is not. ([`OrderBarrier.obstruction`](lean/OrderBarrier.lean))
- **Comparing replies is enough.** If every sequence of up to *h* actions can get the same replies from the tested readings as from all of them, then every plan of up to *h* steps carries over. ([`MenuWindow.sufficient`](lean/MenuWindow.lean))
- **Looking one step less is not.** ([`MenuBarrier.sharp`](lean/MenuBarrier.lean))

The arguments are classical: parity functions and *k*-wise independence for the first and third, bounded bisimulation for the second.

## Limits

The verdict is about the readings you list, plans of one or two steps, and the model above. The tool does not read a policy written in prose, and it does not watch the agent run. The export policy is an invented example.

## For reviewers

The Lean code in [`lean/`](lean) builds on 29 modules of [SeldenLean 0.3.0](https://github.com/vinicius-pi/SeldenLean/tree/v0.3.0), copied unchanged into [`public/`](public) and checked against their Git hashes on every run ([`public_pin.py`](public_pin.py)). `lake build` fails if anything in `lean/` contains a `sorry` or depends on an axiom other than `propext` and `Quot.sound`. [CI](.github/workflows/ci.yml) has a second checker, [nanoda](https://github.com/ammkrn/nanoda_lib), go over every proof, repeats the three audits in [`evidence/`](evidence), and makes sure that a receipt someone has tampered with is rejected.

## About

The model of rules and replies is John Horty's reason model of precedent ([2011](https://doi.org/10.1017/S1352325211000036)). Vinícius M. Pimenta directed this work and wrote it with AI coding assistants. [Apache 2.0](LICENSE).
