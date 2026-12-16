import JsonAudit

/-! Finite fixture certificate for `examples/agent_export_policy.json`.

    `wire` is the numeric request that `bridge.py` sends to the native
    program for that file, and CI checks the two stay equal. Every fact
    below is closed by `decide +kernel`: the Lean kernel itself evaluates
    the parser, the transfer decider and the literal plan on this one
    input, with no compiled code involved.

    Nothing here is parametric. The general results are
    `OrderBarrier.obstruction`, `MenuWindow.sufficient` and
    `MenuBarrier.sharp`. -/
set_option warningAsError true

namespace ExportFixture
open PrecedentLean Language CapturePolicy JsonAudit

/-- Factor ids follow the order of `factors` in the JSON file, action ids
    the order of `actions`, reading ids the order of `readings`. Sides are
    0 for `supports` and 1 for `opposes`. A rule is a pair (prevails, over),
    and each reading lists the three common rules before its own two. -/
def wire : List Nat :=
  [2] ++                                         -- horizon
  [9, 0, 1, 1, 0, 1, 0, 0, 0, 1] ++              -- nine factor sides
  [0, 3, 0, 1, 2] ++                             -- target side and scenario
  [5, 2, 3, 4, 4, 0, 5, 1, 2, 4, 0, 6, 1, 2,     -- five actions
      4, 7, 1, 2, 8, 3, 0, 1, 2] ++
  [4, 5, 0, 1, 0, 2, 8, 7, 3, 4, 1, 6,           -- Compliance · aggregate
      5, 0, 1, 0, 2, 8, 7, 4, 3, 2, 5,           -- Compliance · identifiable
      5, 0, 1, 0, 2, 8, 7, 3, 4, 2, 5,           -- Security · aggregate
      5, 0, 1, 0, 2, 8, 7, 4, 3, 1, 6] ++        -- Security · identifiable
  [2, 0, 1]                                      -- retained readings

theorem parses : (finish request wire).isSome = true := by decide +kernel

/-- The decoded game, the full panel `x` of four readings and the retained
    panel `y` of two. -/
def policy : Request := (finish request wire).get parses

theorem full_panel : policy.x.W = [0, 1, 2, 3] := by decide +kernel
theorem retained_panel : policy.y.W = [0, 1] := by decide +kernel
theorem horizon : policy.h = 2 := by decide +kernel

/-- Root menus agree at equal reply rates; `AuditEngine.rootMatch_iff`
    states what this checker means. -/
theorem root_menus : Gaps.rootMatch policy.g policy.x policy.y = true := by decide +kernel

theorem one_step_decided : subsumes policy.g true 1 policy.y policy.x = true := by decide +kernel

/-- Every one-step plan approved on the two retained readings passes on all four. -/
theorem one_step (a : Advice Nat 1) (pass : run policy.g policy.y true 1 a = true) :
    run policy.g policy.x true 1 a = true :=
  (ReadOnly.directional ..).mp one_step_decided a pass

/-- The two-step plan the audit selects and prints. -/
def plan : Advice Nat 2 := Strategy.strategy policy.g 2 policy.x policy.y

/-- `plan` serialized; `bridge.py` decodes these numbers into the
    `witness.plan` of `evidence/agent.receipt.json`, and CI checks it. -/
theorem plan_wire : encode policy.g 2 plan = [1, 0, 2, 3, 1, 2, 1, 0, 4, 1, 1, 1, 0] := by
  decide +kernel

theorem plan_accepted : run policy.g policy.y true 2 plan = true := by decide +kernel
theorem plan_rejected : run policy.g policy.x true 2 plan = false := by decide +kernel

/-- Run alone, the two Compliance readings accept the plan and the two
    Security readings reject it. -/
theorem each_reading :
    policy.x.W.map (fun i ↦ run policy.g {policy.x with W := [i]} true 2 plan) =
      [true, true, false, false] := by
  decide +kernel

/-- The audit verdict for this file: every one-step approval transfers to
    the four readings, and one two-step approval does not. -/
theorem verdict :
    (∀ a : Advice Nat 1, run policy.g policy.y true 1 a = true →
      run policy.g policy.x true 1 a = true) ∧
    ∃ a : Advice Nat 2, run policy.g policy.y true 2 a = true ∧
      run policy.g policy.x true 2 a = false :=
  ⟨one_step,plan,plan_accepted,plan_rejected⟩

theorem leaks : ReadOnly.leak policy.g 2 policy.x policy.y ≠ none :=
  (Strategy.leak_certificate ..).mpr ⟨plan_accepted,plan_rejected⟩

#print axioms parses
#print axioms root_menus
#print axioms one_step
#print axioms plan_wire
#print axioms each_reading
#print axioms verdict
#print axioms leaks

end ExportFixture
