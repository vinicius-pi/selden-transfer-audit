import PrecedentLean.Core
import PrecedentLean.ReasonModel

namespace PrecedentLean

section Paraconsistent

variable {α : Type} [DecidableEq α]

/--
  A precedent `c` supports outcome `s` in scenario `X` iff its outcome is `s`,
  its ratio is satisfied in `X`, and it outweighs all opposing factors in `X`.
-/
def Supports (c : Case α) (X : Scenario α) (s : Side) : Prop :=
  c.outcome = s ∧ SubFactors c.ratio X ∧ SubFactors (X.forSide s.flip) c.facts

instance (c : Case α) (X : Scenario α) (s : Side) : Decidable (Supports c X s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/--
  A precedent `c` is undercut in `Γ` iff some precedent `c' ∈ Γ` directly conflicts with `c`.
-/
def Undercuts (Γ : CaseBase α) (c : Case α) : Prop :=
  ∃ c' ∈ Γ, PairwiseConflict c c'

instance (Γ : CaseBase α) (c : Case α) : Decidable (Undercuts Γ c) :=
  inferInstanceAs (Decidable (∃ c' ∈ Γ, PairwiseConflict c c'))

/--
  Canavotto (2025, AI & Law) Paraconsistent Forcing:
  Outcome `s` is para-forced in `X` by `Γ` iff some *unconflicted* precedent `c ∈ Γ`
  supports `s` in `X`.
-/
def ParaForced (Γ : CaseBase α) (X : Scenario α) (s : Side) : Prop :=
  ∃ c ∈ Γ, Supports c X s ∧ ¬ Undercuts Γ c

instance (Γ : CaseBase α) (X : Scenario α) (s : Side) : Decidable (ParaForced Γ X s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, Supports c X s ∧ ¬ Undercuts Γ c))

/--
  Anchor Theorem T5a — Conservative Extension (Canavotto 2025):
  Over any consistent case base `Γ`, `ParaForced Γ X s` coincides with `Required Γ X s`.
-/
theorem paraForced_conservative_extension
    (Γ : CaseBase α) (hCons : Consistent Γ) (X : Scenario α) (s : Side) :
    ParaForced Γ X s ↔ Required Γ X s := by
  constructor
  · rintro ⟨c, hcΓ, hSupp, _⟩
    exact ⟨c, hcΓ, hSupp⟩
  · rintro ⟨c, hcΓ, hReq⟩
    refine ⟨c, hcΓ, hReq, ?_⟩
    rintro ⟨c', hc'Γ, hConf⟩
    exact hCons ((inconsistent_iff_pairwise_conflict Γ).mpr ⟨c, hcΓ, c', hc'Γ, hConf⟩)

end Paraconsistent

/-! ### Anchor Theorem T5b: Non-Explosion on Inconsistent Case Bases -/

private def p0 : Factor Nat := ⟨0, .plaintiff⟩
private def d1 : Factor Nat := ⟨1, .defendant⟩
private def p2 : Factor Nat := ⟨2, .plaintiff⟩

private def paraCase1 : Case Nat :=
  { name           := "Conflict-P"
    facts          := [p0, d1]
    ratio          := [p0]
    outcome        := .plaintiff
    ratio_nonempty := by decide
    ratio_in_facts := by decide
    ratio_polarity := by decide }

private def paraCase2 : Case Nat :=
  { name           := "Conflict-D"
    facts          := [p0, d1]
    ratio          := [d1]
    outcome        := .defendant
    ratio_nonempty := by decide
    ratio_in_facts := by decide
    ratio_polarity := by decide }

private def paraCase3 : Case Nat :=
  { name           := "Unconflicted-P"
    facts          := [p2]
    ratio          := [p2]
    outcome        := .plaintiff
    ratio_nonempty := by decide
    ratio_in_facts := by decide
    ratio_polarity := by decide }

def paraInconsistentBase : CaseBase Nat := [paraCase1, paraCase2, paraCase3]
def paraUnrelatedScenario : Scenario Nat := [p2]

/--
  Anchor Theorem T5b — Non-Explosion (Canavotto 2025):
  Even when `Γ` is inconsistent (`Inconsistent paraInconsistentBase`), `ParaForced`
  does not explode: it does not force both `.plaintiff` and `.defendant` on an
  unrelated scenario, and still forces `.plaintiff` via the unconflicted precedent.
-/
theorem paraForced_non_explosion :
    Inconsistent paraInconsistentBase ∧
    ¬ (ParaForced paraInconsistentBase paraUnrelatedScenario .plaintiff ∧
       ParaForced paraInconsistentBase paraUnrelatedScenario .defendant) ∧
    ParaForced paraInconsistentBase paraUnrelatedScenario .plaintiff := by
  refine ⟨?_, by decide, by decide⟩
  rw [inconsistent_iff_pairwise_conflict]
  decide

end PrecedentLean
