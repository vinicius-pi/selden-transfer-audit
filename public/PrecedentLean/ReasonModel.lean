import PrecedentLean.Core

namespace PrecedentLean

variable {α : Type} [DecidableEq α]

/-- Priority ordering derived from a single precedent c: U <_c V. -/
def CaseOrder (c : Case α) (U V : Reason α) : Prop :=
  (∀ f ∈ U, f.side = c.outcome.flip) ∧
  (∀ f ∈ V, f.side = c.outcome) ∧
  SubFactors U (c.facts.forSide c.outcome.flip) ∧
  SubFactors c.ratio V

/-- Priority ordering derived from a case base Γ: U <_Γ V. -/
def BaseOrder (Γ : CaseBase α) (U V : Reason α) : Prop :=
  ∃ c ∈ Γ, CaseOrder c U V

/-- Canonical (local) inconsistency: opposite priority claims exist in Γ. -/
def Inconsistent (Γ : CaseBase α) : Prop :=
  ∃ U V : Reason α, BaseOrder Γ U V ∧ BaseOrder Γ V U

def Consistent (Γ : CaseBase α) : Prop := ¬ Inconsistent Γ

/-- Direct pairwise conflict between two cases of opposite outcomes. -/
def PairwiseConflict (c₁ c₂ : Case α) : Prop :=
  c₁.outcome = c₂.outcome.flip ∧
  SubFactors c₁.ratio c₂.facts ∧
  SubFactors c₂.ratio c₁.facts

instance (c₁ c₂ : Case α) : Decidable (PairwiseConflict c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

omit [DecidableEq α] in
private theorem mem_forSide {X : Scenario α} {s : Side} {f : Factor α} :
    f ∈ X.forSide s ↔ f ∈ X ∧ f.side = s := by
  simp [Scenario.forSide]

/--
  Bridge lemma: a case base is inconsistent in the priority-order sense
  (`Inconsistent`, quantified over reasons `U`, `V`) iff two of its cases satisfy
  `PairwiseConflict`. The forward direction projects the two `CaseOrder`
  witnesses. The backward direction takes `U := c₂.ratio` and `V := c₁.ratio`.
  The pairwise test follows Horty (2011). No complexity bound is formalized.
  The library proves hitting-set and certificate constructions on purpose-built
  dockets. This lemma links them to Horty's definition. It is not a general law
  of legal reasoning.
-/
theorem inconsistent_iff_pairwise_conflict (Γ : CaseBase α) :
    Inconsistent Γ ↔ ∃ c₁ ∈ Γ, ∃ c₂ ∈ Γ, PairwiseConflict c₁ c₂ := by
  constructor
  · rintro ⟨U, V, ⟨c₁, hc₁, hU₁, hV₁, hUsub, hR₁V⟩, ⟨c₂, hc₂, hV₂, hU₂, hVsub, hR₂U⟩⟩
    refine ⟨c₁, hc₁, c₂, hc₂, ?_, ?_, ?_⟩
    · -- Prove c₁.outcome = c₂.outcome.flip via non-emptiness of c₁.ratio
      cases hne : c₁.ratio with
      | nil => exact absurd hne c₁.ratio_nonempty
      | cons x xs =>
        have hxR : x ∈ c₁.ratio := by simp [hne]
        have hxV : x ∈ V := hR₁V x hxR
        have h1 : x.side = c₁.outcome := c₁.ratio_polarity x hxR
        have h2 : x.side = c₂.outcome.flip := hV₂ x hxV
        exact h1.symm.trans h2
    · -- Prove c₁.ratio ⊆ c₂.facts
      intro f hf
      exact (mem_forSide.mp (hVsub f (hR₁V f hf))).1
    · -- Prove c₂.ratio ⊆ c₁.facts
      intro f hf
      exact (mem_forSide.mp (hUsub f (hR₂U f hf))).1
  · rintro ⟨c₁, hc₁, c₂, hc₂, hflip, h12, h21⟩
    have hflip' : c₂.outcome = c₁.outcome.flip := by
      rw [hflip, Side.flip_flip]
    refine ⟨c₂.ratio, c₁.ratio, ?_, ?_⟩
    · refine ⟨c₁, hc₁, ?_, c₁.ratio_polarity, ?_, fun _ hf => hf⟩
      · intro f hf; rw [c₂.ratio_polarity f hf, hflip']
      · intro f hf; exact mem_forSide.mpr ⟨h21 f hf, by rw [c₂.ratio_polarity f hf, hflip']⟩
    · refine ⟨c₂, hc₂, ?_, c₂.ratio_polarity, ?_, fun _ hf => hf⟩
      · intro f hf; rw [c₁.ratio_polarity f hf, hflip]
      · intro f hf; exact mem_forSide.mpr ⟨h12 f hf, by rw [c₁.ratio_polarity f hf, hflip]⟩

/-- Executable, verified consistency checker for a case base. -/
def isConsistent (Γ : CaseBase α) : Bool :=
  !(Γ.any fun c₁ => Γ.any fun c₂ => decide (PairwiseConflict c₁ c₂))

/-- Precedential permissibility: adding the proposed decision preserves consistency. -/
def Permissible (Γ : CaseBase α) (c_new : Case α) : Prop :=
  Consistent (c_new :: Γ)

/--
  Precedential constraint (bindingness):
  Outcome `s` is required in scenario `X` iff some precedent `c ∈ Γ` for `s`
  has its ratio satisfied in `X` and already outweighs every opposing factor in `X`
  (leaving zero distinguishing factors for `s.flip`).
-/
def Required (Γ : CaseBase α) (X : Scenario α) (s : Side) : Prop :=
  ∃ c ∈ Γ,
    c.outcome = s ∧
    SubFactors c.ratio X ∧
    SubFactors (X.forSide s.flip) c.facts

/--
  Constructive Witness Extractor:
  Returns the exact opposing factors in `X` that allow a court to distinguish
  precedent `c` and rule for `c.outcome.flip`.
-/
def distinguishingFactors (c : Case α) (X : Scenario α) : List (Factor α) :=
  (X.forSide c.outcome.flip).filter (fun f => !(f ∈ c.facts))

/-- Semantic forcing in Horty's Reason Model: no opposing decision preserves consistency. -/
def ReasonForced (Γ : CaseBase α) (X : Scenario α) (s : Side) : Prop :=
  ∀ c_opp : Case α,
    c_opp.facts = X → c_opp.outcome = s.flip → Inconsistent (c_opp :: Γ)

/-- Prakken (2021, Prop. 1) relevant differences set D(c, X) = (R(c) \ X^s) ∪ (X^{\bar{s}} \ c.facts^{\bar{s}}). -/
def relevantDifferences (c : Case α) (X : Scenario α) : List (Factor α) :=
  (c.ratio.filter fun f => !(f ∈ X.forSide c.outcome)) ++
  ((X.forSide c.outcome.flip).filter fun f => !(f ∈ c.facts.forSide c.outcome.flip))

/--
  Anchor Theorem T1a — Prakken (2021, Proposition 1):
  `Required Γ X s` holds iff some `s`-precedent in `Γ` has zero relevant differences with `X`.
-/
theorem required_iff_empty_differences
    (Γ : CaseBase α) (X : Scenario α) (s : Side) :
    Required Γ X s ↔ ∃ c ∈ Γ, c.outcome = s ∧ relevantDifferences c X = [] := by
  constructor
  · rintro ⟨c, hcΓ, hco, hRX, hXfc⟩
    refine ⟨c, hcΓ, hco, ?_⟩
    rw [relevantDifferences, List.append_eq_nil_iff]
    constructor
    · rw [List.filter_eq_nil_iff]
      intro f hf
      have hfX : f ∈ X := hRX f hf
      have hfSide : f.side = c.outcome := c.ratio_polarity f hf
      have hfFor : f ∈ X.forSide c.outcome := mem_forSide.mpr ⟨hfX, hfSide⟩
      simp [hfFor]
    · rw [List.filter_eq_nil_iff]
      intro f hf
      have hf' : f ∈ X.forSide s.flip := hco ▸ hf
      have hfC : f ∈ c.facts := hXfc f hf'
      have hfSide : f.side = c.outcome.flip := (mem_forSide.mp hf).2
      have hfFor : f ∈ c.facts.forSide c.outcome.flip := mem_forSide.mpr ⟨hfC, hfSide⟩
      simp [hfFor]
  · rintro ⟨c, hcΓ, hco, hdiff⟩
    rw [relevantDifferences, List.append_eq_nil_iff] at hdiff
    rcases hdiff with ⟨h1, h2⟩
    rw [List.filter_eq_nil_iff] at h1 h2
    refine ⟨c, hcΓ, hco, ?_, ?_⟩
    · intro f hf
      have hmem := h1 f hf
      simp at hmem
      exact (mem_forSide.mp hmem).1
    · intro f hf
      have hf' : f ∈ X.forSide c.outcome.flip := hco ▸ hf
      have hmem := h2 f hf'
      simp at hmem
      exact (mem_forSide.mp hmem).1

/--
  Anchor Theorem T1b — Horty (2011) / Prakken (2021):
  Over a consistent case base `Γ` and scenario `X` with at least one opposing factor,
  `Required Γ X s` is logically equivalent to semantic forcing `ReasonForced Γ X s`.
-/
theorem required_iff_reasonForced
    (Γ : CaseBase α) (hCons : Consistent Γ)
    (X : Scenario α) (s : Side) (hOpp : X.forSide s.flip ≠ []) :
    Required Γ X s ↔ ReasonForced Γ X s := by
  constructor
  · rintro ⟨c, hcΓ, hco, hRX, hXfc⟩ c_opp hfacts hout
    rw [inconsistent_iff_pairwise_conflict]
    refine ⟨c, List.mem_cons_of_mem c_opp hcΓ, c_opp, List.mem_cons_self, ?_, ?_, ?_⟩
    · rw [hco, hout, Side.flip_flip]
    · intro f hf
      rw [hfacts]
      exact hRX f hf
    · intro f hf
      have hfX : f ∈ X := hfacts ▸ c_opp.ratio_in_facts f hf
      have hfSide : f.side = s.flip := hout ▸ c_opp.ratio_polarity f hf
      exact hXfc f (mem_forSide.mpr ⟨hfX, hfSide⟩)
  · intro hForced
    let c_opp : Case α :=
      { name           := "opposing"
        facts          := X
        ratio          := X.forSide s.flip
        outcome        := s.flip
        ratio_nonempty := hOpp
        ratio_in_facts := fun _ hf => (mem_forSide.mp hf).1
        ratio_polarity := fun _ hf => (mem_forSide.mp hf).2 }
    have hInc := (inconsistent_iff_pairwise_conflict (c_opp :: Γ)).mp (hForced c_opp rfl rfl)
    rcases hInc with ⟨c₁, hc₁, c₂, hc₂, hflip, h12, h21⟩
    rcases List.mem_cons.mp hc₁ with rfl | hc₁Γ
    · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
      · cases h : c_opp.outcome <;> simp [Side.flip, h] at hflip
      · refine ⟨c₂, hc₂Γ, ?_, h21, h12⟩
        have : c₂.outcome = c_opp.outcome.flip := by rw [hflip, Side.flip_flip]
        simpa [c_opp, Side.flip_flip] using this
    · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
      · refine ⟨c₁, hc₁Γ, by simpa [c_opp, Side.flip_flip] using hflip, h12, h21⟩
      · exact False.elim (hCons ((inconsistent_iff_pairwise_conflict Γ).mpr
          ⟨c₁, hc₁Γ, c₂, hc₂Γ, hflip, h12, h21⟩))

end PrecedentLean
