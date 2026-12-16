import PrecedentLean.IndexedResilience

namespace PrecedentLean.Level1

variable {α : Type}

/-- Opposite support at a single admissible scenario. -/
def AdmissibleConflict (Ω : Scenario α → Prop) (c d : Case α) : Prop :=
  c.outcome = d.outcome.flip ∧
    ∃ X, Ω X ∧ Supports c X c.outcome ∧ Supports d X d.outcome

/-- One cone contains another when it supports every query and side supported by the latter. -/
def ConeIncludes (c d : Case α) : Prop :=
  ∀ X s, Supports d X s → Supports c X s

theorem admissible_conflict_mono {Ω Ψ : Scenario α → Prop} {c d e : Case α}
    (hΩ : ∀ X, Ω X → Ψ X) (hside : c.outcome = d.outcome)
    (hcone : ∀ X, Ω X → Supports d X d.outcome → Supports c X c.outcome)
    (h : AdmissibleConflict Ω d e) : AdmissibleConflict Ψ c e := by
  obtain ⟨hop, X, hx, hd, he⟩ := h
  exact ⟨hside.trans hop, X, hΩ X hx, hcone X hx hd, he⟩

private theorem mem_forSide {X : Scenario α} {s : Side} {f : Factor α} :
    f ∈ X.forSide s ↔ f ∈ X ∧ f.side = s := by
  simp [Scenario.forSide]

private theorem cone_of_inclusions {c d : Case α}
    (hside : c.outcome = d.outcome) (hr : SubFactors c.ratio d.ratio)
    (ho : SubFactors (d.facts.forSide d.outcome.flip) (c.facts.forSide c.outcome.flip)) :
    ConeIncludes c d := by
  intro X s ⟨hs, hratio, hopp⟩
  refine ⟨hside.trans hs, fun f hf ↦ hratio f (hr f hf), ?_⟩
  intro f hf
  have hpol : f.side = d.outcome.flip := by rw [hs]; exact (mem_forSide.mp hf).2
  exact (mem_forSide.mp (ho f (mem_forSide.mpr ⟨hopp f hf, hpol⟩))).1

/-- Enlarging opposing facts while retaining the ratio expands a flat support cone. -/
theorem flat_cone_opposing_facts_grow {old new : Case α}
    (hside : new.outcome = old.outcome)
    (hratio : ∀ f, f ∈ new.ratio ↔ f ∈ old.ratio)
    (hopp : SubFactors (old.facts.forSide old.outcome.flip)
      (new.facts.forSide new.outcome.flip)) :
    ConeIncludes new old :=
  cone_of_inclusions hside (fun f ↦ (hratio f).mp) hopp

/-- Enlarging the ratio while retaining opposing facts contracts a flat support cone. -/
theorem flat_cone_ratio_grows {old new : Case α}
    (hside : old.outcome = new.outcome) (hratio : SubFactors old.ratio new.ratio)
    (hopp : ∀ f, f ∈ new.facts.forSide new.outcome.flip ↔
      f ∈ old.facts.forSide old.outcome.flip) :
    ConeIncludes old new :=
  cone_of_inclusions hside hratio (fun f ↦ (hopp f).mp)

/-- The support and conflict tests depend on these three extensional fields. -/
def SameSignature (a b : Case α) : Prop :=
  a.outcome = b.outcome ∧
    (∀ f, f ∈ a.ratio ↔ f ∈ b.ratio) ∧
    (∀ f, f ∈ a.facts.forSide a.outcome.flip ↔ f ∈ b.facts.forSide b.outcome.flip)

private theorem SameSignature.symm {a b : Case α} (h : SameSignature a b) :
    SameSignature b a :=
  ⟨h.1.symm, fun f ↦ (h.2.1 f).symm, fun f ↦ (h.2.2 f).symm⟩

theorem same_signature_support {a b : Case α} (h : SameSignature a b)
    (X : Scenario α) (s : Side) : Supports a X s ↔ Supports b X s :=
  ⟨flat_cone_opposing_facts_grow h.symm.1 h.symm.2.1 (fun f ↦ (h.2.2 f).mp) X s,
   flat_cone_opposing_facts_grow h.1 h.2.1 (fun f ↦ (h.2.2 f).mpr) X s⟩

private theorem conflict_symm {a b : Case α} (h : PairwiseConflict a b) :
    PairwiseConflict b a :=
  ⟨by rw [h.1, Side.flip_flip], h.2.2, h.2.1⟩

private theorem replace_conflict {a b c : Case α} (h : SameSignature a b)
    (hc : PairwiseConflict a c) : PairwiseConflict b c := by
  refine ⟨h.1.symm.trans hc.1, fun f hf ↦ hc.2.1 f ((h.2.1 f).mpr hf), ?_⟩
  intro f hf
  have hpol : f.side = a.outcome.flip := by
    rw [hc.1, Side.flip_flip]
    exact c.ratio_polarity f hf
  exact (mem_forSide.mp ((h.2.2 f).mp (mem_forSide.mpr ⟨hc.2.2 f hf, hpol⟩))).1

theorem same_signature_conflict {a b : Case α} (h : SameSignature a b) (c : Case α) :
    PairwiseConflict a c ↔ PairwiseConflict b c :=
  ⟨replace_conflict h, replace_conflict h.symm⟩

private theorem undercuts_drop_duplicate {a b : Case α} (h : SameSignature a b)
    (Γ : CaseBase α) (c : Case α) : Undercuts (a :: b :: Γ) c ↔ Undercuts (a :: Γ) c := by
  constructor
  · rintro ⟨d, hd, hcd⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_, List.mem_cons_self, hcd⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_, List.mem_cons_self,
        conflict_symm ((same_signature_conflict h c).mpr (conflict_symm hcd))⟩
    · exact ⟨_, List.mem_cons_of_mem _ hd, hcd⟩
  · rintro ⟨d, hd, hcd⟩
    refine ⟨d, ?_, hcd⟩
    rcases List.mem_cons.mp hd with rfl | hd
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hd)

private theorem undercuts_same_signature {a b : Case α} (h : SameSignature a b)
    (Γ : CaseBase α) : Undercuts Γ a ↔ Undercuts Γ b :=
  ⟨fun ⟨c, hc, conf⟩ ↦ ⟨c, hc, (same_signature_conflict h c).mp conf⟩,
   fun ⟨c, hc, conf⟩ ↦ ⟨c, hc, (same_signature_conflict h c).mpr conf⟩⟩

/-- A same-signature representative preserves both forcing relations after any appended base. -/
theorem same_signature_append_congruence {a b : Case α} (h : SameSignature a b)
    (Γ Δ : CaseBase α) (X : Scenario α) (s : Side) :
    (Required ((a :: b :: Γ) ++ Δ) X s ↔ Required ((a :: Γ) ++ Δ) X s) ∧
    (ParaForced ((a :: b :: Γ) ++ Δ) X s ↔ ParaForced ((a :: Γ) ++ Δ) X s) := by
  simp only [List.cons_append]
  have pick : ∀ c ∈ a :: b :: (Γ ++ Δ), ∃ d ∈ a :: (Γ ++ Δ), SameSignature c d := by
    intro c hc
    have reflSig : SameSignature c c := ⟨rfl, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl⟩
    rcases List.mem_cons.mp hc with hca | hc
    · exact ⟨c, List.mem_cons.mpr (.inl hca), reflSig⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, List.mem_cons_self, h.symm⟩
    · exact ⟨c, List.mem_cons_of_mem _ hc, reflSig⟩
  have liftMem : ∀ c ∈ a :: (Γ ++ Δ), c ∈ a :: b :: (Γ ++ Δ) := by
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  constructor
  · constructor
    · rintro ⟨c, hc, hs⟩
      obtain ⟨d, hd, hcd⟩ := pick c hc
      exact ⟨d, hd, (same_signature_support hcd X s).mp hs⟩
    · rintro ⟨c, hc, hs⟩
      exact ⟨c, liftMem c hc, hs⟩
  · constructor
    · rintro ⟨c, hc, hs, hu⟩
      obtain ⟨d, hd, hcd⟩ := pick c hc
      refine ⟨d, hd, (same_signature_support hcd X s).mp hs, fun hdu ↦ hu ?_⟩
      exact (undercuts_drop_duplicate h (Γ ++ Δ) c).mpr
        ((undercuts_same_signature hcd _).mpr hdu)
    · rintro ⟨c, hc, hs, hu⟩
      exact ⟨c, liftMem c hc, hs, fun hcu ↦ hu ((undercuts_drop_duplicate h _ _).mp hcu)⟩

private def p (i : Nat) : Factor Nat := ⟨i, .plaintiff⟩
private def d (i : Nat) : Factor Nat := ⟨i, .defendant⟩

def phantomA : Scenario Nat := [p 2, d 0, d 1]
def phantomB : Scenario Nat := [p 1, p 2, d 0]
def phantomMix : Scenario Nat := [p 2, d 0]
def phantomFeasible (X : Scenario Nat) : Prop := X = phantomA ∨ X = phantomB

def phantomD0 : Case Nat :=
  ⟨"D0", phantomA, [d 0], .defendant, by decide, by decide, by decide⟩
def phantomD1 : Case Nat :=
  ⟨"D1", phantomA, [d 1], .defendant, by decide, by decide, by decide⟩
def phantomP2 : Case Nat :=
  ⟨"P2", phantomB, [p 2], .plaintiff, by decide, by decide, by decide⟩

/-- Each polarity of a mixed scenario is observed, but their common support is a phantom. -/
theorem two_state_phantom :
    phantomA ≠ phantomB ∧
    Supports phantomD0 phantomA .defendant ∧ Supports phantomD1 phantomA .defendant ∧
    Supports phantomP2 phantomB .plaintiff ∧
    (∀ X, phantomFeasible X →
      (Supports phantomD0 X .defendant ↔ Supports phantomD1 X .defendant)) ∧
    phantomMix.forSide .plaintiff = phantomA.forSide .plaintiff ∧
    phantomMix.forSide .defendant = phantomB.forSide .defendant ∧
    ¬ phantomFeasible phantomMix ∧
    AdmissibleConflict (fun X ↦ X = phantomMix) phantomP2 phantomD0 ∧
    PairwiseConflict phantomP2 phantomD0 ∧ ¬ PairwiseConflict phantomP2 phantomD1 ∧
    ¬ AdmissibleConflict phantomFeasible phantomP2 phantomD0 ∧
    ¬ AdmissibleConflict phantomFeasible phantomP2 phantomD1 := by
  have hmix : ¬ phantomFeasible phantomMix := by
    unfold phantomFeasible
    decide
  refine ⟨by decide, by decide, by decide, by decide, ?_, rfl, rfl, hmix,
    ⟨rfl, phantomMix, rfl, by decide, by decide⟩, by decide, by decide, ?_, ?_⟩
  · rintro X (rfl | rfl) <;> decide
  · rintro ⟨_, X, rfl | rfl, hp, hd⟩
    · exact (by decide : ¬ Supports phantomP2 phantomA .plaintiff) hp
    · exact (by decide : ¬ Supports phantomD0 phantomB .defendant) hd
  · rintro ⟨_, X, rfl | rfl, hp, hd⟩
    · exact (by decide : ¬ Supports phantomP2 phantomA .plaintiff) hp
    · exact (by decide : ¬ Supports phantomD1 phantomB .defendant) hd

def dominanceWide : Case Nat :=
  ⟨"wide", [p 0, d 1, d 2], [p 0], .plaintiff, by decide, by decide, by decide⟩
def dominanceNarrow : Case Nat :=
  ⟨"narrow", [p 0, d 1], [p 0], .plaintiff, by decide, by decide, by decide⟩
def dominanceAdded : Case Nat :=
  ⟨"added", [p 0, d 2], [d 2], .defendant, by decide, by decide, by decide⟩
def dominanceBase : CaseBase Nat := [dominanceWide, dominanceNarrow]

/-- Deleting a strictly dominated case can lose para-forcing after a common append. -/
theorem strict_dominance_append_counterexample :
    IndexedResilience.StrictDom dominanceBase ⟨0, by decide⟩ ⟨1, by decide⟩ ∧
    (∀ X s, ParaForced dominanceBase X s ↔ ParaForced [dominanceWide] X s) ∧
    ParaForced (dominanceBase ++ [dominanceAdded]) dominanceNarrow.facts .plaintiff ∧
    ¬ ParaForced ([dominanceWide] ++ [dominanceAdded]) dominanceNarrow.facts .plaintiff := by
  have hdom : IndexedResilience.Dominates dominanceBase ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    change dominanceWide.outcome = dominanceNarrow.outcome ∧
      SubFactors dominanceWide.ratio dominanceNarrow.ratio ∧
      SubFactors (dominanceNarrow.facts.forSide .defendant) (dominanceWide.facts.forSide .defendant)
    decide
  refine ⟨⟨hdom, ?_⟩, ?_, by decide, by decide⟩
  · change ¬ (dominanceNarrow.outcome = dominanceWide.outcome ∧
      SubFactors dominanceNarrow.ratio dominanceWide.ratio ∧
      SubFactors (dominanceWide.facts.forSide .defendant)
        (dominanceNarrow.facts.forSide .defendant))
    decide
  · intro X s
    have hw : ¬ Undercuts [dominanceWide] dominanceWide := by decide
    have hb : ¬ Undercuts dominanceBase dominanceWide := by decide
    constructor
    · rintro ⟨c, hc, hs, _⟩
      simp only [dominanceBase, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ⟨dominanceWide, List.mem_cons_self, hs, hw⟩
      · exact ⟨dominanceWide, List.mem_cons_self, IndexedResilience.lift dominanceBase hdom hs, hw⟩
    · rintro ⟨c, hc, hs, _⟩
      have he : c = dominanceWide := List.mem_singleton.mp hc
      subst c
      exact ⟨dominanceWide, List.mem_cons_self, hs, hb⟩

/-- The closest integer in a closed interval to the holding. -/
def clamp (lo hi holding : Int) : Int := max lo (min hi holding)

def distance (x y : Int) : Nat := (x - y).natAbs

theorem clamp_mem_interval {lo hi : Int} (h : lo ≤ hi) (holding : Int) :
    lo ≤ clamp lo hi holding ∧ clamp lo hi holding ≤ hi := by
  simp [clamp, Int.le_max_left, Int.max_le, h, Int.min_le_left]

theorem clamp_distance_gap {lo hi holding q : Int} (hl : lo ≤ q) (hu : q ≤ hi) :
    distance holding q =
      distance holding (clamp lo hi holding) + distance (clamp lo hi holding) q := by
  by_cases hlow : holding ≤ lo
  · have hc : clamp lo hi holding = lo := by
      simp [clamp, Int.min_eq_right (show holding ≤ hi by omega), Int.max_eq_left hlow]
    rw [hc]
    unfold distance
    rw [show holding - q = (holding - lo) + (lo - q) by omega,
      Int.natAbs_add_of_nonpos (by omega) (by omega)]
  · by_cases hhigh : hi ≤ holding
    · have hc : clamp lo hi holding = hi := by
        simp [clamp, Int.min_eq_left hhigh, Int.max_eq_right (show lo ≤ hi by omega)]
      rw [hc]
      unfold distance
      rw [show holding - q = (holding - hi) + (hi - q) by omega,
        Int.natAbs_add_of_nonneg (by omega) (by omega)]
    · have hc : clamp lo hi holding = holding := by
        simp [clamp, Int.min_eq_right (show holding ≤ hi by omega),
          Int.max_eq_right (show lo ≤ holding by omega)]
      simp [hc, distance]

theorem clamp_unique_minimizer {lo hi : Int} (h : lo ≤ hi) (holding : Int) :
    (lo ≤ clamp lo hi holding ∧ clamp lo hi holding ≤ hi) ∧
    ∀ q, lo ≤ q → q ≤ hi →
      distance holding (clamp lo hi holding) ≤ distance holding q ∧
      (distance holding q = distance holding (clamp lo hi holding) ↔ q = clamp lo hi holding) := by
  refine ⟨clamp_mem_interval h holding, fun q hl hu ↦ ?_⟩
  have hgap := clamp_distance_gap (holding := holding) hl hu
  refine ⟨by omega, ?_⟩
  constructor
  · intro he
    have hz : distance (clamp lo hi holding) q = 0 := by omega
    have hsub := Int.natAbs_eq_zero.mp hz
    omega
  · rintro rfl
    rfl

/-- A hole in the feasible set can exclude the clamp and leave two nearest points. -/
theorem nonconvex_clamp_counterexample :
    (∀ q : Int, q = 0 ∨ q = 2 → 0 ≤ q ∧ q ≤ 2) ∧
    clamp 0 2 1 ≠ 0 ∧ clamp 0 2 1 ≠ 2 ∧
    distance 1 0 = 1 ∧ distance 1 2 = 1 ∧
    (∀ q : Int, q = 0 ∨ q = 2 → 1 ≤ distance 1 q) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, ?_⟩
  · rintro q (rfl | rfl) <;> decide
  · rintro q (rfl | rfl) <;> decide

end PrecedentLean.Level1
