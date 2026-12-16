import PrecedentLean.Core

namespace PrecedentLean.Dimensions
open PrecedentLean

/-- Zero-dependency finite enumeration of a domain's dimensions. -/
class FiniteDim (α : Type) where
  allDims     : List α
  mem_allDims : ∀ d : α, d ∈ allDims

instance {α : Type} [FiniteDim α] (P : α → Prop) [DecidablePred P] :
    Decidable (∀ d : α, P d) :=
  if h : ∀ d ∈ FiniteDim.allDims, P d then
    isTrue (fun d => h d (FiniteDim.mem_allDims d))
  else
    isFalse (fun hall => h (fun d _ => hall d))

/--
  Directional ordering on an integer-scaled dimension.
  Higher values favor `.plaintiff`; lower values favor `.defendant`.
  `leForSide s v₁ v₂` reads: "`v₂` is at least as favorable to `s` as `v₁`."
-/
def leForSide (s : Side) (v₁ v₂ : Int) : Prop :=
  match s with
  | .plaintiff => v₁ ≤ v₂
  | .defendant => v₂ ≤ v₁

instance (s : Side) (v₁ v₂ : Int) : Decidable (leForSide s v₁ v₂) := by
  cases s <;> dsimp [leForSide] <;> infer_instance

theorem leForSide_refl (s : Side) (v : Int) : leForSide s v v := by
  cases s <;> exact Int.le_refl v

theorem leForSide_trans {s : Side} {a b c : Int}
    (h₁ : leForSide s a b) (h₂ : leForSide s b c) : leForSide s a c := by
  cases s
  · exact Int.le_trans h₁ h₂
  · exact Int.le_trans h₂ h₁

theorem leForSide_flip (s : Side) (a b : Int) :
    leForSide s.flip a b ↔ leForSide s b a := by
  cases s <;> exact Iff.rfl

/-- Complete dimensional fact situation mapping every dimension to a value. -/
abbrev DimScenario (α : Type) := α → Int

/-- Threshold statement asserting `dim` is at least as favorable to `side` as `val`. -/
structure DimStatement (α : Type) where
  dim  : α
  val  : Int
  side : Side
  deriving DecidableEq, Repr

abbrev DimReason (α : Type) := List (DimStatement α)

def DimScenario.satisfies {α : Type} (X : DimScenario α) (st : DimStatement α) : Prop :=
  leForSide st.side st.val (X st.dim)

instance {α : Type} (X : DimScenario α) (st : DimStatement α) :
    Decidable (X.satisfies st) :=
  inferInstanceAs (Decidable (leForSide st.side st.val (X st.dim)))

def DimScenario.satisfiesReason {α : Type} (X : DimScenario α) (R : DimReason α) : Prop :=
  ∀ st ∈ R, X.satisfies st

instance {α : Type} (X : DimScenario α) (R : DimReason α) :
    Decidable (X.satisfiesReason R) :=
  inferInstanceAs (Decidable (∀ st ∈ R, X.satisfies st))

/-- Semantic entailment between dimensional reasons (Horty 2019). -/
def DimEntails {α : Type} (Z W : DimReason α) : Prop :=
  ∀ X : DimScenario α, X.satisfiesReason Z → X.satisfiesReason W

/-- Result-model strength ordering: `Y` is at least as strong as `X` for `s`. -/
def DimAtLeastAsStrong {α : Type} (s : Side) (X Y : DimScenario α) : Prop :=
  ∀ d : α, leForSide s (X d) (Y d)

instance {α : Type} [FiniteDim α] (s : Side) (X Y : DimScenario α) :
    Decidable (DimAtLeastAsStrong s X Y) :=
  inferInstanceAs (Decidable (∀ d : α, leForSide s (X d) (Y d)))

/-! ============================================================================
    PART A: HORTY (2019) NAIVE DIMENSIONAL REASON MODEL & COLLAPSE THEOREM
    ============================================================================ -/

structure NaiveDimCase (α : Type) where
  name           : String
  facts          : DimScenario α
  ratio          : DimReason α
  outcome        : Side
  ratio_nonempty : ratio ≠ []
  ratio_sat      : facts.satisfiesReason ratio
  ratio_polarity : ∀ st ∈ ratio, st.side = outcome

/-- Result Model: outcome `s` is forced in `X` iff some `s`-precedent is `≤_s X`. -/
def DimResultForced {α : Type} (Γ : List (NaiveDimCase α))
    (X : DimScenario α) (s : Side) : Prop :=
  ∃ c ∈ Γ, c.outcome = s ∧ DimAtLeastAsStrong s c.facts X

instance {α : Type} [FiniteDim α] (Γ : List (NaiveDimCase α))
    (X : DimScenario α) (s : Side) : Decidable (DimResultForced Γ X s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, _))

/-- Naive 2019 priority ordering `W <_c Z`. -/
def NaiveDimCaseOrder {α : Type} (c : NaiveDimCase α) (W Z : DimReason α) : Prop :=
  (∀ st ∈ W, st.side = c.outcome.flip) ∧
  (∀ st ∈ Z, st.side = c.outcome) ∧
  c.facts.satisfiesReason W ∧
  DimEntails Z c.ratio

def NaiveDimInconsistent {α : Type} (Γ : List (NaiveDimCase α)) : Prop :=
  ∃ W Z : DimReason α,
    (∃ c₁ ∈ Γ, NaiveDimCaseOrder c₁ W Z) ∧
    (∃ c₂ ∈ Γ, NaiveDimCaseOrder c₂ Z W)

def NaiveDimConsistent {α : Type} (Γ : List (NaiveDimCase α)) : Prop :=
  ¬ NaiveDimInconsistent Γ

def NaivePairwiseConflict {α : Type} (c₁ c₂ : NaiveDimCase α) : Prop :=
  c₁.outcome = c₂.outcome.flip ∧
  c₂.facts.satisfiesReason c₁.ratio ∧
  c₁.facts.satisfiesReason c₂.ratio

private theorem entails_nonempty_ratio_imp_nonempty {α : Type}
    {Z R : DimReason α} {s : Side}
    (hRne : R ≠ []) (hPol : ∀ st ∈ R, st.side = s) (hEnt : DimEntails Z R) :
    Z ≠ [] := by
  intro hZ
  subst hZ
  cases hR : R with
  | nil => exact hRne hR
  | cons st tl =>
    have hmem : st ∈ R := by simp [hR]
    have hside : st.side = s := hPol st hmem
    let X : DimScenario α := fun _ =>
      match s with
      | .plaintiff => st.val - 1
      | .defendant => st.val + 1
    have hsat : X.satisfies st := hEnt X (fun _ h => nomatch h) st hmem
    dsimp [DimScenario.satisfies] at hsat
    rw [hside] at hsat
    cases s <;> dsimp [X, leForSide] at hsat <;> omega

theorem naive_inconsistent_iff_pairwise {α : Type} (Γ : List (NaiveDimCase α)) :
    NaiveDimInconsistent Γ ↔ ∃ c₁ ∈ Γ, ∃ c₂ ∈ Γ, NaivePairwiseConflict c₁ c₂ := by
  constructor
  · rintro ⟨W, Z, ⟨c₁, hc₁, hW₁, hZ₁, hSatW, hEnt₁⟩, ⟨c₂, hc₂, hZ₂, hW₂, hSatZ, hEnt₂⟩⟩
    have hZne : Z ≠ [] :=
      entails_nonempty_ratio_imp_nonempty c₁.ratio_nonempty c₁.ratio_polarity hEnt₁
    refine ⟨c₁, hc₁, c₂, hc₂, ?_, hEnt₁ c₂.facts hSatZ, hEnt₂ c₁.facts hSatW⟩
    cases hZeq : Z with
    | nil => exact absurd hZeq hZne
    | cons z zs =>
      have hz : z ∈ Z := by simp [hZeq]
      exact (hZ₁ z hz).symm.trans (hZ₂ z hz)
  · rintro ⟨c₁, hc₁, c₂, hc₂, hflip, h12, h21⟩
    have hflip' : c₂.outcome = c₁.outcome.flip := by rw [hflip, Side.flip_flip]
    refine ⟨c₂.ratio, c₁.ratio, ?_, ?_⟩
    · refine ⟨c₁, hc₁, ?_, c₁.ratio_polarity, h21, fun _ h => h⟩
      intro st hst; rw [c₂.ratio_polarity st hst, hflip']
    · refine ⟨c₂, hc₂, ?_, c₂.ratio_polarity, h12, fun _ h => h⟩
      intro st hst; rw [c₁.ratio_polarity st hst, hflip]

/-- Naive 2019 Reason Model forcing: every valid opposing decision triggers inconsistency. -/
def NaiveDimForced {α : Type} (Γ : List (NaiveDimCase α))
    (X : DimScenario α) (s : Side) : Prop :=
  ∀ c_opp : NaiveDimCase α,
    c_opp.facts = X → c_opp.outcome = s.flip → NaiveDimInconsistent (c_opp :: Γ)

/--
  Machine-checked Horty (2019) Collapse Theorem (Anchor Theorem T2a):
  For any consistent case base over a non-empty finite set of dimensions,
  the naive dimensional Reason Model forces exactly the same outcomes as the Result Model.
-/
theorem naive_reason_collapses_to_result {α : Type} [FiniteDim α]
    (hdims : FiniteDim.allDims (α := α) ≠ [])
    (Γ : List (NaiveDimCase α)) (hcons : NaiveDimConsistent Γ)
    (X : DimScenario α) (s : Side) :
    NaiveDimForced Γ X s ↔ DimResultForced Γ X s := by
  constructor
  · intro hforced
    let maxRatio : DimReason α := FiniteDim.allDims.map (fun d => ⟨d, X d, s.flip⟩)
    let c_max : NaiveDimCase α :=
      { name           := "maximal_counter"
        facts          := X
        ratio          := maxRatio
        outcome        := s.flip
        ratio_nonempty := by simp [maxRatio, hdims]
        ratio_sat      := by
          intro st hst
          rcases List.mem_map.mp hst with ⟨d, _, rfl⟩
          exact leForSide_refl s.flip (X d)
        ratio_polarity := by
          intro st hst
          rcases List.mem_map.mp hst with ⟨d, _, rfl⟩
          rfl }
    have hinc := (naive_inconsistent_iff_pairwise (c_max :: Γ)).mp (hforced c_max rfl rfl)
    rcases hinc with ⟨c₁, hc₁, c₂, hc₂, hflip, h12, h21⟩
    rcases List.mem_cons.mp hc₁ with rfl | hc₁Γ
    · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
      · cases h : c_max.outcome <;> simp [Side.flip, h] at hflip
      · refine ⟨c₂, hc₂Γ, ?_, ?_⟩
        · have : c₂.outcome = c_max.outcome.flip := by rw [hflip, Side.flip_flip]
          simpa [c_max, Side.flip_flip] using this
        · intro d
          have hmem : (⟨d, X d, s.flip⟩ : DimStatement α) ∈ c_max.ratio :=
            List.mem_map.mpr ⟨d, FiniteDim.mem_allDims d, rfl⟩
          exact (leForSide_flip s (X d) (c₂.facts d)).mp (h12 _ hmem)
    · rcases List.mem_cons.mp hc₂ with rfl | hc₂Γ
      · refine ⟨c₁, hc₁Γ, by simpa [c_max, Side.flip_flip] using hflip, ?_⟩
        intro d
        have hmem : (⟨d, X d, s.flip⟩ : DimStatement α) ∈ c_max.ratio :=
          List.mem_map.mpr ⟨d, FiniteDim.mem_allDims d, rfl⟩
        exact (leForSide_flip s (X d) (c₁.facts d)).mp (h21 _ hmem)
      · exact False.elim (hcons ((naive_inconsistent_iff_pairwise Γ).mpr
          ⟨c₁, hc₁Γ, c₂, hc₂Γ, hflip, h12, h21⟩))
  · rintro ⟨c, hcΓ, hcout, hstrong⟩ c_opp hfacts hout
    rw [naive_inconsistent_iff_pairwise]
    refine ⟨c, List.mem_cons_of_mem c_opp hcΓ, c_opp, List.mem_cons_self, ?_, ?_, ?_⟩
    · rw [hcout, hout, Side.flip_flip]
    · intro st hst
      have hstSide : st.side = s := by rw [c.ratio_polarity st hst, hcout]
      have hsatC := c.ratio_sat st hst
      dsimp [DimScenario.satisfies] at hsatC ⊢
      rw [hstSide] at hsatC ⊢
      rw [hfacts]
      exact leForSide_trans hsatC (hstrong st.dim)
    · intro st hst
      have hstSide : st.side = s.flip := by rw [c_opp.ratio_polarity st hst, hout]
      have hsatO := c_opp.ratio_sat st hst
      dsimp [DimScenario.satisfies] at hsatO ⊢
      rw [hstSide] at hsatO ⊢
      rw [hfacts] at hsatO
      exact leForSide_trans hsatO ((leForSide_flip s (X st.dim) (c.facts st.dim)).mpr (hstrong st.dim))

/-! ============================================================================
    PART B: MODIFIED DIMENSIONAL REASON MODEL (CASE-LOCAL OPPOSING BOUNDS)
    ============================================================================ -/

/--
  Case-local opposing bound on a dimension (Horty 2021-style case formulation).
  - `capped lim`: ratio outweighs opposing values no stronger for `s.flip` than `lim`.
  - `unconstrained`: ratio overrides this dimension regardless of opposing magnitude.
-/
inductive OppBound where
  | capped (limit : Int)
  | unconstrained
  deriving DecidableEq, Repr

def OppBound.outweighs (s : Side) (b : OppBound) (val : Int) : Prop :=
  match b with
  | .unconstrained => True
  | .capped lim    => leForSide s.flip val lim

instance (s : Side) (b : OppBound) (val : Int) : Decidable (b.outweighs s val) := by
  cases b <;> dsimp [OppBound.outweighs] <;> infer_instance

/--
  Modified dimensional precedent case.
  `bound_coherence` enforces that the court's stated opposing bound is at least
  as broad as the actual facts `facts` decided in the case.
-/
structure ModDimCase (α : Type) where
  name            : String
  facts           : DimScenario α
  ratio           : DimReason α
  outcome         : Side
  oppBound        : α → OppBound
  ratio_nonempty  : ratio ≠ []
  ratio_sat       : facts.satisfiesReason ratio
  ratio_polarity  : ∀ st ∈ ratio, st.side = outcome
  bound_coherence : ∀ d : α, (oppBound d).outweighs outcome (facts d)

/-- Modified priority ordering `W <_c Z` using case-local opposing bounds. -/
def ModDimCaseOrder {α : Type} (c : ModDimCase α) (W Z : DimReason α) : Prop :=
  (∀ st ∈ W, st.side = c.outcome.flip) ∧
  (∀ st ∈ Z, st.side = c.outcome) ∧
  (∀ st ∈ W, (c.oppBound st.dim).outweighs c.outcome st.val) ∧
  DimEntails Z c.ratio

def ModDimInconsistent {α : Type} (Γ : List (ModDimCase α)) : Prop :=
  ∃ W Z : DimReason α,
    (∃ c₁ ∈ Γ, ModDimCaseOrder c₁ W Z) ∧
    (∃ c₂ ∈ Γ, ModDimCaseOrder c₂ Z W)

def ModDimConsistent {α : Type} (Γ : List (ModDimCase α)) : Prop :=
  ¬ ModDimInconsistent Γ

/-- Decidable pairwise conflict for modified dimensional precedents. -/
def ModPairwiseConflict {α : Type} (c₁ c₂ : ModDimCase α) : Prop :=
  c₁.outcome = c₂.outcome.flip ∧
  (∀ st ∈ c₁.ratio, (c₂.oppBound st.dim).outweighs c₂.outcome st.val) ∧
  (∀ st ∈ c₂.ratio, (c₁.oppBound st.dim).outweighs c₁.outcome st.val)

instance {α : Type} (c₁ c₂ : ModDimCase α) : Decidable (ModPairwiseConflict c₁ c₂) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem mod_pairwise_symm {α : Type} (c₁ c₂ : ModDimCase α) :
    ModPairwiseConflict c₁ c₂ → ModPairwiseConflict c₂ c₁ := by
  rintro ⟨hflip, h12, h21⟩
  exact ⟨by rw [hflip, Side.flip_flip], h21, h12⟩

theorem mod_pairwise_irrefl {α : Type} (c : ModDimCase α) :
    ¬ ModPairwiseConflict c c := by
  rintro ⟨hflip, _, _⟩
  cases h : c.outcome <;> simp [Side.flip, h] at hflip

-- Witness helpers to construct the worst-case scenario satisfying `W` within `c.oppBound`.
private def foldMax {α : Type} (l : List (DimStatement α)) (init : Int) : Int :=
  l.foldl (fun acc st => max acc st.val) init

private def foldMin {α : Type} (l : List (DimStatement α)) (init : Int) : Int :=
  l.foldl (fun acc st => min acc st.val) init

private theorem le_foldMax_init {α : Type} (l : List (DimStatement α)) (init : Int) :
    init ≤ foldMax l init := by
  induction l generalizing init with
  | nil => exact Int.le_refl _
  | cons hd tl ih =>
    exact Int.le_trans (by omega) (ih (max init hd.val))

private theorem mem_le_foldMax {α : Type} (l : List (DimStatement α)) (init : Int)
    {st : DimStatement α} (h : st ∈ l) : st.val ≤ foldMax l init := by
  induction l generalizing init with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact Int.le_trans (by dsimp only; omega) (le_foldMax_init tl _)
    | tail _ htl => exact ih (max init hd.val) htl

private theorem foldMin_le_init {α : Type} (l : List (DimStatement α)) (init : Int) :
    foldMin l init ≤ init := by
  induction l generalizing init with
  | nil => exact Int.le_refl _
  | cons hd tl ih =>
    exact Int.le_trans (ih (min init hd.val)) (by omega)

private theorem foldMin_le_mem {α : Type} (l : List (DimStatement α)) (init : Int)
    {st : DimStatement α} (h : st ∈ l) : foldMin l init ≤ st.val := by
  induction l generalizing init with
  | nil => cases h
  | cons hd tl ih =>
    cases h with
    | head => exact Int.le_trans (foldMin_le_init tl _) (by dsimp only; omega)
    | tail _ htl => exact ih (min init hd.val) htl

private def boundScenario {α : Type} (c : ModDimCase α) (W : DimReason α) : DimScenario α :=
  fun d =>
    match c.oppBound d with
    | .capped lim    => lim
    | .unconstrained =>
      match c.outcome.flip with
      | .plaintiff => foldMax W 0
      | .defendant => foldMin W 0

private theorem boundScenario_sat {α : Type} (c : ModDimCase α) (W : DimReason α)
    (hPol : ∀ st ∈ W, st.side = c.outcome.flip)
    (hOut : ∀ st ∈ W, (c.oppBound st.dim).outweighs c.outcome st.val) :
    (boundScenario c W).satisfiesReason W := by
  intro st hst
  have hside := hPol st hst
  have hout := hOut st hst
  dsimp [DimScenario.satisfies, boundScenario]
  rw [hside]
  cases hb : c.oppBound st.dim with
  | capped lim =>
    rw [hb] at hout
    exact hout
  | unconstrained =>
    cases hcf : c.outcome.flip with
    | plaintiff => exact mem_le_foldMax W 0 hst
    | defendant => exact foldMin_le_mem W 0 hst

/--
  Core Equivalence Theorem (Modified Dimensional Model):
  Quantified inconsistency over all reasons is equivalent to `O(|Γ|²)` decidable pairwise checks.
-/
theorem mod_inconsistent_iff_pairwise {α : Type} (Γ : List (ModDimCase α)) :
    ModDimInconsistent Γ ↔ ∃ c₁ ∈ Γ, ∃ c₂ ∈ Γ, ModPairwiseConflict c₁ c₂ := by
  constructor
  · rintro ⟨W, Z, ⟨c₁, hc₁, hW₁, hZ₁, hOut₁, hEnt₁⟩, ⟨c₂, hc₂, hZ₂, hW₂, hOut₂, hEnt₂⟩⟩
    have hZne : Z ≠ [] :=
      entails_nonempty_ratio_imp_nonempty c₁.ratio_nonempty c₁.ratio_polarity hEnt₁
    have hflip : c₁.outcome = c₂.outcome.flip := by
      cases hZeq : Z with
      | nil => exact absurd hZeq hZne
      | cons z zs =>
        have hz : z ∈ Z := by simp [hZeq]
        exact (hZ₁ z hz).symm.trans (hZ₂ z hz)
    have hflip' : c₂.outcome = c₁.outcome.flip := by rw [hflip, Side.flip_flip]
    refine ⟨c₁, hc₁, c₂, hc₂, hflip, ?_, ?_⟩
    · intro st hst
      have hsat := hEnt₁ (boundScenario c₂ Z) (boundScenario_sat c₂ Z hZ₂ hOut₂) st hst
      dsimp [DimScenario.satisfies, boundScenario] at hsat
      rw [c₁.ratio_polarity st hst, hflip] at hsat
      cases hb : c₂.oppBound st.dim with
      | unconstrained => trivial
      | capped lim => rw [hb] at hsat; exact hsat
    · intro st hst
      have hsat := hEnt₂ (boundScenario c₁ W) (boundScenario_sat c₁ W hW₁ hOut₁) st hst
      dsimp [DimScenario.satisfies, boundScenario] at hsat
      rw [c₂.ratio_polarity st hst, hflip'] at hsat
      cases hb : c₁.oppBound st.dim with
      | unconstrained => trivial
      | capped lim => rw [hb] at hsat; exact hsat
  · rintro ⟨c₁, hc₁, c₂, hc₂, hflip, h12, h21⟩
    have hflip' : c₂.outcome = c₁.outcome.flip := by rw [hflip, Side.flip_flip]
    refine ⟨c₂.ratio, c₁.ratio, ?_, ?_⟩
    · refine ⟨c₁, hc₁, ?_, c₁.ratio_polarity, h21, fun _ h => h⟩
      intro st hst; rw [c₂.ratio_polarity st hst, hflip']
    · refine ⟨c₂, hc₂, ?_, c₂.ratio_polarity, h12, fun _ h => h⟩
      intro st hst; rw [c₁.ratio_polarity st hst, hflip]

/-- Decidable forcing criterion in the Modified Dimensional Reason Model. -/
def ModDimRequired {α : Type} (Γ : List (ModDimCase α))
    (X : DimScenario α) (s : Side) : Prop :=
  ∃ c ∈ Γ,
    c.outcome = s ∧
    X.satisfiesReason c.ratio ∧
    ∀ d : α, (c.oppBound d).outweighs s (X d)

instance {α : Type} [FiniteDim α] (Γ : List (ModDimCase α))
    (X : DimScenario α) (s : Side) : Decidable (ModDimRequired Γ X s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, _))

/-- Soundness: whenever `ModDimRequired Γ X s` holds, every opposing decision conflicts with `Γ`. -/
theorem mod_required_forces_outcome {α : Type} (Γ : List (ModDimCase α))
    (X : DimScenario α) (s : Side) (hReq : ModDimRequired Γ X s) :
    ∀ c_opp : ModDimCase α,
      c_opp.facts = X → c_opp.outcome = s.flip → ModDimInconsistent (c_opp :: Γ) := by
  rcases hReq with ⟨c, hcΓ, hcout, hsatX, hboundX⟩
  intro c_opp hfacts hout
  rw [mod_inconsistent_iff_pairwise]
  refine ⟨c, List.mem_cons_of_mem c_opp hcΓ, c_opp, List.mem_cons_self, ?_, ?_, ?_⟩
  · rw [hcout, hout, Side.flip_flip]
  · intro st hst
    have hsat := hsatX st hst
    have hcoh := c_opp.bound_coherence st.dim
    rw [hfacts, hout] at hcoh
    dsimp [DimScenario.satisfies] at hsat
    rw [c.ratio_polarity st hst, hcout] at hsat
    rw [hout]
    cases hb : c_opp.oppBound st.dim with
    | unconstrained => trivial
    | capped lim =>
      rw [hb] at hcoh
      dsimp [OppBound.outweighs] at hcoh ⊢
      rw [Side.flip_flip] at hcoh ⊢
      exact leForSide_trans hsat hcoh
  · intro st hst
    have hsat := c_opp.ratio_sat st hst
    have hbx := hboundX st.dim
    dsimp [DimScenario.satisfies] at hsat
    rw [c_opp.ratio_polarity st hst, hout, hfacts] at hsat
    rw [hcout]
    cases hb : c.oppBound st.dim with
    | unconstrained => trivial
    | capped lim =>
      rw [hb] at hbx
      dsimp [OppBound.outweighs] at hbx ⊢
      exact leForSide_trans hsat hbx

/-- Helper to downgrade a `ModDimCase` to its underlying facts for Result-Model comparisons. -/
def ModDimCase.toNaive {α : Type} (c : ModDimCase α) : NaiveDimCase α :=
  { name           := c.name
    facts          := c.facts
    ratio          := c.ratio
    outcome        := c.outcome
    ratio_nonempty := c.ratio_nonempty
    ratio_sat      := c.ratio_sat
    ratio_polarity := c.ratio_polarity }

/-! ============================================================================
    PART C: PRAKKEN (2021, DEF. 15) INCOMPLETE DIMENSIONAL RULES (T2b)
    ============================================================================ -/

/--
  Prakken (2021, Section 5.4, Def. 15):
  Incomplete dimensional rule `rule : List (α × Int)` assigning threshold values
  only to the subset of dimensions included in the ratio, with no polarity tag required.
-/
structure PrakkenDimCase (α : Type) where
  name          : String
  facts         : DimScenario α
  rule          : List (α × Int)
  outcome       : Side
  rule_nonempty : rule ≠ []
  rule_sat      : ∀ pair ∈ rule, leForSide outcome pair.2 (facts pair.1)

/-- Prakken (2021, Section 5.4, Def. 15): `R ≤_s F|_R` without polarizing dimension values. -/
def PrakkenDimForced {α : Type} (Γ : List (PrakkenDimCase α))
    (X : DimScenario α) (s : Side) : Prop :=
  ∃ c ∈ Γ, c.outcome = s ∧ ∀ pair ∈ c.rule, leForSide s pair.2 (X pair.1)

instance {α : Type} (Γ : List (PrakkenDimCase α))
    (X : DimScenario α) (s : Side) : Decidable (PrakkenDimForced Γ X s) :=
  inferInstanceAs (Decidable (∃ c ∈ Γ, _))

/-- Faithful embedding of a `PrakkenDimCase` into `ModDimCase`. -/
def PrakkenDimCase.toModDim {α : Type} (c : PrakkenDimCase α) : ModDimCase α :=
  { name            := c.name
    facts           := c.facts
    ratio           := c.rule.map (fun p => ⟨p.1, p.2, c.outcome⟩)
    outcome         := c.outcome
    oppBound        := fun _ => .unconstrained
    ratio_nonempty  := by simp [c.rule_nonempty]
    ratio_sat       := by
      intro st hst
      rcases List.mem_map.mp hst with ⟨p, hp, rfl⟩
      exact c.rule_sat p hp
    ratio_polarity  := by
      intro st hst
      rcases List.mem_map.mp hst with ⟨p, _, rfl⟩
      rfl
    bound_coherence := fun _ => trivial }

/--
  Anchor Theorem T2b:
  Prakken (2021, Def. 15) incomplete dimensional rules embed faithfully into `ModDimCase`.
-/
theorem prakken_embeds_in_modDim {α : Type} (Γ : List (PrakkenDimCase α))
    (X : DimScenario α) (s : Side) :
    PrakkenDimForced Γ X s ↔ ModDimRequired (Γ.map PrakkenDimCase.toModDim) X s := by
  constructor
  · rintro ⟨c, hcΓ, hcout, hrule⟩
    refine ⟨c.toModDim, List.mem_map.mpr ⟨c, hcΓ, rfl⟩, hcout, ?_, fun _ => trivial⟩
    intro st hst
    rcases List.mem_map.mp hst with ⟨p, hp, rfl⟩
    dsimp [DimScenario.satisfies]
    rw [hcout]
    exact hrule p hp
  · rintro ⟨m, hm, hmout, hsat, _⟩
    rcases List.mem_map.mp hm with ⟨c, hcΓ, rfl⟩
    refine ⟨c, hcΓ, hmout, ?_⟩
    intro p hp
    have hmem : (⟨p.1, p.2, c.outcome⟩ : DimStatement α) ∈ c.toModDim.ratio :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    have hst := hsat _ hmem
    dsimp [DimScenario.satisfies] at hst
    cases hmout; exact hst

end PrecedentLean.Dimensions
