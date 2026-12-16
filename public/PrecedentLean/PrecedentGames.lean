import PrecedentLean.Paraconsistent

namespace PrecedentLean.PrecedentGames

variable {α : Type}

structure Filing (α : Type) where
  id : String
  scenario : Scenario α

/-- The baseline admits two-sided filings. Empty and one-sided filings are excluded. -/
def AdmissibleFiling (f : Filing α) : Prop :=
  ∀ s : Side, f.scenario.forSide s ≠ []

def MatchesFiling (f : Filing α) (r : Case α) : Prop :=
  r.name = f.id ∧ r.facts = f.scenario

def LegalReply (Γ : CaseBase α) (f : Filing α) (r : Case α) : Prop :=
  MatchesFiling f r ∧ Permissible Γ r

/-- The pool is reusable. The target may itself be filed if it appears in the pool. -/
def LitigantWinsWithin (n : Nat) (pool : List (Filing α)) (Γ : CaseBase α)
    (q : Scenario α) (s : Side) : Prop :=
  match n with
  | 0 => ParaForced Γ q s
  | n + 1 => ParaForced Γ q s ∨ ∃ f ∈ pool, AdmissibleFiling f ∧
      (∃ r, LegalReply Γ f r) ∧
      ∀ r, LegalReply Γ f r → LitigantWinsWithin n pool (r :: Γ) q s

private theorem mem_side {X : Scenario α} {x : Factor α} {s : Side} :
    x ∈ X.forSide s ↔ x ∈ X ∧ x.side = s := by simp [Scenario.forSide]

private def full (f : Filing α) (s : Side) (h : AdmissibleFiling f) : Case α where
  name := f.id
  facts := f.scenario
  ratio := f.scenario.forSide s
  outcome := s
  ratio_nonempty := h s
  ratio_in_facts := fun _ hx => (mem_side.mp hx).1
  ratio_polarity := fun _ hx => (mem_side.mp hx).2

private theorem consistent_sub [DecidableEq α] {A B : CaseBase α} (h : ∀ c ∈ A, c ∈ B)
    (hb : Consistent B) : Consistent A := by
  intro bad
  obtain ⟨a, ha, b, hb', conflict⟩ := (inconsistent_iff_pairwise_conflict A).mp bad
  exact hb ((inconsistent_iff_pairwise_conflict B).mpr ⟨a, h a ha, b, h b hb', conflict⟩)

private theorem conflict_symm {a b : Case α} (h : PairwiseConflict a b) :
    PairwiseConflict b a :=
  ⟨by rw [h.1, Side.flip_flip], h.2.2, h.2.1⟩

private theorem cons_safe [DecidableEq α] {Γ : CaseBase α} {r : Case α} (hΓ : Consistent Γ)
    (h : ¬ ∃ c ∈ Γ, PairwiseConflict r c) : Consistent (r :: Γ) := by
  intro bad
  obtain ⟨a, ha, b, hb, conflict⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  rcases List.mem_cons.mp ha with eq | ha' <;> rcases List.mem_cons.mp hb with eq' | hb'
  · rw [eq, eq'] at conflict
    have ne := conflict.1
    cases he : r.outcome <;> rw [he] at ne <;> contradiction
  · exact h ⟨_, hb', eq ▸ conflict⟩
  · exact h ⟨_, ha', eq' ▸ conflict_symm conflict⟩
  · exact hΓ ((inconsistent_iff_pairwise_conflict _).mpr ⟨_, ha', _, hb', conflict⟩)

/-- A blocker of each full ratio would put a conflicting pair in the augmented docket. -/
private theorem incompatible_blockers {f : Filing α} {hf : AdmissibleFiling f} {a b : Case α}
    (ha : PairwiseConflict (full f .plaintiff hf) a)
    (hb : PairwiseConflict (full f .defendant hf) b) : PairwiseConflict a b := by
  have oa : a.outcome = .defendant := by
    have e : Side.plaintiff = a.outcome.flip := ha.1
    cases he : a.outcome <;> rw [he] at e <;> first | rfl | contradiction
  have ob : b.outcome = .plaintiff := by
    have e : Side.defendant = b.outcome.flip := hb.1
    cases he : b.outcome <;> rw [he] at e <;> first | rfl | contradiction
  exact ⟨by rw [oa, ob]; rfl,
    fun x hx => hb.2.1 x (mem_side.mpr ⟨ha.2.2 x hx, (a.ratio_polarity x hx).trans oa⟩),
    fun x hx => ha.2.1 x (mem_side.mpr ⟨hb.2.2 x hx, (b.ratio_polarity x hx).trans ob⟩)⟩

variable [DecidableEq α]

def safeReply (d : Case α) (Γ : CaseBase α) (f : Filing α) (hf : AdmissibleFiling f) : Case α :=
  if ∃ c ∈ d :: Γ, PairwiseConflict (full f .plaintiff hf) c then full f .defendant hf
  else full f .plaintiff hf

theorem ghost_witness_safe_reply {d : Case α} {Γ : CaseBase α} (hc : Consistent (d :: Γ))
    (f : Filing α) (hf : AdmissibleFiling f) :
    LegalReply Γ f (safeReply d Γ f hf) ∧ Consistent (d :: safeReply d Γ f hf :: Γ) := by
  have finish (r : Case α) (hm : MatchesFiling f r) (hr : Consistent (r :: d :: Γ)) :
      LegalReply Γ f r ∧ Consistent (d :: r :: Γ) := by
    constructor
    · exact ⟨hm, consistent_sub (fun c hc' => by
        rcases List.mem_cons.mp hc' with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) hr⟩
    · apply consistent_sub _ hr
      intro c h
      simpa only [List.mem_cons, or_left_comm] using h
  unfold safeReply
  split
  · rename_i h
    apply finish _ ⟨rfl, rfl⟩ (cons_safe hc ?_)
    obtain ⟨a, ha, ea⟩ := h
    rintro ⟨b, hb, eb⟩
    exact hc ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨a, ha, b, hb, incompatible_blockers ea eb⟩)
  · rename_i h
    exact finish _ ⟨rfl, rfl⟩ (cons_safe hc h)

omit [DecidableEq α] in
theorem invariant_defense {I : CaseBase α → Prop} {pool : List (Filing α)}
    {q : Scenario α} {s : Side}
    (prevents : ∀ Γ, I Γ → ¬ ParaForced Γ q s)
    (preserves : ∀ Γ, I Γ → ∀ f ∈ pool, AdmissibleFiling f →
      ∃ r, LegalReply Γ f r ∧ I (r :: Γ)) (m : Nat) {Γ : CaseBase α} (hi : I Γ) :
    ¬ LitigantWinsWithin m pool Γ q s := by
  induction m generalizing Γ with
  | zero => exact prevents Γ hi
  | succ n ih =>
    rintro (terminal | ⟨f, hf, adm, _, wins⟩)
    · exact prevents Γ hi terminal
    · obtain ⟨r, hr, safe⟩ := preserves Γ hi f hf adm
      exact ih safe (wins r hr)

/-- No target nonemptiness premise is needed beyond the actual opposing ruling. -/
theorem all_horizon_court_defense {d : Case α} {Γ : CaseBase α} {q : Scenario α} {s : Side}
    (facts : d.facts = q) (side : d.outcome = s.flip) (hc : Consistent (d :: Γ))
    (pool : List (Filing α)) (m : Nat) : ¬ LitigantWinsWithin m pool Γ q s := by
  apply invariant_defense (I := fun B => Consistent (d :: B)) _ _ m hc
  · intro B safe forced
    obtain ⟨c, hm, sup, _⟩ := forced
    apply safe ((inconsistent_iff_pairwise_conflict _).mpr ?_)
    refine ⟨c, List.mem_cons_of_mem d hm, d, List.mem_cons_self, ?_⟩
    refine ⟨by rw [sup.1, side, Side.flip_flip], facts ▸ sup.2.1, ?_⟩
    intro x hx
    exact sup.2.2 x (mem_side.mpr ⟨facts ▸ d.ratio_in_facts x hx,
      (d.ratio_polarity x hx).trans side⟩)
  · intro B safe f _ adm
    exact ⟨safeReply d B f adm, ghost_witness_safe_reply safe f adm⟩

private def exampleFiling : Filing Nat :=
  ⟨String.ofList [], [⟨0, .plaintiff⟩, ⟨1, .defendant⟩, ⟨2, .defendant⟩]⟩

private def exampleTarget : Filing Nat :=
  ⟨String.ofList [], [⟨0, .plaintiff⟩, ⟨1, .defendant⟩]⟩

private theorem example_adm : AdmissibleFiling exampleFiling := by intro s; cases s <;> decide
private theorem target_adm : AdmissibleFiling exampleTarget := by intro s; cases s <;> decide

/-- Both holdings are permissible in the real docket. Only the plaintiff ruling
    immediately forces the distinct target; the selector retains an all-horizon defense. -/
theorem concrete_defense_witness :
    ∃ (f : Filing Nat) (q : Scenario Nat) (d p : Case Nat) (hf : AdmissibleFiling f),
      f.scenario ≠ q ∧ LegalReply [] f p ∧ LegalReply [] f (safeReply d [] f hf) ∧
      p.outcome ≠ (safeReply d [] f hf).outcome ∧ ParaForced [p] q .plaintiff ∧
      ¬ Consistent [d, p] ∧ Consistent [d, safeReply d [] f hf] ∧
      ∀ m, ¬ LitigantWinsWithin m [f] [safeReply d [] f hf] q .plaintiff := by
  let d := full exampleTarget .defendant target_adm
  let p := full exampleFiling .plaintiff example_adm
  have empty : Consistent ([] : CaseBase Nat) := by
    intro h
    simpa using (inconsistent_iff_pairwise_conflict _).mp h
  have hd : Consistent [d] := cons_safe empty (by simp)
  have safe := ghost_witness_safe_reply hd exampleFiling example_adm
  refine ⟨exampleFiling, exampleTarget.scenario, d, p, example_adm, by decide,
    ⟨⟨rfl, rfl⟩, cons_safe empty (by simp)⟩, safe.1, by decide, by decide, ?_, safe.2, ?_⟩
  · intro h
    exact h ((inconsistent_iff_pairwise_conflict _).mpr
      ⟨d, by simp, p, by simp, by decide⟩)
  · exact all_horizon_court_defense (d := d) rfl rfl safe.2 [exampleFiling]

/-- Histories are newest-first; pairs retain the identifier and facts of each filing. -/
def finalDocket (Γ : CaseBase α) (h : List (Filing α × Case α)) : CaseBase α :=
  h.map Prod.snd ++ Γ

def LegalHistory (Γ : CaseBase α) : List (Filing α × Case α) → Prop
  | [] => Consistent Γ
  | (f, r) :: hs => LegalHistory Γ hs ∧ AdmissibleFiling f ∧ LegalReply (finalDocket Γ hs) f r

private theorem history_iff (Γ : CaseBase α) (hs : List (Filing α × Case α)) :
    LegalHistory Γ hs ↔ Consistent (finalDocket Γ hs) ∧
      ∀ x ∈ hs, AdmissibleFiling x.1 ∧ MatchesFiling x.1 x.2 := by
  induction hs with
  | nil => simp [LegalHistory, finalDocket]
  | cons x hs ih =>
    rcases x with ⟨f,r⟩
    constructor
    · rintro ⟨past, adm, hm, consistent⟩
      refine ⟨consistent, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨adm, hm⟩
      · exact (ih.mp past).2 x hx
    · rintro ⟨consistent, hmatches⟩
      have now := hmatches (f,r) List.mem_cons_self
      apply And.intro (ih.mpr ⟨consistent_sub (fun _ hc => List.mem_cons_of_mem r hc) consistent,
        fun x hx => hmatches x (List.mem_cons_of_mem _ hx)⟩)
      exact ⟨now.1, now.2, consistent⟩

theorem history_permutation_invariance {Γ : CaseBase α} {a b : List (Filing α × Case α)}
    (legal : LegalHistory Γ a) (perm : a.Perm b) :
    LegalHistory Γ b ∧ ∀ q s,
      (Required (finalDocket Γ a) q s ↔ Required (finalDocket Γ b) q s) ∧
      (ParaForced (finalDocket Γ a) q s ↔ ParaForced (finalDocket Γ b) q s) := by
  have h := (history_iff Γ a).mp legal
  have mem {c : Case α} : c ∈ finalDocket Γ a ↔ c ∈ finalDocket Γ b := ((perm.map Prod.snd).append_right Γ).mem_iff
  have cb : Consistent (finalDocket Γ b) := consistent_sub (fun _ hb => mem.mpr hb) h.1
  refine ⟨(history_iff Γ b).mpr ⟨cb, fun x hx => h.2 x (perm.mem_iff.mpr hx)⟩, ?_⟩
  intro q s
  have required : Required (finalDocket Γ a) q s ↔ Required (finalDocket Γ b) q s := by
    constructor
    · rintro ⟨c, hc, rest⟩; exact ⟨c, mem.mp hc, rest⟩
    · rintro ⟨c, hc, rest⟩; exact ⟨c, mem.mpr hc, rest⟩
  exact ⟨required, (paraForced_conservative_extension _ h.1 q s).trans
    (required.trans (paraForced_conservative_extension _ cb q s).symm)⟩

private theorem admissible_full_reply {Γ : CaseBase α} {f : Filing α} (hf : AdmissibleFiling f)
    {r : Case α} (legal : LegalReply Γ f r) : LegalReply Γ f (full f r.outcome hf) := by
  have hc : Consistent Γ := consistent_sub (fun _ h => List.mem_cons_of_mem r h) legal.2
  refine ⟨⟨rfl, rfl⟩, cons_safe hc ?_⟩
  rintro ⟨b, hb, conf⟩
  apply legal.2 ((inconsistent_iff_pairwise_conflict _).mpr ?_)
  refine ⟨r, List.mem_cons_self, b, List.mem_cons_of_mem r hb, conf.1, ?_, ?_⟩
  · intro x hx
    exact conf.2.1 x (mem_side.mpr ⟨legal.1.2 ▸ r.ratio_in_facts x hx, r.ratio_polarity x hx⟩)
  · rw [legal.1.2]
    exact conf.2.2

/-- If a particular permissible loss makes a fixed follow-up win against every legal reply,
    that same filing already wins in the original docket. -/
theorem mandatory_loss_direct_collapse {Γ : CaseBase α} {l : Case α} {f : Filing α}
    {pool : List (Filing α)} {q : Scenario α} {s : Side}
    (hl : Permissible Γ l) (loss : l.outcome = s.flip) (hm : f ∈ pool)
    (adm : AdmissibleFiling f) (play : ∃ r, LegalReply (l :: Γ) f r)
    (wins : ∀ r, LegalReply (l :: Γ) f r → ParaForced (r :: l :: Γ) q s) :
    LitigantWinsWithin 1 pool Γ q s := by
  by_cases already : ParaForced Γ q s
  · exact Or.inl already
  have hc : Consistent Γ := consistent_sub (fun _ h => List.mem_cons_of_mem l h) hl
  have newSupport (r : Case α) (legal : LegalReply (l :: Γ) f r) : Supports r q s := by
    obtain ⟨c, h, sup, _⟩ := wins r legal
    rcases List.mem_cons.mp h with eq | tail
    · exact eq ▸ sup
    rcases List.mem_cons.mp tail with eq | old
    · have ne : s.flip ≠ s := by cases s <;> decide
      exact False.elim (ne (loss.symm.trans (eq ▸ sup.1)))
    · exact False.elim (already ((paraForced_conservative_extension Γ hc q s).mpr ⟨c, old, sup⟩))
  obtain ⟨w, hw⟩ := play
  have fullSup := newSupport _ (admissible_full_reply adm hw)
  have direct : LegalReply Γ f w := ⟨hw.1, consistent_sub (fun c h => by
    rcases List.mem_cons.mp h with eq | tail
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)) hw.2⟩
  refine Or.inr ⟨f, hm, adm, ⟨w, direct⟩, ?_⟩
  intro r hr
  have outcome : r.outcome = s := by
    by_cases yes : r.outcome = s
    · exact yes
    have both : Consistent (r :: l :: Γ) := cons_safe hl (by
      rintro ⟨c, h, conflict⟩
      rcases List.mem_cons.mp h with eq | old
      · have e := conflict.1
        rw [eq, loss, Side.flip_flip] at e
        exact yes e
      · exact hr.2 ((inconsistent_iff_pairwise_conflict _).mpr
          ⟨r, List.mem_cons_self, c, List.mem_cons_of_mem r old, conflict⟩))
    exact (newSupport r ⟨hr.1, both⟩).1
  apply (paraForced_conservative_extension _ hr.2 q s).mpr
  refine ⟨r, List.mem_cons_self, outcome, ?_, ?_⟩
  · intro x hx
    apply fullSup.2.1 x
    exact mem_side.mpr ⟨hr.1.2 ▸ r.ratio_in_facts x hx,
      (r.ratio_polarity x hx).trans (outcome.trans (newSupport w hw).1.symm)⟩
  · rw [hr.1.2]
    exact fullSup.2.2

end PrecedentLean.PrecedentGames
