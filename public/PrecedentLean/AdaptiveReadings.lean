import PrecedentLean.ContinuationMemory

namespace PrecedentLean.AdaptiveReadings
open PrecedentGames BoundedWidthGames UniformReadings ContinuationMemory

abbrev History := List (Filing Nat × Case Nat)
abbrev Policy := History → Filing Nat

/-- The policy sees the newest-first public transcript. A common reply extends both fixed worlds. -/
def Shared (π : Policy) (k : Nat) : Nat → History → CaseBase Nat → CaseBase Nat → Prop
  | 0, _, _, _ => True
  | n+1, h, A, B => ∃ r, LegalReplyBounded k A (π h) r ∧ LegalReplyBounded k B (π h) r ∧
      Shared π k n ((π h, r) :: h) (r :: A) (r :: B)

/-- At every still ambiguous prefix the chosen filing is admissible and playable in each world. -/
def Playable (π : Policy) (k : Nat) : Nat → History → CaseBase Nat → CaseBase Nat → Prop
  | 0, _, _, _ => True
  | n+1, h, A, B => AdmissibleFiling (π h) ∧
      (∃ r, LegalReplyBounded k A (π h) r) ∧ (∃ r, LegalReplyBounded k B (π h) r) ∧
      ∀ r, LegalReplyBounded k A (π h) r → LegalReplyBounded k B (π h) r →
        Playable π k n ((π h, r) :: h) (r :: A) (r :: B)

/-- Success by the deadline. A reply exclusive to one world resolves the reading immediately. -/
def Identifies (π : Policy) (k : Nat) : Nat → History → CaseBase Nat → CaseBase Nat → Prop
  | 0, _, _, _ => False
  | n+1, h, A, B => AdmissibleFiling (π h) ∧
      (∃ r, LegalReplyBounded k A (π h) r) ∧ (∃ r, LegalReplyBounded k B (π h) r) ∧
      ∀ r, LegalReplyBounded k A (π h) r → LegalReplyBounded k B (π h) r →
        Identifies π k n ((π h, r) :: h) (r :: A) (r :: B)

theorem identifies_iff_no_shared_transcript (π : Policy) (k n : Nat)
    (h : History) (A B : CaseBase Nat) :
    Identifies π k n h A B ↔ Playable π k n h A B ∧ ¬ Shared π k n h A B := by
  induction n generalizing h A B with
  | zero => simp [Identifies, Playable, Shared]
  | succ n ih =>
    constructor
    · rintro ⟨adm, a, b, next⟩
      refine ⟨⟨adm, a, b, fun r ha hb => ((ih _ _ _).mp (next r ha hb)).1⟩, ?_⟩
      rintro ⟨r, ha, hb, tail⟩
      exact ((ih _ _ _).mp (next r ha hb)).2 tail
    · rintro ⟨⟨adm, a, b, live⟩, no⟩
      exact ⟨adm, a, b, fun r ha hb => (ih _ _ _).mpr
        ⟨live r ha hb, fun tail => no ⟨r, ha, hb, tail⟩⟩⟩

private theorem restrict_reply {A B : CaseBase Nat} (inc : A ⊆ B) {k f r}
    (legal : LegalReplyBounded k B f r) : LegalReplyBounded k A f r := by
  refine ⟨⟨legal.1.1, ?_⟩, legal.2⟩
  intro bad
  obtain ⟨a, ha, b, hb, conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  have lift : r :: A ⊆ r :: B := by
    intro c hc
    exact List.mem_cons.mpr ((List.mem_cons.mp hc).imp_right (fun m => inc m))
  exact legal.1.2 ((inconsistent_iff_pairwise_conflict _).mpr ⟨a, lift ha, b, lift hb, conf⟩)

/-- Whatever the next filing, each playable stricter-world reply preserves docket inclusion. -/
theorem nested_obstruction (π : Policy) (k n : Nat) (h : History)
    {A B : CaseBase Nat} (inc : A ⊆ B) : ¬ Identifies π k n h A B := by
  induction n generalizing h A B with
  | zero => exact fun h => h
  | succ n ih =>
    rintro ⟨_, _, ⟨r, hr⟩, next⟩
    have inc' : r :: A ⊆ r :: B := by
      intro c hc
      exact List.mem_cons.mpr ((List.mem_cons.mp hc).imp_right (fun m => inc m))
    exact ih _ inc' (next r (restrict_reply inc hr) hr)

private theorem disjoint_one {r : Case Nat}
    (a : LegalReplyBounded 1 (Sharp.family.docket false) Sharp.filing r)
    (b : LegalReplyBounded 1 (Sharp.family.docket true) Sharp.filing r) : False := by
  apply Sharp.sharp_width.2.2.2.1
  refine ⟨r, ?_⟩
  intro ω _
  cases ω
  · exact a
  · exact b

theorem sharp_identification :
    Identifies (fun _ => Sharp.filing) 1 1 [] (Sharp.family.docket false)
      (Sharp.family.docket true) := by
  have localReply := Sharp.sharp_width.2.2.1
  obtain ⟨a, _, ha⟩ := localReply false (by decide) .plaintiff
  obtain ⟨b, _, hb⟩ := localReply true (by decide) .plaintiff
  exact ⟨Sharp.sharp_width.1, ⟨a, ha⟩, ⟨b, hb⟩, fun _ x y => disjoint_one x y⟩

/-- A publicly observable one-step difference coexists with ambiguity at every finite deadline,
even when the experimenter can choose any admissible filing based on the entire public history. -/
theorem separating_trace_without_identification :
    (∃ r, Trace 1 [] [(Sharp.filing, r)] ∧
      ¬ Trace 1 (Sharp.family.docket false) [(Sharp.filing, r)]) ∧
    (∀ (π : Policy) k n, ¬ Identifies π k n [] [] (Sharp.family.docket false)) := by
  obtain ⟨r, _, hr⟩ := Sharp.sharp_width.2.2.1 true (by decide) .plaintiff
  refine ⟨⟨r, ⟨Sharp.sharp_width.1, restrict_reply (A := []) (by simp) hr, True.intro⟩,
    fun tr => disjoint_one tr.2.1 hr⟩, ?_⟩
  intro π k n
  exact nested_obstruction π k n [] (by simp)

end PrecedentLean.AdaptiveReadings
