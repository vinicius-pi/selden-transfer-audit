import PrecedentLean.EpistemicHohfeldian
import PrecedentLean.ReplyObligations

namespace PrecedentLean.UniformReadings

open PrecedentGames BoundedWidthGames ReplyObligations VerifiedSolver

structure ReadingFamily (Reading : Type) where
  readings : List Reading
  nonempty : readings ≠ []
  docket : Reading → CaseBase Nat
  consistent : ∀ ω ∈ readings, Consistent (docket ω)

variable {Reading : Type}

def ReadingFamily.toInvocable (F : ReadingFamily Reading) :
    EpistemicHohfeldian.Invocable Reading where
  admits ω := ω ∈ F.readings
  inhabited := by
    cases e : F.readings with
    | nil => exact False.elim (F.nonempty e)
    | cons ω ws => exact ⟨ω, List.mem_cons_self⟩

/-- One observable filing and ruling extend every admitted docket at the same reading. -/
def ReadingFamily.afterReply (F : ReadingFamily Reading) (f : Filing Nat) (r : Case Nat)
    (legal : ∀ ω, F.toInvocable.admits ω → LegalReply (F.docket ω) f r) :
    ReadingFamily Reading where
  readings := F.readings
  nonempty := F.nonempty
  docket ω := finalDocket (F.docket ω) [(f, r)]
  consistent ω hω := (legal ω hω).2

def jointRows (F : ReadingFamily Reading) (f : Filing Nat) (s : Side) :=
  F.readings.flatMap fun ω => rows (F.docket ω) f s

theorem uniform_legal_ratio_iff_hits (F : ReadingFamily Reading)
    {f : Filing Nat} {r : Case Nat} {k : Nat} (hm : MatchesFiling f r) :
    (∀ ω, F.toInvocable.admits ω → LegalReplyBounded k (F.docket ω) f r) ↔
      r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (jointRows F f r.outcome) := by
  constructor
  · intro legal
    obtain ⟨ω, hω⟩ := F.toInvocable.inhabited
    refine ⟨(legal ω hω).2, ?_⟩
    intro E hE
    obtain ⟨v, hv, row⟩ := List.mem_flatMap.mp hE
    exact ((legal_ratio_iff_hits (F.consistent v hv) hm).mp (legal v hv)).2 E row
  · rintro ⟨cap, hits⟩ ω hω
    apply (legal_ratio_iff_hits (F.consistent ω hω) hm).mpr
    exact ⟨cap, fun E row => hits E (List.mem_flatMap.mpr ⟨ω, hω, row⟩)⟩

private abbrev atom (s : Side) (i : Nat) : Factor Nat := ⟨i, s⟩

private theorem atom_in_filing {f : Filing Nat} {s i}
    (h : i ∈ (f.scenario.forSide s).map Factor.id) : atom s i ∈ f.scenario := by
  obtain ⟨⟨n, t⟩, hm, rfl⟩ := List.mem_map.mp h
  obtain ⟨mem, eq⟩ := List.mem_filter.mp hm
  obtain rfl : t = s := beq_iff_eq.mp eq
  exact mem

private theorem row_subset {B : CaseBase Nat} {f s E} (h : E ∈ rows B f s) :
    E ⊆ (f.scenario.forSide s).map Factor.id := by
  rcases List.mem_cons.mp h with rfl | rest
  · exact fun _ hx => hx
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp rest
    exact fun _ hx => (List.mem_filter.mp hx).1

theorem uniform_side_reply_iff_hitting_set (F : ReadingFamily Reading)
    (f : Filing Nat) (s : Side) (k : Nat) :
    (∃ r : Case Nat, r.outcome = s ∧
      ∀ ω, F.toInvocable.admits ω → LegalReplyBounded k (F.docket ω) f r) ↔
      ∃ S : List Nat, S.length ≤ k ∧ Hits S (jointRows F f s) := by
  obtain ⟨v, hv⟩ := F.toInvocable.inhabited
  constructor
  · rintro ⟨r, rfl, legal⟩
    obtain ⟨cap, hits⟩ :=
      (uniform_legal_ratio_iff_hits F (legal v hv).1.1).mp legal
    exact ⟨_, by simpa only [List.length_map] using cap, hits⟩
  · rintro ⟨S, cap, hits⟩
    let ids := (f.scenario.forSide s).map Factor.id
    let cited := S.filter (fun i => i ∈ ids)
    have keep : Hits cited (jointRows F f s) := by
      intro E hE
      obtain ⟨i, hi, hs⟩ := hits E hE
      obtain ⟨ω, _, row⟩ := List.mem_flatMap.mp hE
      exact ⟨i, hi, List.mem_filter.mpr ⟨hs, decide_eq_true (row_subset row hi)⟩⟩
    have leading : ids ∈ rows (F.docket v) f s := List.mem_cons_self
    obtain ⟨i, _, hi⟩ := keep ids (List.mem_flatMap.mpr ⟨v, hv, leading⟩)
    let r : Case Nat := {
      name := f.id, facts := f.scenario, ratio := cited.map (atom s), outcome := s
      ratio_nonempty := fun e => List.not_mem_nil (e ▸ List.mem_map.mpr ⟨i, hi, rfl⟩)
      ratio_in_facts := by
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
        exact atom_in_filing (f := f) (s := s) (of_decide_eq_true (List.mem_filter.mp hj).2)
      ratio_polarity := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
        rfl }
    refine ⟨r, rfl, (uniform_legal_ratio_iff_hits F (f := f) (r := r) ⟨rfl, rfl⟩).mpr ⟨?_, ?_⟩⟩
    · change (cited.map (atom s)).length ≤ k
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) cap
    · intro E row
      obtain ⟨j, hj, hc⟩ := keep E row
      exact ⟨j, hj, List.mem_map.mpr ⟨atom s j, List.mem_map.mpr ⟨j, hc, rfl⟩, rfl⟩⟩

theorem empty_row_blocks_every_width (F : ReadingFamily Reading) (f : Filing Nat) (s : Side)
    (empty : [] ∈ jointRows F f s) (k : Nat) :
    ¬ ∃ r : Case Nat, r.outcome = s ∧
      ∀ ω, F.toInvocable.admits ω → LegalReplyBounded k (F.docket ω) f r := by
  intro reply
  obtain ⟨_, _, hits⟩ := (uniform_side_reply_iff_hitting_set F f s k).mp reply
  obtain ⟨_, impossible, _⟩ := hits [] empty
  exact List.not_mem_nil impossible

private theorem consistent_subset {A B : CaseBase Nat} (inc : A ⊆ B) (ok : Consistent B) :
    Consistent A := by
  intro bad
  obtain ⟨a, ha, b, hb, conf⟩ := (inconsistent_iff_pairwise_conflict A).mp bad
  exact ok ((inconsistent_iff_pairwise_conflict B).mpr ⟨a, inc ha, b, inc hb, conf⟩)

def withGhost (F : ReadingFamily Reading) (d : Reading → Case Nat)
    (ok : ∀ ω ∈ F.readings, Consistent (d ω :: F.docket ω)) : ReadingFamily Reading :=
  { F with docket := fun ω => d ω :: F.docket ω, consistent := ok }

/-- The ghost invariant gives an opposing ruling on the target after this particular reply. -/
theorem uniform_ghost_safe_iff_hits (F : ReadingFamily Reading) (d : Reading → Case Nat)
    {q : Scenario Nat} {s : Side} (facts : ∀ ω ∈ F.readings, (d ω).facts = q)
    (opp : ∀ ω ∈ F.readings, (d ω).outcome = s.flip)
    (ok : ∀ ω ∈ F.readings, Consistent (d ω :: F.docket ω))
    {f : Filing Nat} {r : Case Nat} {k : Nat} (hm : MatchesFiling f r) :
    (∀ ω ∈ F.readings, LegalReplyBounded k (F.docket ω) f r ∧
      Consistent (d ω :: r :: F.docket ω) ∧ ¬ ParaForced (r :: F.docket ω) q s) ↔
      r.ratio.length ≤ k ∧ Hits (r.ratio.map Factor.id) (jointRows (withGhost F d ok) f r.outcome) := by
  rw [← uniform_legal_ratio_iff_hits (withGhost F d ok) hm]
  constructor
  · intro safe ω hω
    obtain ⟨legal, inv, _⟩ := safe ω hω
    refine ⟨⟨hm, consistent_subset ?_ inv⟩, legal.2⟩
    intro c hc
    change c ∈ r :: d ω :: F.docket ω at hc
    simpa only [List.mem_cons, or_left_comm] using hc
  · intro legal ω hω
    have aug := legal ω hω
    have base : Consistent (r :: d ω :: F.docket ω) := aug.1.2
    have inv : Consistent (d ω :: r :: F.docket ω) := by
      apply consistent_subset _ base
      intro c hc
      simpa only [List.mem_cons, or_left_comm] using hc
    refine ⟨⟨⟨hm, consistent_subset (fun _ h => List.mem_cons_of_mem _ h) inv⟩, aug.2⟩, inv, ?_⟩
    exact all_horizon_court_defense (facts ω hω) (opp ω hω) inv [] 0

namespace Sharp

def filing : Filing Nat :=
  ⟨String.ofList [], [atom .plaintiff 0, atom .plaintiff 1, atom .defendant 0, atom .defendant 1]⟩

private def historical (s : Side) (j : Nat) : Case Nat where
  name := String.ofList []
  facts := [atom s 0, atom s 1, atom s.flip j]
  ratio := [atom s 0, atom s 1]
  outcome := s
  ratio_nonempty := by simp
  ratio_in_facts := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  ratio_polarity := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

private def docket (ω : Bool) : CaseBase Nat :=
  let j := if ω then 0 else 1
  [historical .plaintiff j, historical .defendant j]

def family : ReadingFamily Bool where
  readings := [false, true]
  nonempty := by decide
  docket := docket
  consistent ω _ := by
    intro bad
    have h := (inconsistent_iff_pairwise_conflict _).mp bad
    cases ω <;> revert h <;> decide

/-- Both outcomes have the same two disjoint singleton requirements across readings. -/
theorem sharp_width :
    AdmissibleFiling filing ∧ Consistent (family.readings.flatMap family.docket) ∧
    (∀ ω ∈ family.readings, ∀ s : Side, ∃ r : Case Nat,
      r.outcome = s ∧ LegalReplyBounded 1 (family.docket ω) filing r) ∧
    (¬ ∃ r : Case Nat, ∀ ω ∈ family.readings, LegalReplyBounded 1 (family.docket ω) filing r) ∧
    (∀ s : Side, ∃ r : Case Nat, r.outcome = s ∧
      ∀ ω ∈ family.readings, LegalReplyBounded 2 (family.docket ω) filing r) := by
  refine ⟨by intro s; cases s <;> decide, ?_, ?_, ?_, ?_⟩
  · intro bad
    have h := (inconsistent_iff_pairwise_conflict _).mp bad
    revert h
    decide
  · intro ω hω s
    let single : ReadingFamily Bool := {
      readings := [ω], nonempty := by simp, docket := family.docket
      consistent := by
        intro v hv
        have e : v = ω := List.mem_singleton.mp hv
        exact e.symm ▸ family.consistent ω hω }
    have one : ∃ S : List Nat, S.length ≤ 1 ∧ Hits S (jointRows single filing s) := by
      refine ⟨[if ω then 1 else 0], by simp, ?_⟩
      change ∀ E ∈ rows (docket ω) filing s ++ [], ∃ i ∈ E, i ∈ [if ω then 1 else 0]
      cases ω <;> cases s <;> decide
    obtain ⟨r, side, hr⟩ := (uniform_side_reply_iff_hitting_set single filing s 1).mpr one
    exact ⟨r, side, hr ω List.mem_cons_self⟩
  · rintro ⟨r, hr⟩
    obtain ⟨S, cap, hits⟩ :=
      (uniform_side_reply_iff_hitting_set family filing r.outcome 1).mp ⟨r, rfl, hr⟩
    have packed (s : Side) : checkPacking (jointRows family filing s) [[0], [1]] 2 = true := by
      cases s <;> decide
    have lower := packing_lower_bound (packed r.outcome) hits
    omega
  · intro s
    apply (uniform_side_reply_iff_hitting_set family filing s 2).mpr
    refine ⟨[0, 1], by decide, ?_⟩
    unfold Hits
    cases s <;> decide

end Sharp
end PrecedentLean.UniformReadings
