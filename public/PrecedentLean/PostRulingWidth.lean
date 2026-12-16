import PrecedentLean.ProbeWidth

namespace PrecedentLean.PostRulingWidth
open PrecedentGames BoundedWidthGames UniformReadings ContinuationMemory ReplyObligations VerifiedSolver

variable {Reading : Type}

def Survives (F : ReadingFamily Reading) (probe : Filing Nat) (b : Nat) (r : Case Nat)
    (ω : Reading) : Prop :=
  ω ∈ F.readings ∧ LegalReplyBounded b (F.docket ω) probe r

/-- Both sides use the same observable ruling and the same follow-up filing and outcome.
The compatibility test is shared by all surviving worlds. -/
theorem post_width_iff (F : ReadingFamily Reading) (probe next : Filing Nat) (s : Side)
    (b k : Nat) (r : Case Nat) (possible : ∃ ω, Survives F probe b r ω) :
    (∃ x : Case Nat, x.outcome = s ∧ ∀ ω, Survives F probe b r ω →
      LegalReplyBounded k (r :: F.docket ω) next x) ↔
    ∃ x : Case Nat, x.outcome = s ∧ MatchesFiling next x ∧ x.ratio.length ≤ k ∧
      ¬ PairwiseConflict x r ∧ ∀ ω, Survives F probe b r ω →
        Hits (x.ratio.map Factor.id) (rows (F.docket ω) next s) := by
  obtain ⟨v, hv⟩ := possible
  constructor
  · rintro ⟨x, side, all⟩
    have split ω (h : Survives F probe b r ω) :=
      (reply_after_iff h.2.1.2 k next x).mp (all ω h)
    obtain ⟨old, clear⟩ := split v hv
    refine ⟨x, side, old.1.1, old.2, clear, ?_⟩
    intro ω h
    rw [← side]
    exact ((legal_ratio_iff_hits (F.consistent ω h.1) old.1.1).mp (split ω h).1).2
  · rintro ⟨x, side, hm, cap, clear, hits⟩
    refine ⟨x, side, fun ω h => (reply_after_iff h.2.1.2 k next x).mpr ⟨?_, clear⟩⟩
    exact (legal_ratio_iff_hits (F.consistent ω h.1) hm).mpr ⟨cap, by simpa only [side] using hits ω h⟩

/-- Filtering uses an executable pairwise check on each consistent input docket. -/
private def enabled (B : CaseBase Nat) (p : Filing Nat) (b : Nat) (r : Case Nat) : Bool :=
  decide (r.name = p.id ∧ r.facts = p.scenario ∧ r.ratio.length ≤ b ∧
    ∀ c ∈ B, ¬ PairwiseConflict r c)

private theorem enabled_iff {B p b r} (ok : Consistent B) :
    enabled B p b r = true ↔ LegalReplyBounded b B p r := by
  unfold enabled
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨name, facts, cap, clear⟩
    exact ⟨⟨⟨name, facts⟩, (WidthOne.cons_iff ok r).mpr clear⟩, cap⟩
  · rintro ⟨⟨hm, safe⟩, cap⟩
    exact ⟨hm.1, hm.2, cap, (WidthOne.cons_iff ok r).mp safe⟩

private theorem singleton_ok (r : Case Nat) : Consistent [r] := by
  intro bad
  obtain ⟨a, ha, b, hb, conf⟩ := (inconsistent_iff_pairwise_conflict _).mp bad
  rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb] at conf
  have op := conf.1
  cases e : r.outcome <;> rw [e] at op <;> contradiction

/-- The surviving historical rows and one additional singleton docket give the exact
bounded hitting-set test. The observation's obligations are charged only once. -/
theorem post_width_iff_hits (F : ReadingFamily Reading) (probe next : Filing Nat) (s : Side)
    (b k : Nat) (r : Case Nat) (possible : ∃ ω, Survives F probe b r ω) :
    (∃ x : Case Nat, x.outcome = s ∧ ∀ ω, Survives F probe b r ω →
      LegalReplyBounded k (r :: F.docket ω) next x) ↔
    ∃ S : List Nat, S.length ≤ k ∧ Hits S (rows [r] next s) ∧
      ∀ ω, Survives F probe b r ω → Hits S (rows (F.docket ω) next s) := by
  let live := F.readings.filter (fun ω => enabled (F.docket ω) probe b r)
  have member (ω) : ω ∈ live ↔ Survives F probe b r ω := by
    change ω ∈ F.readings.filter _ ↔ _
    rw [List.mem_filter]
    exact ⟨fun ⟨hw, yes⟩ => ⟨hw, (enabled_iff (F.consistent ω hw)).mp yes⟩,
      fun h => ⟨h.1, (enabled_iff (F.consistent ω h.1)).mpr h.2⟩⟩
  let tests : ReadingFamily (CaseBase Nat) := {
    readings := [r] :: live.map F.docket
    nonempty := by simp
    docket := id
    consistent := by
      intro B h
      rcases List.mem_cons.mp h with e | tail
      · subst B; exact singleton_ok r
      · obtain ⟨ω, hw, rfl⟩ := List.mem_map.mp tail
        exact F.consistent ω ((member ω).mp hw).1 }
  have rows_iff (S : List Nat) :
      Hits S (jointRows tests next s) ↔ Hits S (rows [r] next s) ∧
        ∀ ω, Survives F probe b r ω → Hits S (rows (F.docket ω) next s) := by
    constructor
    · intro h
      refine ⟨fun E he => h E (List.mem_flatMap.mpr ⟨[r], List.mem_cons_self, he⟩), ?_⟩
      intro ω hw E he
      exact h E (List.mem_flatMap.mpr ⟨F.docket ω, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨ω, (member ω).mpr hw, rfl⟩), he⟩)
    · rintro ⟨one, rest⟩ E he
      obtain ⟨B, hb, row⟩ := List.mem_flatMap.mp he
      rcases List.mem_cons.mp hb with e | tail
      · subst B; exact one E row
      · obtain ⟨ω, hw, rfl⟩ := List.mem_map.mp tail
        exact rest ω ((member ω).mp hw) E row
  have test_iff := uniform_side_reply_iff_hitting_set tests next s k
  rw [post_width_iff F probe next s b k r possible]
  constructor
  · rintro ⟨x, side, hm, cap, clear, hits⟩
    have single : LegalReplyBounded k [r] next x :=
      ⟨⟨hm, (WidthOne.cons_iff (singleton_ok r) x).mpr (by simpa using clear)⟩, cap⟩
    have one := ((legal_ratio_iff_hits (singleton_ok r) hm).mp single).2
    exact ⟨x.ratio.map Factor.id, by simpa using cap, side ▸ one, hits⟩
  · rintro ⟨S, cap, one, rest⟩
    obtain ⟨x, side, all⟩ := test_iff.mpr ⟨S, cap, (rows_iff S).mpr ⟨one, rest⟩⟩
    have hx := all [r] List.mem_cons_self
    refine ⟨x, side, hx.1.1, hx.2, (WidthOne.cons_iff (singleton_ok r) x).mp hx.1.2 r
      List.mem_cons_self, ?_⟩
    intro ω hw
    have ok := all (F.docket ω) (List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨ω, (member ω).mpr hw, rfl⟩))
    rw [← side]
    exact ((legal_ratio_iff_hits (F.consistent ω hw.1) hx.1.1).mp ok).2

/-- On the mandatory refiling control, a possible defendant observation leaves width one
after filtering, yet the general post-ruling rows have no hitting list at any cap. -/
theorem refiling_obstruction :
    ∃ r : Case Nat, r.outcome = .defendant ∧ Survives Sharp.family Sharp.filing 1 r false ∧
      ProbeWidth.Feasible (ProbeWidth.Survives r) Sharp.family.docket 1 ∧
      ∀ k, ¬ ∃ S : List Nat, S.length ≤ k ∧ Hits S (rows [r] Sharp.filing .plaintiff) ∧
        ∀ ω, Survives Sharp.family Sharp.filing 1 r ω →
          Hits S (rows (Sharp.family.docket ω) Sharp.filing .plaintiff) := by
  obtain ⟨r, side, hr⟩ := ProbeWidth.branches_playable.1 false .defendant
  have live : Survives Sharp.family Sharp.filing 1 r false := ⟨by decide, hr⟩
  refine ⟨r, side, live, (ProbeWidth.filtered_iff hr 1).mpr (Nat.le_refl 1), ?_⟩
  intro k hit
  obtain ⟨x, sx, all⟩ := (post_width_iff_hits Sharp.family Sharp.filing Sharp.filing .plaintiff
    1 k r ⟨false, live⟩).mpr hit
  have feasible : ProbeWidth.Feasible (ProbeWidth.Survives r)
      (fun ω => r :: Sharp.family.docket ω) k := by
    refine ⟨x, sx, fun ω hw => all ω ⟨?_, hw⟩⟩
    cases ω <;> decide
  have opposite := ((ProbeWidth.appended_iff hr k).mp feasible).1
  rw [side] at opposite
  contradiction

namespace Overlap

private abbrev atom (s : Side) (i : Nat) : Factor Nat := ⟨i,s⟩

private def filing (j : Nat) : Filing Nat :=
  ⟨String.ofList [], [atom .plaintiff 0, atom .plaintiff j, atom .defendant 0, atom .defendant j]⟩

private def guardCase (s : Side) (j other : Nat) : Case Nat where
  name := String.ofList []
  facts := [atom s 0, atom s j, atom s.flip other]
  ratio := [atom s 0, atom s j]
  outcome := s
  ratio_nonempty := by simp
  ratio_in_facts := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    exact hx.imp_right Or.inl
  ratio_polarity := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

private def docket (a : Bool) : CaseBase Nat :=
  [guardCase .plaintiff 1 (if a then 0 else 1), guardCase .defendant 1 (if a then 0 else 1),
   guardCase .plaintiff 2 (if a then 2 else 0), guardCase .defendant 2 (if a then 2 else 0)]

def family : ReadingFamily Bool where
  readings := [false,true]
  nonempty := by decide
  docket := docket
  consistent a _ := by
    intro bad
    have h := (inconsistent_iff_pairwise_conflict _).mp bad
    cases a <;> revert h <;> decide

def probe := filing 1
def followup := filing 2

def unitRuling (j : Nat) (s : Side) (useSecond : Bool) : Case Nat where
  name := (filing j).id
  facts := (filing j).scenario
  ratio := [atom s (if useSecond then j else 0)]
  outcome := s
  ratio_nonempty := by simp
  ratio_in_facts := by cases s <;> cases useSecond <;> simp [SubFactors, filing, atom]
  ratio_polarity := by simp

private theorem mem (a : Bool) : a ∈ family.readings := by cases a <;> decide

private theorem unit_legal (j : Nat) (s : Side) (a bit : Bool)
    (rowsHit : Hits ((unitRuling j s bit).ratio.map Factor.id) (rows (docket a) (filing j) s)) :
    LegalReplyBounded 1 (docket a) (filing j) (unitRuling j s bit) :=
  (legal_ratio_iff_hits (family.consistent a (mem a)) ⟨rfl,rfl⟩).mpr ⟨Nat.le_refl 1, rowsHit⟩

theorem four_probe_replies (a : Bool) (s : Side) :
    Survives family probe 1 (unitRuling 1 s a) a := by
  refine ⟨mem a, unit_legal _ _ _ _ ?_⟩
  unfold Hits
  cases a <;> cases s <;> decide

private theorem ratio_single {r : Case Nat} {a : Bool} (hr : Survives family probe 1 r a) :
    r.ratio = [atom r.outcome (if a then 1 else 0)] := by
  have row (s : Side) : [if a then 1 else 0] ∈ rows (docket a) probe s := by
    cases a <;> cases s <;> decide
  have hh := ((legal_ratio_iff_hits (family.consistent a hr.1) hr.2.1.1).mp hr.2).2
  obtain ⟨i, hi, hits⟩ := hh _ (row r.outcome)
  obtain ⟨x, hx, eq⟩ := List.mem_map.mp hits
  have id : x.id = (if a then 1 else 0) := eq.trans (List.mem_singleton.mp hi)
  have pol := r.ratio_polarity x hx
  have cap := hr.2.2
  cases e : r.ratio with
  | nil => exact False.elim (r.ratio_nonempty e)
  | cons y ys =>
    cases ys with
    | nil =>
      rw [e] at hx
      have xy : x = y := List.mem_singleton.mp hx
      subst y
      cases x with
      | mk n t =>
        change n = _ at id
        change t = _ at pol
        simp only [atom, id, pol]
    | cons z zs => simp [e] at cap

private theorem survivor_unique {r : Case Nat} {a b : Bool}
    (ha : Survives family probe 1 r a) (hb : Survives family probe 1 r b) : a = b := by
  have eq := (ratio_single ha).symm.trans (ratio_single hb)
  cases a <;> cases b <;> simp_all [atom]

private theorem cap_positive {B f k} {x : Case Nat} (h : LegalReplyBounded k B f x) : 1 ≤ k := by
  have cap := h.2
  cases e : x.ratio with
  | nil => exact False.elim (x.ratio_nonempty e)
  | cons y ys => rw [e, List.length_cons] at cap; omega

theorem before_iff (k : Nat) :
    (∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ a ∈ family.readings,
      LegalReplyBounded k (docket a) followup x) ↔ 2 ≤ k := by
  refine (uniform_side_reply_iff_hitting_set family followup .plaintiff k).trans ?_
  constructor
  · rintro ⟨S, cap, hits⟩
    have lower := packing_lower_bound
      (show checkPacking (jointRows family followup .plaintiff) [[0],[2]] 2 = true by decide) hits
    omega
  · intro cap
    refine ⟨[0,2], cap, ?_⟩
    unfold Hits
    decide

/-- All caps and every full legal probe reply. The same singleton works before and after
append on every surviving docket. Both filings and the follow-up side are fixed. -/
theorem every_branch_iff (k : Nat) (r : Case Nat) (possible : ∃ a, Survives family probe 1 r a) :
    (∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ b, Survives family probe 1 r b →
      LegalReplyBounded k (docket b) followup x ∧
      LegalReplyBounded k (r :: docket b) followup x) ↔ 1 ≤ k := by
  obtain ⟨a, ha⟩ := possible
  constructor
  · rintro ⟨x, _, hx⟩
    exact cap_positive (hx a ha).1
  · intro cap
    let x := unitRuling 2 .plaintiff (!a)
    have old : LegalReplyBounded 1 (docket a) followup x := by
      apply unit_legal
      unfold Hits
      cases a <;> decide
    have clear : ¬ PairwiseConflict x r := by
      have facts := ha.2.1.1.2
      have ratio := ratio_single ha
      unfold PairwiseConflict
      rw [facts, ratio]
      cases e : r.outcome <;> cases a <;> decide
    have legal : LegalReplyBounded k (docket a) followup x := ⟨old.1, Nat.le_trans old.2 cap⟩
    refine ⟨x, rfl, ?_⟩
    intro b hb
    obtain rfl := survivor_unique ha hb
    exact ⟨legal, (reply_after_iff ha.2.1.2 k followup x).mpr ⟨legal,clear⟩⟩

theorem filings_admissible : AdmissibleFiling probe ∧ AdmissibleFiling followup := by
  constructor <;> intro s <;> cases s <;> decide

end Overlap
end PrecedentLean.PostRulingWidth
