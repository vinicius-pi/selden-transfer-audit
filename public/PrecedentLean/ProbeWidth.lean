import PrecedentLean.AdaptiveReadings

namespace PrecedentLean.ProbeWidth
open PrecedentGames BoundedWidthGames UniformReadings ContinuationMemory

private abbrev base (ω : Bool) := Sharp.family.docket ω

def Survives (r : Case Nat) (ω : Bool) := LegalReplyBounded 1 (base ω) Sharp.filing r

/-- The next filing and its prescribed side are constant across all observations. -/
def Feasible (W : Bool → Prop) (B : Bool → CaseBase Nat) (k : Nat) :=
  ∃ x : Case Nat, x.outcome = .plaintiff ∧ ∀ ω, W ω → LegalReplyBounded k (B ω) Sharp.filing x

private theorem member (ω : Bool) : ω ∈ Sharp.family.readings := by cases ω <;> decide

private theorem positive_width {x : Case Nat} {B f k} (hx : LegalReplyBounded k B f x) :
    0 < k := by
  cases e : x.ratio with
  | nil => exact False.elim (x.ratio_nonempty e)
  | cons a t =>
    have bound := hx.2
    rw [e, List.length_cons] at bound
    omega

theorem before_iff (k : Nat) : Feasible (fun _ => True) base k ↔ 2 ≤ k := by
  constructor
  · rintro ⟨x, _, all⟩
    by_cases small : k ≤ 1
    · exfalso
      apply Sharp.sharp_width.2.2.2.1
      exact ⟨x, fun ω _ => ⟨(all ω trivial).1, Nat.le_trans (all ω trivial).2 small⟩⟩
    · omega
  · intro cap
    obtain ⟨x, side, all⟩ := Sharp.sharp_width.2.2.2.2 .plaintiff
    exact ⟨x, side, fun ω _ => ⟨(all ω (member ω)).1, Nat.le_trans (all ω (member ω)).2 cap⟩⟩

private theorem unique_survivor {r : Case Nat} {a b : Bool}
    (ha : Survives r a) (hb : Survives r b) : a = b := by
  cases a <;> cases b <;> try rfl
  all_goals
    exfalso
    apply Sharp.sharp_width.2.2.2.1
    refine ⟨r, ?_⟩
    intro ω _
    cases ω <;> assumption

theorem filtered_iff {r : Case Nat} {a : Bool} (ha : Survives r a) (k : Nat) :
    Feasible (Survives r) base k ↔ 1 ≤ k := by
  constructor
  · rintro ⟨x, _, all⟩
    exact positive_width (all a ha)
  · intro cap
    obtain ⟨x, side, legal⟩ := Sharp.sharp_width.2.2.1 a (member a) .plaintiff
    refine ⟨x, side, ?_⟩
    intro b hb
    have eq := unique_survivor ha hb
    subst b
    exact ⟨legal.1, Nat.le_trans legal.2 cap⟩

private theorem replay {r : Case Nat} {a : Bool} (ha : Survives r a) :
    LegalReplyBounded 1 (r :: base a) Sharp.filing r := by
  apply (reply_after_iff ha.1.2 1 Sharp.filing r).mpr
  refine ⟨ha, fun h => ?_⟩
  have op := h.1
  cases e : r.outcome <;> rw [e] at op <;> contradiction

theorem appended_iff {r : Case Nat} {a : Bool} (ha : Survives r a) (k : Nat) :
    Feasible (Survives r) (fun ω => r :: base ω) k ↔ r.outcome = .plaintiff ∧ 1 ≤ k := by
  constructor
  · rintro ⟨x, side, all⟩
    have legal := all a ha
    refine ⟨?_, positive_width legal⟩
    cases e : r.outcome with
    | plaintiff => rfl
    | defendant =>
      exfalso
      obtain ⟨old, clear⟩ := (reply_after_iff ha.1.2 k Sharp.filing x).mp legal
      have same : x.facts = r.facts := old.1.1.2.trans ha.1.1.2.symm
      exact clear ⟨by simp only [side, e, Side.flip], by rw [← same]; exact x.ratio_in_facts,
        by rw [same]; exact r.ratio_in_facts⟩
  · rintro ⟨side, cap⟩
    exact ⟨r, side, fun ω h => ⟨(replay h).1, Nat.le_trans (replay h).2 cap⟩⟩

/-- Every outcome is possible in both worlds. Every observed full ruling leaves a playable
refiling, including a defendant branch on which no plaintiff ruling of any width survives. -/
theorem branches_playable :
    (∀ a s, ∃ r : Case Nat, r.outcome = s ∧ Survives r a) ∧
    (∀ r a, Survives r a → LegalReplyBounded 1 (r :: base a) Sharp.filing r) :=
  ⟨fun a s => Sharp.sharp_width.2.2.1 a (member a) s, fun _ _ h => replay h⟩

end PrecedentLean.ProbeWidth
