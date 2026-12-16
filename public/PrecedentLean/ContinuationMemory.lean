import PrecedentLean.UniformReadings
import PrecedentLean.WidthOneRealization

namespace PrecedentLean.ContinuationMemory
open PrecedentGames BoundedWidthGames

/-- Observable transactions, in order of play. Each transition checks the actual filing and ratio. -/
def Trace (k : Nat) (B : CaseBase Nat) : List (Filing Nat × Case Nat) → Prop
  | [] => True
  | (f, r) :: rest =>
    AdmissibleFiling f ∧ LegalReplyBounded k B f r ∧ Trace k (r :: B) rest

def SameMenu (k : Nat) (A B : CaseBase Nat) : Prop :=
  ∀ f, AdmissibleFiling f → ∀ r, LegalReplyBounded k A f r ↔ LegalReplyBounded k B f r

private theorem restrict_cons {B : CaseBase Nat} {r : Case Nat} (ok : Consistent (r :: B)) :
    Consistent B := by
  intro bad
  obtain ⟨a, ha, b, hb, conflict⟩ := (inconsistent_iff_pairwise_conflict B).mp bad
  exact ok ((inconsistent_iff_pairwise_conflict _).mpr
    ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, conflict⟩)

/-- An accepted ruling removes exactly the conflicting replies from every future menu. -/
theorem reply_after_iff {B : CaseBase Nat} {r : Case Nat} (ok : Consistent (r :: B))
    (k : Nat) (f : Filing Nat) (x : Case Nat) :
    LegalReplyBounded k (r :: B) f x ↔ LegalReplyBounded k B f x ∧ ¬ PairwiseConflict x r := by
  have old := WidthOne.cons_iff (restrict_cons ok) x
  have fresh := WidthOne.cons_iff ok x
  constructor
  · rintro ⟨⟨hm, safe⟩, cap⟩
    have clear := fresh.mp safe
    exact ⟨⟨⟨hm, old.mpr (fun c hc => clear c (List.mem_cons_of_mem r hc))⟩, cap⟩,
      clear r List.mem_cons_self⟩
  · rintro ⟨⟨⟨hm, safe⟩, cap⟩, compatible⟩
    refine ⟨⟨hm, fresh.mpr ?_⟩, cap⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | tail
    · exact compatible
    · exact old.mp safe c tail

private theorem transfer {k : Nat} {A B : CaseBase Nat} (same : SameMenu k A B)
    (h : List (Filing Nat × Case Nat)) : Trace k A h → Trace k B h := by
  induction h generalizing A B with
  | nil => exact fun _ => True.intro
  | cons move tail ih =>
    obtain ⟨f, r⟩ := move
    rintro ⟨adm, legal, rest⟩
    have other := (same f adm r).mp legal
    refine ⟨adm, other, ih ?_ rest⟩
    intro g hg x
    rw [reply_after_iff legal.1.2, reply_after_iff other.1.2]
    exact and_congr (same g hg x) Iff.rfl

/-- At a fixed cap, the one-step public menu is a complete invariant of the finite legal
continuation language. A difference anywhere in that language has a one-move separator. -/
theorem same_menu_iff_all_continuations (k : Nat) (A B : CaseBase Nat) :
    SameMenu k A B ↔ ∀ h, Trace k A h ↔ Trace k B h := by
  constructor
  · intro same h
    exact ⟨transfer same h, transfer (fun f hf r => (same f hf r).symm) h⟩
  · intro all f hf r
    have one := all [(f, r)]
    simpa only [Trace, hf, true_and, and_true] using one

end PrecedentLean.ContinuationMemory
