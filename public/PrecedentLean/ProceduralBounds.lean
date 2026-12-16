import PrecedentLean.Core

namespace PrecedentLean.ProceduralBounds

structure LiabilityBounds (Ω : Nat → Prop) where
  lower : Nat
  upper : Nat
  lower_mem : Ω lower
  upper_mem : Ω upper
  bounded : ∀ q, Ω q → lower ≤ q ∧ q ≤ upper

inductive MeritsStatus where
  | determinate (amount : Nat)
  | unresolved (lower upper : Nat)
  deriving DecidableEq, Repr

inductive ProceduralPosition where
  | noPriorSeizure
  | heldByClaimant (amount : Nat)

inductive ProceduralAction where
  | collect (amount : Nat)
  | leaveUndisturbed (amount : Nat)

variable {Ω : Nat → Prop}

def merits (b : LiabilityBounds Ω) : MeritsStatus :=
  if b.lower = b.upper then .determinate b.lower else .unresolved b.lower b.upper

def MeritsInvariant (W : Nat → Prop) : Prop :=
  ∃ q, W q ∧ ∀ r, W r → r = q

theorem merits_invariant_iff (b : LiabilityBounds Ω) :
    MeritsInvariant Ω ↔ b.lower = b.upper := by
  constructor
  · rintro ⟨_,_,h⟩
    exact (h _ b.lower_mem).trans (h _ b.upper_mem).symm
  · intro h
    refine ⟨_,b.lower_mem,fun q hq => ?_⟩
    have := b.bounded q hq
    omega

/-- Restricted fixture policy in quarter-damage units, with no grant to seize. -/
inductive Ruling (b : LiabilityBounds Ω) : ProceduralPosition → ProceduralAction → Prop
  | ordinary : Ruling b .noPriorSeizure (.collect b.lower)
  | protectedPossession : Ruling b (.heldByClaimant b.upper) (.leaveUndisturbed b.upper)

def ActionDeterminate (b : LiabilityBounds Ω) (p : ProceduralPosition) : Prop :=
  ∃ a, Ruling b p a ∧ ∀ a', Ruling b p a' → a' = a

theorem ruling_functional {b : LiabilityBounds Ω} {p : ProceduralPosition}
    {a a' : ProceduralAction} (h : Ruling b p a) (h' : Ruling b p a') : a = a' := by
  cases h <;> cases h' <;> rfl

def BK19aInvocable (q : Nat) : Prop := q = 1 ∨ q = 2

/-- Hilkhot Nizkei Mamon 2:6, private domain. -/
def BK19aBounds : LiabilityBounds BK19aInvocable where
  lower := 1
  upper := 2
  lower_mem := .inl rfl
  upper_mem := .inr rfl
  bounded := by intro q h; unfold BK19aInvocable at h; omega

theorem BK19a_merits_unresolved : merits BK19aBounds = .unresolved 1 2 := rfl

theorem BK19a_ordinary : Ruling BK19aBounds .noPriorSeizure (.collect 1) := .ordinary

theorem BK19a_half_protected :
    Ruling BK19aBounds (.heldByClaimant 2) (.leaveUndisturbed 2) := .protectedPossession

theorem BK19a_procedure_without_merits_invariance :
    ¬ MeritsInvariant BK19aInvocable ∧ ActionDeterminate BK19aBounds .noPriorSeizure ∧
    ActionDeterminate BK19aBounds (.heldByClaimant 2) := by
  refine ⟨fun h => ?_, ⟨_, BK19a_ordinary, fun _ h => ruling_functional h BK19a_ordinary⟩,
    ⟨_, BK19a_half_protected, fun _ h => ruling_functional h BK19a_half_protected⟩⟩
  have he : (1 : Nat) = 2 := (merits_invariant_iff BK19aBounds).mp h
  contradiction

theorem BK19a_no_half_collection : ¬ Ruling BK19aBounds .noPriorSeizure (.collect 2) := by
  intro h
  cases ruling_functional h BK19a_ordinary

end PrecedentLean.ProceduralBounds
