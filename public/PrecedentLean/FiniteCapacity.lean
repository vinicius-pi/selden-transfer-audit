import PrecedentLean.Core

namespace PrecedentLean.FiniteCapacity

theorem distinct_range (n : Nat) : (List.range n).Nodup := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [List.range_succ]
    apply List.pairwise_append.mpr
    refine ⟨ih,by simp,?_⟩
    intro a ha b hb eq
    obtain rfl : b = n := List.mem_singleton.mp hb
    have := List.mem_range.mp ha
    omega

theorem length_bound {α : Type} [DecidableEq α] {a b : List α} (nd : a.Nodup) (sub : a ⊆ b) :
    a.length ≤ b.length := by
  induction a generalizing b with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    let smaller := b.filter (fun j => j != x)
    have short : smaller.length < b.length := List.length_filter_lt_length_iff_exists.mpr
      ⟨x,sub List.mem_cons_self,by simp⟩
    have bound := ih (b := smaller) tail (by
      intro j hj
      refine List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ hj),?_⟩
      have diff : j ≠ x := fun eq => ne (eq ▸ hj)
      simpa using diff)
    simp only [List.length_cons]; omega

/-- All words up to the cap. Repetitions and alternative orders are retained. -/
def words (U : List α) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => [] :: U.flatMap (fun i => (words U k).map (i :: ·))

theorem word_mem {U : List α} {n T} :
    T ∈ words U n ↔ T.length ≤ n ∧ T ⊆ U := by
  induction n generalizing T with
  | zero => cases T <;> simp [words]
  | succ n ih =>
    cases T with
    | nil => simp [words]
    | cons x xs =>
      simp [words,List.mem_flatMap,List.mem_map,ih,List.cons_subset]
      constructor
      · rintro ⟨h,le,sub⟩; exact ⟨le,h,sub⟩
      · rintro ⟨le,h,sub⟩; exact ⟨h,le,sub⟩

private theorem pull {x : α} {l : List α} (hx : x ∈ l) : ∃ t, l.Perm (x :: t) := by
  induction l with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · exact ⟨ys,List.Perm.refl _⟩
    · obtain ⟨t,perm⟩ := ih h
      exact ⟨y :: t,(perm.cons y).trans (.swap ..)⟩

theorem saturated {l r : List α} (unique : l.Nodup) (sub : l ⊆ r)
    (cap : r.length ≤ l.length) : r.Perm l := by
  induction l generalizing r with
  | nil => have e : r = [] := List.length_eq_zero_iff.mp (by simpa using cap)
           subst r; exact .nil
  | cons x xs ih =>
    obtain ⟨t,perm⟩ := pull (sub List.mem_cons_self)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have ht : xs ⊆ t := by
      intro y hy
      rcases List.mem_cons.mp (perm.mem_iff.mp (sub (List.mem_cons_of_mem _ hy))) with eq|hit
      · exact False.elim (fresh (eq ▸ hy))
      · exact hit
    have size := perm.length_eq
    have small : t.length ≤ xs.length := by simp only [List.length_cons] at size cap; omega
    exact perm.trans ((ih tail ht small).cons x)

end PrecedentLean.FiniteCapacity
