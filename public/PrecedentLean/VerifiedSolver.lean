import Init.Data.List.Perm

/-! Decidable checks for lower bounds, inconsistent overlaps, and slot permutation orbits. -/
namespace PrecedentLean.VerifiedSolver

section Packing

def Hits (retained : List Nat) (obligations : List (List Nat)) : Prop :=
  ∀ row ∈ obligations, ∃ i ∈ row, i ∈ retained

def Packing (obligations cert : List (List Nat)) (k : Nat) : Prop :=
  k ≤ cert.length ∧ cert ⊆ obligations ∧
    cert.Pairwise (fun a b => ∀ i ∈ a, i ∉ b)

private def disjoint (a b : List Nat) : Bool :=
  a.all fun i => !(b.contains i)

private def disjointRows : List (List Nat) → Bool
  | [] => true
  | a :: tail => tail.all (disjoint a) && disjointRows tail

def checkPacking (obligations cert : List (List Nat)) (k : Nat) : Bool :=
  decide (k ≤ cert.length) && cert.all obligations.contains && disjointRows cert

private theorem disjointRows_sound {cert : List (List Nat)} (h : disjointRows cert = true) :
    cert.Pairwise (fun a b => ∀ i ∈ a, i ∉ b) := by
  induction cert with
  | nil => exact .nil
  | cons a tail ih =>
    have hp : tail.all (disjoint a) = true ∧ disjointRows tail = true :=
      Bool.and_eq_true_iff.mp h
    apply List.Pairwise.cons _ (ih hp.2)
    intro b hb i hi
    have hd := List.all_eq_true.mp hp.1 b hb
    simpa using List.all_eq_true.mp hd i hi

theorem checkPacking_sound {obligations cert : List (List Nat)} {k : Nat}
    (h : checkPacking obligations cert k = true) : Packing obligations cert k := by
  simp only [checkPacking, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨h.1.1, h.1.2, disjointRows_sound h.2⟩

/-- Remove one known occurrence without a classical list-search lemma. -/
private theorem remove_hit {i : Nat} {items : List Nat} (present : i ∈ items) :
    ∃ rest : List Nat, rest.length + 1 = items.length ∧
      ∀ j, j ≠ i → j ∈ items → j ∈ rest := by
  induction items with
  | nil => cases present
  | cons head tail ih =>
    by_cases same : head = i
    · subst head
      exact ⟨tail, rfl, fun j ne hj => (List.mem_cons.mp hj).resolve_left ne⟩
    · have inTail := (List.mem_cons.mp present).resolve_left (Ne.symm same)
      obtain ⟨rest, short, preserve⟩ := ih inTail
      refine ⟨head :: rest, ?_, ?_⟩
      · simp only [List.length_cons]
        omega
      · intro j ne hj
        rcases List.mem_cons.mp hj with eq | member
        · exact List.mem_cons.mpr (Or.inl eq)
        · exact List.mem_cons.mpr (Or.inr (preserve j ne member))

private theorem packed_length_le {cert : List (List Nat)}
    (disjoint : cert.Pairwise (fun a b => ∀ i ∈ a, i ∉ b))
    (retained : List Nat) (hits : Hits retained cert) :
    cert.length ≤ retained.length := by
  induction disjoint generalizing retained with
  | nil => simp
  | @cons a tail separate tailDisjoint ih =>
    obtain ⟨i, ia, ir⟩ := hits a List.mem_cons_self
    obtain ⟨rest, short, preserve⟩ := remove_hit ir
    have remaining : Hits rest tail := by
      intro row hr
      obtain ⟨j, jr, jh⟩ := hits row (List.mem_cons_of_mem _ hr)
      have ne : j ≠ i := fun eq => separate row hr i ia (eq ▸ jr)
      exact ⟨j, jr, preserve j ne jh⟩
    have h := ih rest remaining
    simp only [List.length_cons]
    omega

/-- Disjoint obligations require different retained indices, including when the input has repeats. -/
theorem packing_lower_bound {obligations cert : List (List Nat)} {k : Nat}
    (certified : checkPacking obligations cert k = true)
    {retained : List Nat} (hits : Hits retained obligations) : k ≤ retained.length := by
  obtain ⟨enough, included, disjoint⟩ := checkPacking_sound certified
  exact Nat.le_trans enough (packed_length_le disjoint retained fun row hr =>
    hits row (included hr))

theorem packing_accepts_example :
    checkPacking [[0, 2], [1, 3], [0, 1]] [[0, 2], [1, 3]] 2 = true := by decide

theorem packing_rejects_shared_hit :
    checkPacking [[0, 2], [0, 3]] [[0, 2], [0, 3]] 2 = false := by decide

end Packing

section Gluing

structure OverlapConstraint where
  src : Nat
  dst : Nat
  opposed : Bool
  deriving DecidableEq, Repr

def Satisfies (value : Nat → Bool) (edge : OverlapConstraint) : Prop :=
  value edge.dst = (value edge.src != edge.opposed)

def GloballyRealizable (edges : List OverlapConstraint) : Prop :=
  ∃ value, ∀ edge ∈ edges, Satisfies value edge

private def checkWalk (edges : List OverlapConstraint) (dst : Nat) :
    Nat → Bool → List OverlapConstraint → Bool
  | vertex, parity, [] => decide (vertex = dst) && parity
  | vertex, parity, edge :: path =>
      edges.contains edge && decide (vertex = edge.src) &&
        checkWalk edges dst edge.dst (parity != edge.opposed) path

def checkGluingObstruction (edges : List OverlapConstraint) (start : Nat)
    (cycle : List OverlapConstraint) : Bool :=
  checkWalk edges start start false cycle

private theorem walk_sound {edges : List OverlapConstraint} {value : Nat → Bool}
    (valid : ∀ edge ∈ edges, Satisfies value edge)
    {dst : Nat} {startValue : Bool} {path : List OverlapConstraint}
    {vertex : Nat} {parity : Bool}
    (atVertex : value vertex = (startValue != parity))
    (checked : checkWalk edges dst vertex parity path = true) :
    value dst = !startValue := by
  induction path generalizing vertex parity with
  | nil =>
    simp only [checkWalk, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨rfl, rfl⟩ := checked
    cases startValue <;> simpa using atVertex
  | cons edge path ih =>
    simp only [checkWalk, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at checked
    obtain ⟨⟨member, rfl⟩, next⟩ := checked
    apply ih _ next
    have h := valid edge member
    unfold Satisfies at h
    rw [atVertex] at h
    have assoc (x y z : Bool) : ((x != y) != z) = (x != (y != z)) := by
      cases x <;> cases y <;> cases z <;> rfl
    exact h.trans (assoc _ _ _)

theorem gluing_obstruction_sound {edges : List OverlapConstraint} {start : Nat}
    {cycle : List OverlapConstraint} (h : checkGluingObstruction edges start cycle = true) :
    ¬ GloballyRealizable edges := by
  rintro ⟨value, valid⟩
  have startEq : value start = (value start != false) := by cases value start <;> rfl
  have bad := walk_sound valid startEq h
  cases eq : value start <;> simp [eq] at bad

def triangle : List OverlapConstraint :=
  [⟨0, 1, false⟩, ⟨1, 2, false⟩, ⟨2, 0, true⟩]

theorem gluing_accepts_odd_cycle :
    checkGluingObstruction triangle 0 triangle = true := by decide

theorem gluing_rejects_broken_cycle :
    checkGluingObstruction triangle 0 triangle.tail = false := by decide

end Gluing

section Orbits

/-- A slot is a column of trits, one value per case. Whole-column permutation relabels slots. -/
abbrev Slots := List (List Int)

structure Comparison where
  src : Nat
  dst : Nat
  strictSomewhere : Bool
  deriving DecidableEq, Repr

def compareCases (slots : Slots) (src dst : Nat) : Bool :=
  slots.any fun column => decide (column[src]?.getD 0 < column[dst]?.getD 0)

private def slotShape (cases width : Nat) (slots : Slots) : Bool :=
  decide (slots.length = width) && slots.all
    (fun column => decide (column.length = cases) &&
      column.all fun x => decide (-1 ≤ x ∧ x ≤ 1))

def ValidAssignment (cases width : Nat) (obs : List Comparison) (slots : Slots) : Prop :=
  slotShape cases width slots = true ∧
    ∀ row ∈ obs, row.src < cases ∧ row.dst < cases ∧
      compareCases slots row.src row.dst = row.strictSomewhere

private def satisfies (cases width : Nat) (obs : List Comparison) (slots : Slots) : Bool :=
  slotShape cases width slots && obs.all fun row =>
    decide (row.src < cases ∧ row.dst < cases) &&
      decide (compareCases slots row.src row.dst = row.strictSomewhere)

def SameSlotOrbit (left right : Slots) : Prop := left.Perm right

private def sameColumn (anchor column : List Int) : Bool :=
  @BEq.beq (List Int)
    (@List.instBEq Int ⟨fun a b => decide (a = b)⟩) anchor column

private theorem count_invariant {left right : List α} (permuted : left.Perm right)
    (accepts : α → Bool) : left.countP accepts = right.countP accepts := by
  induction permuted with
  | nil => rfl
  | cons x _ ih => simp only [List.countP_cons, ih]
  | swap x y tail =>
    simp only [List.countP_cons]
    split <;> split <;> omega
  | trans _ _ ha hb => exact ha.trans hb

private def differingMultiplicity (left right : Slots) : Bool :=
  (left ++ right).any fun column =>
    left.countP (sameColumn column) != right.countP (sameColumn column)

def checkDistinctOrbits (cases width : Nat) (obs : List Comparison) (left right : Slots) : Bool :=
  decide (0 < cases ∧ 0 < width) && satisfies cases width obs left &&
    satisfies cases width obs right && differingMultiplicity left right

private theorem satisfies_sound {cases width : Nat} {obs : List Comparison} {slots : Slots}
    (h : satisfies cases width obs slots = true) : ValidAssignment cases width obs slots := by
  simpa [satisfies, ValidAssignment, List.all_eq_true, and_assoc] using h

theorem distinct_orbits_sound {cases width : Nat} {obs : List Comparison} {left right : Slots}
    (certified : checkDistinctOrbits cases width obs left right = true) :
    ValidAssignment cases width obs left ∧ ValidAssignment cases width obs right ∧
      ¬ SameSlotOrbit left right := by
  simp only [checkDistinctOrbits, Bool.and_eq_true] at certified
  refine ⟨satisfies_sound certified.1.1.2, satisfies_sound certified.1.2, ?_⟩
  intro perm
  obtain ⟨column, _, different⟩ := List.any_eq_true.mp certified.2
  rw [count_invariant perm (sameColumn column)] at different
  simp at different

theorem orbit_accepts_distinct_completions :
    checkDistinctOrbits 2 1 [⟨0, 1, true⟩, ⟨1, 0, false⟩] [[-1, 0]] [[0, 1]] = true := by
  decide

theorem orbit_rejects_slot_relabeling :
    checkDistinctOrbits 2 2 [⟨0, 1, true⟩] [[-1, 0], [1, 1]] [[1, 1], [-1, 0]] = false := by
  decide

end Orbits
end PrecedentLean.VerifiedSolver
