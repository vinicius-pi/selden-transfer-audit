import Language

/-! Aggregate a row function on the two parity classes. Missing even one
    coordinate forces equality of its totals. The particular selector with
    no vetoes sees the difference. This applies at arbitrary arity. -/
set_option warningAsError true

namespace VetoMoments
abbrev Row := List Bool

def cube : Nat → Bool → List Row
  | 0, b => if b then [] else [[]]
  | n+1, b => (cube n b).map (false :: ·) ++ (cube n (!b)).map (true :: ·)

def total (f : Row → Int) (n : Nat) (b : Bool) := ((cube n b).map f).sum

def Ignores (f : Row → Int) (i : Nat) : Prop :=
  ∀ x y : Row, (∀ j : Nat, j ≠ i → x[j]? = y[j]?) → f x = f y

theorem expand (f : Row → Int) (n : Nat) (b : Bool) :
    total f (n+1) b =
      total (fun t ↦ f (false :: t)) n b + total (fun t ↦ f (true :: t)) n (!b) := by
  simp only [total,cube,List.map_append,List.map_map,List.sum_append,Function.comp_def]

theorem cancellation (n i : Nat) (inside : i < n) (f : Row → Int) (unused : Ignores f i) :
    total f n false = total f n true := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    rw [expand,expand]
    cases i with
    | zero =>
      have eq : (fun t ↦ f (false :: t)) = (fun t ↦ f (true :: t)) := by
        funext t
        apply unused
        intro j ne
        cases j with
        | zero => contradiction
        | succ j => rfl
      rw [eq]
      exact Int.add_comm _ _
    | succ i =>
      have rest (b : Bool) : Ignores (fun t ↦ f (b::t)) i := by
        intro x y agree
        apply unused
        intro j ne
        cases j with
        | zero => rfl
        | succ j => exact agree j (fun e ↦ ne (congrArg Nat.succ e))
      have lt : i < n := by omega
      simp only [Bool.not_false,Bool.not_true,ih i lt _ (rest false),ih i lt _ (rest true)]

def Uses (f : Row → Int) (coords : List Nat) : Prop :=
  ∀ x y : Row, (∀ j ∈ coords, x[j]? = y[j]?) → f x = f y

private theorem missing (n : Nat) (coords : List Nat) (short : coords.length < n) :
    ∃ i < n, i ∉ coords := by
  induction n generalizing coords with
  | zero => omega
  | succ n ih =>
    by_cases h : 0 ∈ coords
    · obtain ⟨xs,ys,rfl⟩ := List.append_of_mem h
      have len : ((xs ++ ys).map Nat.pred).length < n := by
        simp only [List.length_append,List.length_cons,List.length_map] at short ⊢
        omega
      obtain ⟨i,hi,notIn⟩ := ih _ len
      refine ⟨i+1,by omega,?_⟩
      intro mem
      apply notIn
      apply List.mem_map.mpr
      refine ⟨i+1,?_,rfl⟩
      simpa using mem
    · exact ⟨0,by omega,h⟩

theorem low_order (n : Nat) {f : Row → Int} {coords : List Nat} (uses : Uses f coords)
    (short : coords.length < n) : total f n false = total f n true := by
  obtain ⟨i,lt,absent⟩ := missing n coords short
  apply cancellation n i lt
  intro x y agree
  apply uses
  intro j mem
  exact agree j (fun e ↦ absent (e ▸ mem))

/-- A raw pin in a fixed cohort is constant, a selector literal, or
    a test of one veto coordinate. Coordinates may repeat. -/
structure Channel where
  axis : Nat
  read : Option Bool → Int

def moment (channels : List Channel) (r : Row) : Int :=
  (channels.map fun c ↦ c.read r[c.axis]?).prod

theorem invisible (n : Nat) (channels : List Channel) (low : channels.length < n) :
    total (moment channels) n false = total (moment channels) n true := by
  apply low_order n (coords := channels.map Channel.axis) _ (by simpa using low)
  intro x y agree
  unfold moment
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [agree _ (List.mem_map.mpr ⟨c,hc,rfl⟩)]

def noVeto : Row → Int
  | [] => 1
  | false::tail => noVeto tail
  | true::_ => 0

private theorem zero_total (n : Nat) (b : Bool) : total (fun _ ↦ 0) n b = 0 := by
  unfold total
  generalize cube n b = rows
  induction rows with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem no_veto_total (n : Nat) (b : Bool) :
    total noVeto n b = if b then 0 else 1 := by
  induction n with
  | zero => cases b <;> rfl
  | succ n ih =>
    rw [expand]
    simp only [noVeto,zero_total,Int.add_zero]
    exact ih

def event : Row → Int
  | true :: vetoes => noVeto vetoes
  | _ => 0

theorem visible (m : Nat) :
    total event (m+1) false = 0 ∧ total event (m+1) true = 1 := by
  simp [expand,event,zero_total,no_veto_total]

#print axioms cancellation
#print axioms low_order
#print axioms invisible
#print axioms visible

end VetoMoments
