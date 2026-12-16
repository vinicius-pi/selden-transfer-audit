import AuditSystem

/-! A gap at a matched opening, and its extension to unequal root menus.
    Empty positive advice handles a terminal retained position separately. -/
set_option warningAsError true

namespace Gaps
open PrecedentLean Language PrecedentGames

abbrev Pos := Position Nat Nat

def rootMatch (g : Game Nat) (x y : Pos) : Bool :=
  g.P.all fun f =>
    let xs := obs g x f
    let ys := obs g y f
    legal g x f && legal g y f && (xs ++ ys).eraseDups.all fun a =>
      xs.count a * y.W.length == ys.count a * x.W.length

private theorem filterEmpty {β : Type} (xs : List β) (p : β → Bool) :
    xs.filter p = [] ↔ ∀ a ∈ xs, ¬ p a = true := by
  constructor
  · intro h a ha yes
    have mem : a ∈ xs.filter p := List.mem_filter.mpr ⟨ha,yes⟩
    rw [h] at mem
    exact List.not_mem_nil mem
  · intro no
    cases he : xs.filter p with
    | nil => rfl
    | cons a tail =>
      have mem : a ∈ xs.filter p := he.symm ▸ List.mem_cons_self
      exact (no a (List.mem_filter.mp mem).1 (List.mem_filter.mp mem).2).elim
#print axioms filterEmpty

/-- Openings that are winning on the retained position and have a
    full-position observation where a positive continuation fails to transfer.
    Use with nonterminal positions and matched legal root menus. -/
def gaps {α ι : Type} [DecidableEq α] (g : Game α) (x y : Position α ι) (m : Nat) :=
  g.P.filter fun f => succeeds g y f m && (obs g x f).eraseDups.any fun r =>
    !(subsumes g true m (step g y f r) (step g x f r))

/- Repeated rulings filter the whole panel to the same successor. -/
theorem gaps_repetition {α ι : Type} [DecidableEq α] (g : Game α) (x y : Position α ι) (m : Nat) :
    gaps g x y m = g.P.filter (fun f ↦ succeeds g y f m && (obs g x f).any fun r ↦
      !(subsumes g true m (step g y f r) (step g x f r))) := by
  apply List.filter_congr
  intro f _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.any_eq_true,List.mem_eraseDups]

#print axioms gaps_repetition

theorem gapsExact {α ι : Type} [DecidableEq α] (g : Game α) (x y : Position α ι)
    (m : Nat) (activeX : done g x = false) (activeY : done g y = false)
    (available : ∀ f ∈ g.P, legal g x f = true)
    (covered : ∀ f ∈ g.P, ∀ r ∈ obs g x f, r ∈ obs g y f) :
    gaps g x y m = [] ↔ ∀ a, run g y true (m+1) a = true → run g x true (m+1) a = true := by
  rw [← exact_inclusion, Sim]
  simp only [activeX,activeY,Bool.false_eq_true, false_or, true_and, ite_true]
  simp only [gaps, filterEmpty, Bool.and_eq_true,
    List.any_eq_true, List.mem_eraseDups, Bool.not_eq_true', succeeds_iff]
  constructor
  · intro h f hf w
    refine ⟨available f hf,fun r hr => ⟨covered f hf r hr,?_⟩⟩
    apply (subsumes_iff ..).mp
    cases e : subsumes g true m (step g y f r) (step g x f r) with
    | true => rfl
    | false => exact (h f hf ⟨w,r,hr,e⟩).elim
  · intro h f hf q
    obtain ⟨w,r,hr,v⟩ := q
    have yes := (subsumes_iff ..).mpr ((h f hf w).2 r hr).2
    rw [yes] at v
    contradiction
#print axioms gapsExact


variable {α ι : Type} [DecidableEq α] (g : Game α) (x y : Position α ι) (m : Nat)

def covers (f : Filing α) : Bool :=
  legal g x f && (obs g x f).eraseDups.all fun r ↦
    (obs g y f).contains r && subsumes g true m (step g y f r) (step g x f r)

theorem covers_iff (f : Filing α) : covers g x y m f = true ↔
    legal g x f = true ∧ ∀ r ∈ obs g x f, r ∈ obs g y f ∧
      Sim g true m (step g y f r) (step g x f r) := by
  simp only [covers,Bool.and_eq_true,List.all_eq_true,List.mem_eraseDups,
    List.contains_iff_mem,subsumes_iff]

def affected := g.P.filter fun f ↦ succeeds g y f m && !covers g x y m f

theorem affected_iff (f : Filing α) : f ∈ affected g x y m ↔
    f ∈ g.P ∧ winning g y f m ∧ covers g x y m f = false := by
  simp only [affected,List.mem_filter,Bool.and_eq_true,succeeds_iff,Bool.not_eq_true']

theorem affectedExact (activeX : done g x = false) (activeY : done g y = false) :
    affected g x y m = [] ↔
      ∀ a, run g y true (m+1) a = true → run g x true (m+1) a = true := by
  rw [← exact_inclusion,Sim]
  simp only [activeX,activeY,Bool.false_eq_true,false_or,true_and,ite_true,affected,
    filterEmpty,Bool.and_eq_true,succeeds_iff,Bool.not_eq_true']
  constructor
  · intro none f hf win
    apply (covers_iff ..).mp
    cases eq : covers g x y m f with
    | true => rfl
    | false => exact (none f hf ⟨win,eq⟩).elim
  · rintro all f hf ⟨win,bad⟩
    simp [(covers_iff ..).mpr (all f hf win)] at bad

#print axioms affectedExact

end Gaps
