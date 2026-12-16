import AuditEngine

/-! Synthesize one compact positive strategy. For every live subproblem,
    prefer a winning opening that fails to transfer, otherwise any winning
    opening. One column per distinct reachable ruling suffices. -/
set_option warningAsError true

namespace Strategy
open PrecedentLean Language CapturePolicy PrecedentGames

variable {α ι : Type} [DecidableEq α] (g : Game α) (x y : Position α ι)

def choose (m : Nat) : Option (Filing α) :=
  match Gaps.affected g x y m with
  | f :: _ => some f
  | [] => g.P.find? fun f ↦ succeeds g y f m

theorem chosen (m : Nat) (win : ∃ f ∈ g.P, winning g y f m) :
    ∃ f ∈ g.P, choose g x y m = some f ∧ winning g y f m ∧
      (Gaps.affected g x y m ≠ [] → Gaps.covers g x y m f = false) := by
  unfold choose
  cases hits : Gaps.affected g x y m with
  | cons f tail =>
    have mem : f ∈ Gaps.affected g x y m := by rw [hits]; exact List.mem_cons_self
    obtain ⟨hf,ok,no⟩ := (Gaps.affected_iff ..).mp mem
    exact ⟨f,hf,rfl,ok,fun _ ↦ no⟩
  | nil =>
    cases e : g.P.find? (fun f ↦ succeeds g y f m) with
    | some f =>
      have works := List.find?_some e
      exact ⟨f,List.mem_of_find?_eq_some e,rfl,(succeeds_iff ..).mp works,
        fun neq ↦ (neq rfl).elim⟩
    | none =>
      obtain ⟨f,mem,ok⟩ := win
      have bad := List.find?_eq_none.mp e f mem
      simp [(succeeds_iff ..).mpr ok] at bad

def row {m : Nat} (f : Filing α) (u : Case α → Advice α m) : Advice α (m+1) :=
  [(f,(obs g y f).eraseDups.map fun r ↦ (r,u r))]

theorem row_iff {m : Nat} (f k : Filing α) (u : Case α → Advice α m)
    (r : Case α) (a : Advice α m) :
    Has (row g y f u) k r a ↔ k = f ∧ r ∈ obs g y f ∧ u r = a := by
  simp [Has,row,and_assoc]
  exact fun _ ↦ ⟨fun ⟨_,h,rfl,hc⟩ ↦ ⟨h,hc⟩,fun ⟨h,hc⟩ ↦ ⟨r,h,rfl,hc⟩⟩

def strategy : (h : Nat) → Position α ι → Position α ι → Advice α h
  | 0, _, _ => ()
  | m+1, full, slim =>
    if done g slim then [] else
    match choose g full slim m with
    | none => []
    | some f => row g slim f fun r ↦ strategy m (step g full f r) (step g slim f r)

/-- If the source has a strategy, this particular one wins there.
    It wins at the recipient exactly when *all* source approvals transfer. -/
theorem correct (h : Nat) (win : signAt g y h = true) :
    run g y true h (strategy g h x y) = true ∧
    (run g x true h (strategy g h x y) = true ↔ Sim g true h y x) := by
  induction h generalizing x y with
  | zero =>
    have here : done g y = true := win
    simp [run_iff,Sim,here]
  | succ m ih =>
    have finish (a : Advice α (m+1)) (pass : run g y true (m+1) a = true)
        (back : run g x true (m+1) a = true → Sim g true (m+1) y x) :
        run g y true (m+1) a = true ∧ (run g x true (m+1) a = true ↔ Sim g true (m+1) y x) :=
      ⟨pass,back,fun sim ↦ transfer g y x true _ sim a pass⟩
    rw [strategy]
    cases live : done g y with
    | true =>
      rw [ite_eq_left rfl]
      apply finish _ ((pos ..).mpr (.inl live))
      intro pass
      rcases (pos ..).mp pass with stop | ⟨f,_,ok,each⟩
      · rw [Sim,ite_eq_left rfl]
        exact .inl stop
      cases hx : done g x with
      | true =>
        rw [Sim,ite_eq_left rfl]
        exact .inl hx
      | false =>
        obtain ⟨r,hr⟩ := someReply g x f hx ok
        obtain ⟨_,⟨_,bad,_⟩,_⟩ := each r hr
        exact (List.not_mem_nil bad).elim
    | false =>
      have existsWin := (next_sign ..).mp win
      simp only [live,Bool.false_eq_true,false_or] at existsWin
      obtain ⟨f,hf,pick,⟨ok,good⟩,priority⟩ := chosen g x y m existsWin
      rw [ite_eq_right (by simp),pick]
      apply finish
      · apply (pos ..).mpr
        refine .inr ⟨f,hf,ok,?_⟩
        intro r hr
        exact ⟨_,(row_iff ..).mpr ⟨rfl,hr,rfl⟩,(ih _ _ (good r hr)).1⟩
      intro pass
      cases hx : done g x with
      | true =>
        rw [Sim,ite_eq_left rfl]
        exact .inl hx
      | false =>
        apply (exact_inclusion ..).mpr
        apply (Gaps.affectedExact g x y m hx live).mp
        by_cases empty : Gaps.affected g x y m = []
        · exact empty
        have covered : Gaps.covers g x y m f = true := by
          rcases (pos ..).mp pass with stop | ⟨k,_,okX,each⟩
          · simp [hx] at stop
          obtain ⟨s,hs⟩ := someReply g x k hx okX
          obtain ⟨_,entry,_⟩ := each s hs
          obtain ⟨rfl,_⟩ := (row_iff ..).mp entry
          apply (Gaps.covers_iff ..).mpr
          refine ⟨okX,?_⟩
          intro r hr
          obtain ⟨a,listed,yes⟩ := each r hr
          obtain ⟨_,hy,rfl⟩ := (row_iff ..).mp listed
          exact ⟨hy,(ih _ _ (good r hy)).2.mp yes⟩
        simp [priority empty] at covered

theorem leak_certificate (h : Nat) :
    ReadOnly.leak g h x y ≠ none ↔
      run g y true h (strategy g h x y) = true ∧ run g x true h (strategy g h x y) = false := by
  rw [ne_eq,ReadOnly.safe_iff,subsumes_iff]
  constructor
  · intro breach
    have win : signAt g y h = true := by
      cases e : signAt g y h with
      | true => rfl
      | false =>
        apply False.elim
        apply breach
        apply (exact_inclusion ..).mpr
        intro a pass
        simp [valid g y true h a pass] at e
    obtain ⟨pass,iff⟩ := correct g x y h win
    exact ⟨pass,Bool.eq_false_iff.mpr (fun ok ↦ breach (iff.mp ok))⟩
  · rintro ⟨pass,fail⟩ sim
    simp [transfer g y x true h sim _ pass] at fail

#print axioms correct
#print axioms leak_certificate

end Strategy
