import Power

/-! A short-circuit decision procedure. The Boolean on the fast path and
    the finite first-witness procedure agree via literal replay. -/
set_option warningAsError true

namespace PrecedentLean.Language

variable {α ι : Type} [DecidableEq α] (G : Game α)

@[macro_inline] private def follows (a b : Bool) := !a || b

private theorem follows_iff (a b : Bool) : follows a b = true ↔ (a = true → b = true) := by
  cases a <;> simp [follows]

def subsumes (v : Bool) : Nat → Position α ι → Position α ι → Bool
  | 0, y, x => follows (done G y == v) (done G x == v)
  | m+1, y, x =>
    if v then
      done G x || (!done G y && G.P.all fun f ↦ follows (succeeds G y f m)
        (legal G x f && (obs G x f).eraseDups.all fun r ↦
          (obs G y f).contains r && subsumes v m (step G y f r) (step G x f r)))
    else
      signAt G y (m+1) || (!done G x && G.P.all fun f ↦ follows (legal G x f)
        (legal G y f && (obs G y f).eraseDups.all fun r ↦ signAt G (step G y f r) m ||
          ((obs G x f).contains r && subsumes v m (step G y f r) (step G x f r))))

variable (X Y : Position α ι)

theorem subsumes_iff (v : Bool) (n : Nat) :
    subsumes G v n X Y = true ↔ Sim G v n X Y := by
  induction n generalizing X Y with
  | zero => simp only [subsumes,Sim,follows_iff,beq_iff_eq]
  | succ n ih =>
    cases v <;> simp only [subsumes,Sim,Bool.false_eq_true,ite_false,ite_true,
      Bool.and_eq_true,follows_iff,Bool.or_eq_true,Bool.not_eq_true',List.all_eq_true,
      List.contains_iff_mem,List.mem_eraseDups,succeeds_iff,ih]

def equivalent (h : Nat) : Bool :=
  (subsumes G true h X Y && subsumes G true h Y X) &&
    (subsumes G false h X Y && subsumes G false h Y X)

theorem equivalent_iff (h : Nat) : equivalent G X Y h = true ↔ Same G X Y h := by
  simp only [equivalent,Bool.and_eq_true,subsumes_iff,exact_inclusion]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩ v t
    apply Bool.eq_iff_iff.mpr
    cases v
    · exact ⟨c t,d t⟩
    · exact ⟨a t,b t⟩
  · intro same
    unfold Same at same
    simp [same]

theorem exact (h : Nat) : separate G X Y h = none ↔ Same G X Y h := by
  rw [separate,List.find?_eq_none]
  constructor
  · intro empty v a
    have eq b (mem : b ∈ tests G v h X ++ tests G v h Y) :
        run G X v h b = run G Y v h b := by
      have both : v ∈ [true,false] := by cases v <;> simp
      have hit : (v,b) ∈ suite G X Y h :=
        List.mem_flatMap.mpr ⟨v,both,List.mem_map.mpr ⟨b,mem,rfl⟩⟩
      simpa using empty (v,b) hit
    apply Bool.eq_iff_iff.mpr
    constructor
    · apply (exact_inclusion G X Y v h).mp _ a
      apply complete
      intro b hb
      rw [eq b (List.mem_append_left _ hb)]
      exact id
    · apply (exact_inclusion G Y X v h).mp _ a
      apply complete
      intro b hb
      rw [eq b (List.mem_append_right _ hb)]
      exact id
  · intro same p _
    simp [same p.1 p.2]

theorem witness {h : Nat} {t : Probe α h} (hit : separate G X Y h = some t) :
    run G X t.1 h t.2 ≠ run G Y t.1 h t.2 := by
  simpa using List.find?_some hit

#print axioms subsumes_iff
#print axioms equivalent_iff
#print axioms exact
#print axioms witness

end PrecedentLean.Language
