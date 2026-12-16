import Decide

/-! Decoder criterion and directional read-only transfer over the
    public game interface. -/
set_option warningAsError true
open PrecedentLean PrecedentLean.Language

namespace Audit

structure AuditSystem where
  Concept : Type
  Probe : Type
  ans : Concept → Probe → Prop

def Equiv (M : AuditSystem) (x y : M.Concept) := ∀ q, M.ans x q ↔ M.ans y q

end Audit

namespace Common
variable {R : Type} (M : Audit.AuditSystem) (seen : M.Concept → R → Prop)
def compatible : Prop :=
  ∃ (Z : Type) (F : M.Concept → Z) (T : R → Z) (D : Z → M.Probe → Prop),
    (∀ x r, seen x r → F x = T r) ∧
    (∀ x q, D (F x) q ↔ M.ans x q)

theorem criterion : compatible M seen ↔
    ∀ x y r, seen x r → seen y r → Audit.Equiv M x y := by
  constructor
  · rintro ⟨Z,F,T,D,fit,decode⟩ x y r hx hy q
    rw [← decode x q, ← decode y q, fit x r hx, fit y r hy]
  · intro agrees
    refine ⟨M.Probe → Prop, M.ans, fun r q => ∃ x, seen x r ∧ M.ans x q,
      fun z q => z q, ?_, fun _ _ => Iff.rfl⟩
    intro x r hx
    funext q
    apply propext
    exact ⟨fun proof => ⟨x,hx,proof⟩,fun ⟨y,hy,proof⟩ =>
      (agrees y x r hy hx q).mp proof⟩
#print axioms criterion
theorem color {L : Type} (label : M.Concept → L)
    (dec : ∀ x q, Decidable (M.ans x q)) :
    compatible M (fun x (p : R × L) => seen x p.1 ∧ label x = p.2) ↔
    ∀ x y r, seen x r → seen y r → ¬ Audit.Equiv M x y → label x ≠ label y := by
  rw [criterion]
  constructor
  · exact fun h x y r hx hy ne eq =>
      ne (h x y (r,label y) ⟨hx,eq⟩ ⟨hy,rfl⟩)
  · intro h x y p hx hy q
    letI := dec x q
    letI := dec y q
    by_cases e : M.ans x q ↔ M.ans y q
    · exact e
    · exact (h x y p.1 hx.1 hy.1 (fun t => e (t q)) (hx.2.trans hy.2.symm)).elim
#print axioms color
end Common

namespace ReadOnly
variable {α ι Z : Type} [DecidableEq α]
def system (G : Game α) (ι : Type) (h : Nat) : Audit.AuditSystem where
  Concept := Position α ι
  Probe := Probe α h
  ans X p := run G X p.1 h p.2 = true

variable (G : Game α) (h : Nat) (X Y : Position α ι)
theorem eqv : Audit.Equiv (system G ι h) X Y ↔ Same G X Y h := by
  constructor
  · intro e v a
    exact Bool.eq_iff_iff.mpr (e (v, a))
  · intro e t
    change (run G X t.1 h t.2 = true ↔ run G Y t.1 h t.2 = true)
    rw [e t.1 t.2]


#print axioms eqv

theorem directional : subsumes G true h Y X = true ↔
    ∀ a, run G Y true h a = true → run G X true h a = true := by
  rw [subsumes_iff, exact_inclusion]
def leak (G : Game α) (h : Nat) (X Y : Position α ι) : Option (PrecedentLean.CapturePolicy.Advice α h) :=
  (tests G true h Y).find? fun a => run G Y true h a && !run G X true h a
theorem safe_iff : leak G h X Y = none ↔ subsumes G true h Y X = true := by
  rw [leak, List.find?_eq_none, subsumes_iff]
  constructor
  · intro q
    apply complete
    intro a ha ok
    have r := q a ha
    simpa [ok] using r
  · intro q a _
    have r := transfer G Y X true h q a
    cases e : run G Y true h a with
    | false => simp
    | true => simp [r e]
#print axioms directional
#print axioms safe_iff
open PrecedentLean.CapturePolicy PrecedentLean.PrecedentGames
theorem exposes {a : Advice α h} (hit : leak G h X Y = some a) :
    run G Y true h a = true ∧ run G X true h a = false := by
  simpa using List.find?_some hit

#print axioms exposes
end ReadOnly
