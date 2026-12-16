import Language

/-! Separating tests. A positive row offers every reply in the source.
    A negative row can force a specific refutation while leaving every
    other filing available. -/
set_option warningAsError true

namespace PrecedentLean.Language
open CapturePolicy PrecedentGames

variable {α ι : Type} [DecidableEq α] (G : Game α) (X : Position α ι)
variable {n : Nat}

def fill (f : Filing α) (m : Nat) (r : Case α) := allTree G (step G X f r) m

def onlyRow (f : Filing α) (u : Case α → Advice α n) : Advice α (n+1) :=
  [(f,(obs G X f).map (fun r ↦ (r,u r)))]

def without (f : Filing α) (m : Nat) : Advice α (m+1) :=
  (G.P.filter (· != f)).flatMap (fun k ↦ onlyRow G X k (fill G X k m))

def single (f : Filing α) (r : Case α) (b : Advice α n) : Advice α (n+1) :=
  (f,[(r,b)]) :: without G X f n

theorem someReply (f : Filing α) (live : done G X = false) (ok : legal G X f = true) :
    ∃ r, r ∈ obs G X f := by
  have ne : X.W ≠ [] := by
    intro nil
    have terminalHere : done G X = true := (done_iff ..).mpr (by simp [nil])
    simp [terminalHere] at live
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨_,each⟩ := (legal_iff ..).mp ok
  obtain ⟨r,hr⟩ := each i hi
  exact ⟨r,reachable_exact.mpr ⟨i,hi,hr⟩⟩

theorem onlyRow_iff (f g : Filing α) (u : Case α → Advice α n)
    (r : Case α) (c : Advice α n) :
    Has (onlyRow G X f u) g r c ↔ g = f ∧ r ∈ obs G X f ∧ u r = c := by
  simp [Has,onlyRow,and_assoc]
  exact fun _ ↦ ⟨fun ⟨_,h,rfl,hc⟩ ↦ ⟨h,hc⟩,fun ⟨h,hc⟩ ↦ ⟨r,h,rfl,hc⟩⟩

theorem without_iff (f g : Filing α) (r : Case α) (c : Advice α n) :
    Has (without G X f n) g r c ↔
      g ∈ G.P ∧ g ≠ f ∧ r ∈ obs G X g ∧ fill G X g n r = c := by
  simp only [Has,without,List.mem_flatMap,List.mem_filter,bne_iff_ne]
  constructor
  · rintro ⟨cols,⟨k,⟨mem,ne⟩,hk⟩,hr⟩
    obtain ⟨rfl,ht⟩ := (onlyRow_iff G X k g (fill G X k n) r c).mp ⟨cols,hk,hr⟩
    exact ⟨mem,ne,ht⟩
  · rintro ⟨mem,ne,ht⟩
    obtain ⟨cols,hk,hr⟩ := (onlyRow_iff G X g g (fill G X g n) r c).mpr ⟨rfl,ht⟩
    exact ⟨cols,⟨g,⟨mem,ne⟩,hk⟩,hr⟩

theorem single_iff (f g : Filing α) (s r : Case α) (b c : Advice α n) :
    Has (single G X f s b) g r c ↔
      (g = f ∧ r = s ∧ c = b) ∨ Has (without G X f n) g r c := by
  simp [Has,single,or_and_right,exists_or,and_assoc]

def tests (v : Bool) : (m : Nat) → Position α ι → List (Advice α m)
  | 0, _ => [()]
  | m+1, z =>
    allTree G z (m+1) :: [] :: G.P.flatMap fun f ↦
      let row := if v then onlyRow G z f (fill G z f m) else without G z f m
      row :: (obs G z f).flatMap fun r ↦
        (tests v m (step G z f r)).map fun b ↦ if v then
          onlyRow G z f (fun t ↦ if t = r then b else fill G z f m t)
        else single G z f r b

def suite (Y : Position α ι) (m : Nat) : List (Probe α m) :=
  [true,false].flatMap fun v ↦ (tests G v m X ++ tests G v m Y).map (v, ·)

def separate (Y : Position α ι) (m : Nat) : Option (Probe α m) :=
  (suite G X Y m).find? fun p ↦ run G X p.1 m p.2 != run G Y p.1 m p.2

end PrecedentLean.Language
