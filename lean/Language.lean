import PrecedentLean.CapturePolicy

/-! A position keeps a list of still possible histories. The only game
    dynamics and literal advice checker here are the public operations. -/
set_option warningAsError true

namespace PrecedentLean.Language
open CapturePolicy PrecedentGames

structure Game (α : Type) where
  k : Nat
  P : List (Filing α)
  q : Scenario α
  s : Side

structure Position (α ι : Type) where
  W : List ι
  D : ι → CaseBase α

variable {α ι : Type} [DecidableEq α]
variable (G : Game α) (X : Position α ι)

def done := terminal X.W X.D G.q G.s
def legal (f : Filing α) := admissible f && playable G.k X.W X.D f
def obs (f : Filing α) := reachable G.k X.W X.D f

def step (f : Filing α) (r : Case α) : Position α ι :=
  ⟨survivors G.k X.W X.D f r, fun i ↦ r :: X.D i⟩

def run (v : Bool) (n : Nat) (a : Advice α n) :=
  check G.k G.P G.q G.s v n X.W X.D a

def signAt (n : Nat) := search G.k G.P G.q G.s n X.W X.D
def allTree (n : Nat) := tree G.k G.P n X.W X.D

def succeeds (f : Filing α) (n : Nat) :=
  legal G X f && (obs G X f).eraseDups.all (fun r ↦ signAt G (step G X f r) n)

def winning (f : Filing α) (n : Nat) : Prop :=
  legal G X f = true ∧ ∀ r ∈ obs G X f, signAt G (step G X f r) n = true

abbrev Probe (α : Type) (n : Nat) := Bool × Advice α n

def Same (Y : Position α ι) (n : Nat) : Prop :=
  ∀ v a, run G X v n a = run G Y v n a

theorem done_iff : done G X = true ↔ ∀ i ∈ X.W, ParaForced (X.D i) G.q G.s := by
  simp only [done,terminal,List.all_eq_true,decide_eq_true_eq]

theorem legal_iff (f : Filing α) : legal G X f = true ↔
    AdmissibleFiling f ∧ ∀ i ∈ X.W, ∃ r, BoundedWidthGames.LegalReplyBounded G.k (X.D i) f r := by
  simp only [legal,Bool.and_eq_true,admissible_exact,playable_exact]

theorem signAt_iff (n : Nat) : signAt G X n = true ↔
    EpistemicGames.UniformWinsWithin G.k n (· ∈ X.W) X.D G.P G.q G.s :=
  search_exact ..

theorem succeeds_iff (f : Filing α) (n : Nat) :
    succeeds G X f n = true ↔ winning G X f n := by
  simp only [succeeds,Bool.and_eq_true,List.all_eq_true,List.mem_eraseDups,winning]

variable {m : Nat}

def Has (a : Advice α (m+1)) (f : Filing α) (r : Case α) (c : Advice α m) : Prop :=
  ∃ cols, (f,cols) ∈ a ∧ (r,c) ∈ cols

theorem listed_iff (a : Advice α (m+1)) (f : Filing α) (r : Case α)
    (child : Advice α m → Bool) :
    listed a f r child = true ↔ ∃ c, Has a f r c ∧ child c = true := by
  rw [listed_exact]
  constructor
  · rintro ⟨⟨g,cols⟩,mem,rfl,⟨s,c⟩,hit,rfl,ok⟩
    exact ⟨c,⟨cols,mem,hit⟩,ok⟩
  · rintro ⟨c,⟨cols,mem,hit⟩,ok⟩
    exact ⟨(f,cols),mem,rfl,(r,c),hit,rfl,ok⟩

def Positive (a : Advice α (m+1)) : Prop :=
  done G X = true ∨ ∃ f ∈ G.P, legal G X f = true ∧
    ∀ r ∈ obs G X f, ∃ c, Has a f r c ∧ run G (step G X f r) true m c = true

def Negative (a : Advice α (m+1)) : Prop :=
  done G X = false ∧ ∀ f ∈ G.P, legal G X f = true →
    ∃ r ∈ obs G X f, ∃ c, Has a f r c ∧ run G (step G X f r) false m c = true

theorem pos (a : Advice α (m+1)) : run G X true (m+1) a = true ↔ Positive G X a := by
  simp only [run,check,↓reduceIte,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    List.all_eq_true,listed_iff,Positive,done,legal,obs,step]

private theorem implies (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

theorem neg (a : Advice α (m+1)) : run G X false (m+1) a = true ↔ Negative G X a := by
  simp only [run,check,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
    implies,List.any_eq_true,listed_iff,Negative,done,legal,obs,step]

theorem run_iff (v : Bool) (n : Nat) (a : Advice α n) :
    run G X v n a = true ↔ (match n, a with
      | 0, _ => done G X = v
      | _+1, b => if v then Positive G X b else Negative G X b) := by
  cases n with
  | zero => simp [run,check,done]
  | succ m => cases v
              · exact neg G X a
              · exact pos G X a

theorem valid (v : Bool) (n : Nat) (a : Advice α n) (pass : run G X v n a = true) :
    signAt G X n = v := check_sound G.k G.P G.q G.s v n X.W X.D a pass

theorem completeTree (v : Bool) (n : Nat) (value : signAt G X n = v) :
    run G X v n (allTree G X n) = true :=
  tree_complete G.k G.P G.q G.s n X.W X.D v value

theorem next_sign (m : Nat) :
    signAt G X (m+1) = true ↔ done G X = true ∨ ∃ f ∈ G.P, winning G X f m := by
  simp only [signAt,search.eq_2,done,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,
    List.all_eq_true,winning,legal,obs,step]

#print axioms signAt_iff
#print axioms run_iff
#print axioms valid
#print axioms completeTree

end PrecedentLean.Language
