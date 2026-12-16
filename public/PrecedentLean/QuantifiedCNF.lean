import PrecedentLean.WidthOneRealization

namespace PrecedentLean.QuantifiedCNF

inductive Quant where | someValue | everyValue
  deriving DecidableEq, Repr
structure Lit where
  var : Nat
  sign : Bool
  deriving DecidableEq, Repr
abbrev Clause := List Lit
abbrev Matrix := List Clause

structure Formula where
  quantifiers : List Quant
  matrix : Matrix
  wellScoped : ∀ c ∈ matrix, ∀ l ∈ c, l.var < quantifiers.length

def Lit.flip (l : Lit) : Lit := ⟨l.var,!l.sign⟩
def Lit.holds (l : Lit) (v : Nat → Bool) := v l.var == l.sign
def satisfies (m : Matrix) (v : Nat → Bool) := m.all fun c => c.any fun l => l.holds v
def taut (c : Clause) := c.any fun l => c.contains l.flip
def normalize (m : Matrix) := (m.filter fun c => !taut c).map List.eraseDups

private theorem taut_valid {c : Clause} (h : taut c = true) (v : Nat → Bool) :
    c.any (fun l => l.holds v) = true := by
  obtain ⟨l,hl,hf⟩ := List.any_eq_true.mp h
  have other := List.contains_iff_mem.mp hf
  by_cases eq : v l.var = l.sign
  · exact List.any_eq_true.mpr ⟨l,hl,by simpa [Lit.holds] using eq⟩
  · refine List.any_eq_true.mpr ⟨l.flip,other,?_⟩
    cases e : v l.var <;> cases s : l.sign <;> simp_all [Lit.flip,Lit.holds]

theorem normalize_correct (m : Matrix) (v : Nat → Bool) :
    satisfies (normalize m) v = satisfies m v := by
  apply Bool.eq_iff_iff.mpr
  simp only [satisfies,List.all_eq_true,normalize,List.forall_mem_map,List.mem_filter,
    Bool.not_eq_true',List.any_eq_true,List.mem_eraseDups]
  constructor
  · intro h c hc
    by_cases e : taut c = true
    · exact List.any_eq_true.mp (taut_valid e v)
    · exact h c ⟨hc,by simpa using e⟩
  · intro h c hc; exact h c hc.1

theorem no_complements {m : Matrix} {c : Clause} (hc : c ∈ normalize m)
    {l : Lit} (hl : l ∈ c) : l.flip ∉ c := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  have no := (List.mem_filter.mp ha).2
  intro other
  have yes : taut a = true := List.any_eq_true.mpr
    ⟨l,List.mem_eraseDups.mp hl,List.contains_iff_mem.mpr (List.mem_eraseDups.mp other)⟩
  simp [yes] at no

def setValue (v : Nat → Bool) (i : Nat) (b : Bool) (j : Nat) := if j = i then b else v j
def eval (m : Matrix) : List Quant → Nat → (Nat → Bool) → Bool
  | [], _, v => satisfies m v
  | q :: tail, i, v =>
    let child := fun b => eval m tail (i+1) (setValue v i b)
    match q with
    | .someValue => child false || child true
    | .everyValue => child false && child true

def truth (Q : Formula) := eval Q.matrix Q.quantifiers 0 (fun _ => false)

theorem eval_normalize (m : Matrix) (qs : List Quant) (i : Nat) (v : Nat → Bool) :
    eval (normalize m) qs i v = eval m qs i v := by
  induction qs generalizing i v with
  | nil => exact normalize_correct m v
  | cons q qs ih => cases q <;> simp only [eval,ih]

end PrecedentLean.QuantifiedCNF
