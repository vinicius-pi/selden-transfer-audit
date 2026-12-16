import Strategy

/-! The trusted interface consumes a canonical JSON array of unsigned
    integers. The presentation layer supplies a bijective name table.
    Cases, consistency, reachable rulings, plans and verdicts are Lean data.
    No input is evaluated as Lean source. -/
set_option warningAsError true

namespace JsonAudit
open PrecedentLean Language CapturePolicy PrecedentGames

abbrev Pos := Position Nat Nat
abbrev File := Filing Nat
abbrev Fact := Factor Nat
abbrev Parser := StateT (List Nat) Option

def array (xs : List String) := "[" ++ String.intercalate "," xs ++ "]"
def numbers (xs : List Nat) := array (xs.map Nat.repr)
def bit (b : Bool) : Nat := if b then 1 else 0

private def decimal (xs : List Nat) : Option Nat := do
  guard (xs.length ≤ 7)
  guard (xs ≠ [])
  xs.foldlM (fun v b ↦ do
    let d := b
    guard (48 ≤ d ∧ d ≤ 57)
    return v * 10 + (d - 48)) 0

/-- Only the canonical one-line spelling emitted by the bridge is accepted. -/
def parse (s : String) : Option (List Nat) := do
  let raw := s.toUTF8.toList.map UInt8.toNat
  let parts := ((raw.drop 1).takeWhile (· != 93)).splitOn 44
  let ns ← parts.mapM decimal
  let token := numbers ns
  guard (s = token ∨ s = token ++ "\n" ∨ s = token ++ "\r\n")
  return ns

def word : Parser Nat := fun
  | [] => none
  | x::xs => some (x,xs)

def limited (lo hi : Nat) : Parser Nat := do
  let x ← word
  guard (lo ≤ x ∧ x ≤ hi)
  return x

def many {α : Type} (lo hi : Nat) (p : Parser α) : Parser (List α) := do
  let n ← limited lo hi
  (List.range n).mapM fun _ ↦ p

def item {α : Type} (xs : List α) : Parser α := do
  let i ← word
  match xs[i]? with
  | some a => return a
  | none => failure

def side : Parser Side := do
  return if (← limited 0 1) = 0 then .plaintiff else .defendant

def pin (w l : Fact) : Case Nat :=
  ⟨"history",[w,l],[w],w.side,by simp,by simp [SubFactors],by simp⟩

def history (fs : List Fact) : Parser (CaseBase Nat) := do
  let book ← many 0 128 (do
    let w ← item fs
    let l ← item fs
    guard (w.side ≠ l.side)
    return pin w l)
  guard (book.Nodup ∧ isConsistent book = true)
  return book

def scenario (fs : List Fact) : Parser (Scenario Nat) := do
  let xs ← many 2 24 (item fs)
  guard (xs.Nodup ∧ admissible (α := Nat) ⟨"scenario",xs⟩ = true)
  return xs

structure Request where
  g : Game Nat
  x : Pos
  y : Pos
  h : Nat

def request : Parser Request := do
  let h ← limited 1 2
  let sides ← many 2 128 side
  let fs : List Fact := sides.mapIdx fun i s ↦ ⟨i,s⟩
  let targetSide ← side
  let q ← scenario fs
  let actions ← many 1 16 (scenario fs)
  let books ← many 2 64 (history fs)
  let kept ← many 1 books.length (limited 0 (books.length-1))
  guard kept.Nodup
  let pool : List File := actions.mapIdx fun i a ↦ ⟨i.repr,a⟩
  let g : Game Nat := ⟨1,pool,q,targetSide⟩
  let x : Pos := ⟨List.range books.length,fun i ↦ books.getD i []⟩
  return ⟨g,x,{x with W := kept},h⟩

def resultId (r : Case Nat) : Nat := (r.ratio.map Factor.id).getD 0 0

/-- Preorder serialization. At remaining depth zero the only tree is unit.
    Above it each node has zero or one action and a counted list of branches. -/
def encode (g : Game Nat) : (n : Nat) → Advice Nat n → List Nat
  | 0, _ => []
  | n+1, a => a.length :: a.flatMap fun (f,cols) ↦
    g.P.idxOf f :: cols.length :: cols.flatMap fun (r,c) ↦ resultId r :: encode g n c

def readPlan (g : Game Nat) : (n : Nat) → Pos → Parser (Advice Nat n)
  | 0, _ => pure ()
  | n+1, y => many 0 1 do
    let f ← item g.P
    let rs := (obs g y f).eraseDups
    let cols ← many 1 rs.length do
      let k ← word
      let some r := rs.find? (fun r ↦ resultId r == k) | failure
      let child ← readPlan g n (step g y f r)
      return (r,child)
    guard (cols.map Prod.fst).Nodup
    return (f,cols)

def finish {α : Type} (p : Parser α) (xs : List Nat) : Option α := do
  let (a,rest) ← p.run xs
  guard (rest = [])
  return a

def replay (req : Request) (wire : List Nat) : Option String := do
  let a ← finish (readPlan req.g req.h req.y) wire
  let yes := run req.g req.y true req.h a
  let no := run req.g req.x true req.h a
  guard (yes = true ∧ no = false)
  guard (wire = encode req.g req.h (Strategy.strategy req.g req.h req.x req.y))
  return numbers [bit yes,bit no]

#print axioms parse
#print axioms request
#print axioms readPlan
#print axioms replay

structure Fault where
  code : Nat
  path : List Nat
  worlds : List Nat

/-- A path diagnostic for a deterministic row. The authoritative verdict
    remains the independent replay on both positions. -/
def fault (g : Game Nat) : (n : Nat) → Pos → Advice Nat n → Option Fault
  | 0, x, _ => if done g x then none else some ⟨0,[],x.W⟩
  | n+1, x, a =>
    if done g x then none else
    match a with
    | [] => some ⟨1,[],x.W⟩
    | (f,cols)::_ =>
      let i := g.P.idxOf f
      if !legal g x f then some ⟨2,[i],x.W⟩ else
        (obs g x f).eraseDups.findSome? fun r ↦
          let z := step g x f r
          let j := resultId r
          match cols.find? (fun entry ↦ entry.1 == r) with
          | none => some ⟨3,[i,j],z.W⟩
          | some (_,b) => (fault g n z b).map fun d ↦ {d with path := i :: j :: d.path}

def showFault (d : Fault) := array [d.code.repr,numbers d.path,numbers d.worlds]

def openings (g : Game Nat) (x y : Pos) (m : Nat) : Option (List Nat) := do
  let hit := Gaps.affected g x y m
  if g.P.all (fun f ↦ legal g x f && (obs g x f).all fun r ↦ (obs g y f).contains r) then
    guard (Gaps.gaps g x y m = hit)
  return hit.map g.P.idxOf

def sameMenu (g : Game Nat) (x y : Pos) : Bool :=
  g.P.all fun f ↦ legal g x f && legal g y f &&
    (obs g x f).all (obs g y f).contains && (obs g y f).all (obs g x f).contains

theorem sameMenu_iff (g : Game Nat) (x y : Pos) : sameMenu g x y = true ↔
    ∀ f ∈ g.P, legal g x f = true ∧ legal g y f = true ∧
      ∀ r, r ∈ obs g x f ↔ r ∈ obs g y f := by
  simp only [sameMenu,List.all_eq_true,Bool.and_eq_true,List.contains_iff_mem]
  constructor
  · intro ok f mem
    obtain ⟨⟨⟨hx,hy⟩,toY⟩,toX⟩ := ok f mem
    exact ⟨hx,hy,fun r ↦ ⟨toY r,toX r⟩⟩
  · intro ok f mem
    obtain ⟨hx,hy,both⟩ := ok f mem
    exact ⟨⟨⟨hx,hy⟩,fun r ↦ (both r).mp⟩,fun r ↦ (both r).mpr⟩

#print axioms sameMenu_iff

def audit (req : Request) : Option String := do
  let ⟨g,x,y,h⟩ := req
  let safe := subsumes g true h y x
  let matched := Gaps.rootMatch g x y
  let shallow := subsumes g true 1 y x
  let sy := signAt g y h
  let sx := signAt g x h
  let each := x.W.map fun i ↦ bit (signAt g {x with W := [i]} h)
  let affected ← if done g y || done g x then pure [] else openings g x y (h-1)
  guard ((done g x || (!done g y && affected.isEmpty)) = safe)
  let witness ← if safe then pure "null" else do
    let a := Strategy.strategy g h x y
    let yes := run g y true h a
    let no := run g x true h a
    guard (yes = true ∧ no = false)
    let missing ← fault g h x a
    pure (array [numbers (encode g h a),numbers [bit yes,bit no],showFault missing])
  return array [numbers [bit safe,bit matched,bit shallow,bit sy,bit sx,bit (done g y),
    bit (done g x),bit (sameMenu g x y)],numbers each,numbers affected,witness]

#print axioms audit
end JsonAudit
