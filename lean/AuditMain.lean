import MenuWindow

/-! A bounded line protocol permits batch auditing without one process
    per panel. Parse errors and failed certificates produce a single null.
    Opcodes: 1 audit, 2 replay a plan, 3 replay per reading,
    4 profile certificate, 5 joint-menu window check. -/
set_option warningAsError true

open JsonAudit

/-- Hold the proposed strategy fixed and change only the possible reading. -/
def replayIndividually (req : Request) (rest : List Nat) : Option String := do
  let a ← finish (readPlan req.g req.h req.y) rest
  guard (PrecedentLean.Language.run req.g req.y true req.h a = true ∧
         PrecedentLean.Language.run req.g req.x true req.h a = false)
  return numbers (req.x.W.map fun i ↦
    bit (PrecedentLean.Language.run req.g {req.x with W := [i]} true req.h a))

def executeRequest (s : String) : Option String := do
  let op::tokens ← parse s | none
  let (req,rest) ← request.run tokens
  match op with
  | 1 => guard (rest = []) *> audit req
  | 2 => replay req rest
  | 3 => replayIndividually req rest
  | 4 => guard (rest = []) *> SemanticProfile.certificate req
  | 5 => guard (rest = []) *> pure (numbers [bit (MenuWindow.check req.g req.h req.x req.y)])
  | _ => none

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  for _ in [:100000] do
    let line ← input.getLine
    if line.isEmpty then break
    let start ← IO.monoNanosNow
    match executeRequest line with
    | none => output.putStrLn "null"
    | some result =>
      let stop ← IO.monoNanosNow
      output.putStrLn (array [(stop - start).repr,result])
    output.flush

#print axioms replayIndividually
#print axioms executeRequest
#print axioms main
