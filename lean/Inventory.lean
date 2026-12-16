import AuditMain
import VetoMoments
import MenuBarrier
import ExportFixture
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Fail the build on any dependency outside the two-axiom allowance.
    Iterate imported module tables, including private and generated names.
    Separately count the theorems written by hand: theorem constants with a
    source range that are neither structure projections nor generated
    auxiliaries. No declarations live in this command-only module. -/
set_option warningAsError true
open Lean

run_cmd do
  let env ← getEnv
  let allowed := fun ax ↦ ax == ``propext || ax == ``Quot.sound
  if allowed `unexpectedDependency then throwError "allowlist negative control failed"
  let names : List Name := [`Language,`Edges,`Power,`Decide,`AuditSystem,`Gaps,`AuditEngine,
    `Strategy,`JsonAudit,`Generalize,`VetoMoments,`SemanticProfile,`OrderBarrier,
    `MenuWindow,`MenuBarrier,`ExportFixture,`AuditMain]
  for mod in names do
    let some idx := env.getModuleIdx? mod | throwError "missing module {mod}"
    let decls := env.header.moduleData[idx.toNat]!.constNames
    if decls.isEmpty then throwError "empty inventory for {mod}"
    let mut written : Nat := 0
    let mut clean : Nat := 0
    let mut ext : Nat := 0
    let mut quot : Nat := 0
    let mut both : Nat := 0
    for decl in decls do
      let some info := env.find? decl | throwError "missing declaration {decl}"
      if let .thmInfo _ := info then
        let user := (privateToUserName? decl).getD decl
        let ranged := (← findDeclarationRanges? decl).isSome
        if ranged && !user.isInternalDetail && !env.isProjectionFn decl then
          written := written + 1
      let deps ← collectAxioms decl
      for ax in deps do
        unless allowed ax do
          throwError "{mod} / {decl} depends on forbidden axiom {ax}"
      if deps.contains ``propext then
        if deps.contains ``Quot.sound then both := both + 1 else ext := ext + 1
      else if deps.contains ``Quot.sound then quot := quot + 1 else clean := clean + 1
    logInfo m!"inventory {mod} {decls.size} constants {written} written theorems | none {clean} ext {ext} quot {quot} both {both}"
