import Lean
import Lean.Replay

/-! Import only the external mathlib dependencies. Recheck all theorem
declarations and their entire project dependency closure. Exclude unrelated
compiler output, e.g. executable specializations, from the logical audit. -/
open Lean
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "Expected a directory of compiled modules")
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines "modules.txt").filter (fun s => !s.isEmpty)
  let mut dependencies : Array Import := #[]
  let mut dataMap : Std.HashMap Name ConstantInfo := {}
  let mut todo : List Name := []
  for m in mods do
    let (data, _) ← readModuleData (System.FilePath.mk dir / (m ++ ".olean"))
    for imp in data.imports do
      if imp.module.getRoot.toString == "Mathlib" && !dependencies.any (fun d => d.module == imp.module) then
        dependencies := dependencies.push imp
    for c in data.constants do
      if let .thmInfo _ := c then todo := c.name :: todo
      dataMap := dataMap.insert c.name c
  let cnt := todo.length
  let mut constants : Std.HashMap Name ConstantInfo := {}
  repeat
    let n :: tail := todo | break
    todo := tail
    if constants.contains n then continue
    let some c := dataMap[n]? | continue
    if let .axiomInfo _ := c then throw (IO.userError s!"Project axiom {c.name}")
    if c.isUnsafe || c.isPartial then throw (IO.userError s!"Unsupported declaration {c.name}")
    constants := constants.insert c.name c
    todo := c.getUsedConstantsAsSet.toList ++ todo
  let start ← importModules dependencies {} 0
  IO.println s!"Replaying {cnt} theorems and their dependencies ({constants.size} project declarations, {mods.size} modules)."
  let checked ← Environment.replay constants start
  for (n, _) in constants.toList do
    unless checked.contains n do throw (IO.userError s!"Missing declaration {n}")
  for n in ["Sharp.erdelyi", "Sharp.erdelyi_sharp", "Sharp.zhang", "Sharp.zhang_exactly_q",
      "Sharp.extrapolation", "StatementAudit.endpoint", "StatementAudit.finite_interval",
      "StatementAudit.fourier_positive_iff",
      "StatementAudit.zhang_supremum",
      "StatementAudit.endpoint_control",
      "StatementAudit.fourier_control"] do
    unless constants.contains n.toName do throw (IO.userError s!"Missing target {n}")
    IO.println s!"Kernel replay passed for {n}"
  IO.println "All project theorems and their project dependencies replayed."
