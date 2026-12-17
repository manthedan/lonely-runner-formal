module

import Lean

/-! Compare the two public interfaces in separate environments, since the
challenge and solution deliberately declare the same theorem name. -/

open Lean

private def loadModule (mod : Name) : IO Environment :=
  importModules #[{module := mod}] {} (level := .private)

private def checkExports (env : Environment) (mod : Name) (expected : Array Name) : IO Unit := do
  let some i := env.header.moduleNames.idxOf? mod
    | throw (IO.userError s!"missing module {mod}")
  let names := env.header.moduleData[i]!.constants.map (·.name)
  let exported := names.filter fun n => !n.isInternal && !isPrivateName n
  unless exported == expected do
    throw (IO.userError s!"unexpected exports of {mod}: {exported}, expected {expected}")

public def main : IO Unit := do
  initSearchPath (← findSysroot)
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (config.getObjValAs? (Array String) "theorem_names")
  let defs ← IO.ofExcept (config.getObjValAs? (Array String) "definition_names")
  unless names == #["LonelyRunner.gain55"] && defs.isEmpty do
    throw (IO.userError "unexpected comparator targets")
  let challenge ← loadModule `Challenge
  let solution ← loadModule `Solution
  if solution.header.moduleNames.contains `Challenge then
    throw (IO.userError "Solution imports Challenge")
  let expected := names.map String.toName
  checkExports challenge `Challenge expected
  checkExports solution `Solution expected
  for n in expected do
    let some (.thmInfo a) := challenge.find? n | throw (IO.userError s!"missing challenge theorem {n}")
    let some (.thmInfo b) := solution.find? n | throw (IO.userError s!"missing solution theorem {n}")
    unless a.levelParams == b.levelParams && a.type == b.type do
      throw (IO.userError s!"signature mismatch for {n}")
    IO.println s!"match {n}"
