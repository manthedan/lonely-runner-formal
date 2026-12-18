module

import Lean

/-! Run with `lake env lean --run CheckSignatures.lean` after building both
libraries. The two modules deliberately use the same names and therefore
have to be loaded into separate environments. Compare fully elaborated
expressions up to binder renaming, with universe parameters and def bodies.
This check supplements Comparator, which also verifies proof dependencies.
-/

open Lean

private def signatureMatches (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type &&
    match a, b with
    | .thmInfo _, .thmInfo _ => true
    | .defnInfo d, .defnInfo e => d.value == e.value
    | _, _ => false

private def loadModule (mod : Name) : IO Environment :=
  importModules #[{module := mod}] {} (level := .private)

private def publicNames (env : Environment) (mod : Name) : IO (Array Name) := do
  let some i := env.header.moduleNames.idxOf? mod
    | throw (IO.userError s!"module missing: {mod}")
  let ds := env.header.moduleData[i]!.constants
  return ds.map (·.name) |>.filter fun n => !n.isInternal && !isPrivateName n

public def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let config ← IO.ofExcept (Json.parse (← IO.FS.readFile "comparator.json"))
  let names ← IO.ofExcept (config.getObjValAs? (Array String) "theorem_names")
  let defs ← IO.ofExcept (config.getObjValAs? (Array String) "definition_names")
  let expected := (names ++ defs).map String.toName
  let a ← loadModule `Challenge
  let b ← loadModule `Solution
  let mut failed := false
  if b.header.moduleNames.contains `Challenge then
    IO.println "Solution imports Challenge"
    failed := true
  let mut declarations := expected
  for mod in [`Challenge, `Solution] do
    let env := if mod == `Challenge then a else b
    for n in ← publicNames env mod do
      unless expected.contains n do
        if mod == `Challenge then declarations := declarations.push n
        else unless declarations.contains n do
          IO.println s!"unlisted declaration in {mod}: {n}"
          failed := true
  for n in declarations do
    match a.find? n, b.find? n with
    | some x, some y =>
      if signatureMatches x y then IO.println s!"match {n}"
      else
        IO.println s!"mismatch {n}"
        failed := true
    | none, _ =>
      IO.println s!"missing in Challenge: {n}"
      failed := true
    | _, none =>
      IO.println s!"missing in Solution: {n}"
      failed := true
  return if failed then 1 else 0
