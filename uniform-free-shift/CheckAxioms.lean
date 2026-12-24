module
import Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#print axioms UniformFreeShift.uniform_separation
#print axioms UniformFreeShift.one_lt_iInf_aConst
#print axioms UniformFreeShift.exists_large_gap
#print axioms UniformFreeShift.uniform_separation_rank
#print axioms UniformFreeShift.uniform_separation_real
#print axioms UniformFreeShift.isGLB_rank
#print axioms UniformFreeShift.shifted_lower_bound
#print axioms UniformFreeShift.grid_lower
#print axioms UniformFreeShift.aConst_six_eq
#print axioms UniformFreeShift.six_rank
#print axioms UniformFreeShift.six_real
#print axioms UniformFreeShift.six_lt_iff
#print axioms UniformFreeShift.six_values
#print axioms UniformFreeShift.noncollinear_minima
#print axioms UniformFreeShift.sInf_real_eq_sInf_nat
#print axioms UniformFreeShift.isGLB_real
#print axioms UniformFreeShift.window_lower_bound
#print axioms UniformFreeShift.window_sharp_even
#print axioms UniformFreeShift.window_odd_tendsto
#print axioms UniformFreeShift.joins_forest
#print axioms UniformFreeShift.baseline
#print axioms UniformFreeShift.baseline_aConst

/-! Fail unless every declaration of the library and of `Solution` uses only
the three standard axioms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for (mod, i) in env.header.moduleNames.zipIdx do
    if (`Paper2UniformShift).isPrefixOf mod || mod == `Solution then
      for name in env.header.moduleData[i]!.constNames do
        let bad := (← collectAxioms name).filter fun a =>
          !(#[``propext, ``Classical.choice, ``Quot.sound].contains a)
        unless bad.isEmpty do throwError "{name} depends on {bad}"
        n := n + 1
  if n < 100 then throwError "only {n} declarations inspected"
  logInfo m!"{n} declarations, only standard axioms"
