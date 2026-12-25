module
import Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms

#print axioms RiffordFirstArrival.tau_eq_min
#print axioms RiffordFirstArrival.S_one
#print axioms RiffordFirstArrival.S_two
#print axioms RiffordFirstArrival.S_three
#print axioms RiffordFirstArrival.S_four
#print axioms RiffordFirstArrival.S_five
#print axioms RiffordFirstArrival.five_late_iff
#print axioms RiffordFirstArrival.five_profile
#print axioms RiffordFirstArrival.five_second_ratio
#print axioms RiffordFirstArrival.S_six_ge
#print axioms RiffordFirstArrival.S_seven_ge
#print axioms RiffordFirstArrival.S_nine_ge
#print axioms RiffordFirstArrival.bonfioli_family
#print axioms RiffordFirstArrival.ap_barrier
#print axioms RiffordFirstArrival.ap_supremum
#print axioms RiffordFirstArrival.dispersion
#print axioms RiffordFirstArrival.late_majority
#print axioms RiffordFirstArrival.early_of_dispersed
#print axioms RiffordFirstArrival.individual_train_barrier
#print axioms RiffordFirstArrival.outliers
#print axioms RiffordFirstArrival.shifted_concentration
#print axioms RiffordFirstArrival.merging

/-! Fail unless every declaration of the library and of `Solution` uses only
the three standard axioms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  for (mod, i) in env.header.moduleNames.zipIdx do
    if (`Paper3RiffordArrival).isPrefixOf mod || mod == `Solution then
      for name in env.header.moduleData[i]!.constNames do
        let bad := (← collectAxioms name).filter fun a =>
          !(#[``propext, ``Classical.choice, ``Quot.sound].contains a)
        unless bad.isEmpty do throwError "{name} depends on {bad}"
        n := n + 1
  if n < 100 then throwError "only {n} declarations inspected"
  logInfo m!"{n} declarations, only standard axioms"
