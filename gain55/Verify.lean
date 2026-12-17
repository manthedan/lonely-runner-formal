module

public import Gain55

@[expose] public section

open MeasureTheory LonelyRunner.Gain55

-- Check the scope on n and the actual measure inequality for the small cases.
example {V : Finset ℕ} (h2 : 2 ≤ V.card) (h8 : V.card ≤ 8) (hp : ∀ v ∈ V, 0 < v) :
    1/100000000000000 <
      volume.real {t ∈ Set.Icc (0:ℝ) 1 | ∀ v ∈ V,
        211/(400*V.card) < |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)|} :=
  up_to_eight h2 h8 hp

-- Check (34) and the general theorem without a product hypothesis or upper size limit.
example : ProductBound := productBound

example {V : Finset ℕ} (h2 : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    1/100000000000000 <
      volume.real {t ∈ Set.Icc (0:ℝ) 1 | ∀ v ∈ V,
        211/(400*V.card) < |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)|} :=
  general h2 hp

-- Only the three standard axioms are used.
/-- info: 'LonelyRunner.Gain55.up_to_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.up_to_eight

/-- info: 'LonelyRunner.Gain55.productBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.productBound

/-- info: 'LonelyRunner.Gain55.general' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.general

/-- info: 'LonelyRunner.Gain55.necessary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.necessary

/-- info: 'LonelyRunner.Gain55.exists_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.exists_selection

/-- info: 'LonelyRunner.Gain55.selection_cost_profile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.selection_cost_profile

/-- info: 'LonelyRunner.Gain55.graph_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.graph_selection

/-- info: 'LonelyRunner.Gain55.pair_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.pair_cost

/-- info: 'LonelyRunner.Gain55.small_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.small_prime

/-- info: 'LonelyRunner.Gain55.log_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.log_comparison

/-- info: 'LonelyRunner.Gain55.selected_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.selected_bounds

/-- info: 'LonelyRunner.Gain55.weighted_divisibility' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.weighted_divisibility

/-- info: 'LonelyRunner.Gain55.weighted_cap_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.weighted_cap_transfer

/-- info: 'LonelyRunner.Gain55.Almost.coarse_weighted_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.coarse_weighted_cap

/-- info: 'LonelyRunner.Gain55.Almost.high_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.high_weights

/-- info: 'LonelyRunner.Gain55.priceIncrement_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.priceIncrement_bounds

/-- info: 'LonelyRunner.Gain55.priceFactor_le_expansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.priceFactor_le_expansion

/-- info: 'LonelyRunner.Gain55.log_comparison_of_divisors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.log_comparison_of_divisors

/-- info: 'LonelyRunner.Gain55.boxes_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.boxes_cover

/-- info: 'LonelyRunner.Gain55.small_prime_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.small_prime_total

/-- info: 'LonelyRunner.Gain55.PairingProfile.inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.PairingProfile.inverse

/-- info: 'LonelyRunner.Gain55.interval_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.interval_pairing

/-- info: 'LonelyRunner.Gain55.interval_pairing_slower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.interval_pairing_slower

/-- info: 'LonelyRunner.Gain55.interval_pairing_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.interval_pairing_later

/-- info: 'LonelyRunner.Gain55.pairingCharge_eq_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.pairingCharge_eq_row

/-- info: 'LonelyRunner.Gain55.Almost.pairing_row_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.pairing_row_bound

/-- info: 'LonelyRunner.Gain55.quad_variation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.quad_variation

/-- info: 'LonelyRunner.Gain55.quad_trapezoid_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.quad_trapezoid_error

/-- info: 'LonelyRunner.Gain55.quad_error_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.quad_error_row

/-- info: 'LonelyRunner.Gain55.quad_error_plus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.quad_error_plus

/-- info: 'LonelyRunner.Gain55.pairingR_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.pairingR_error

/-- info: 'LonelyRunner.Gain55.pairingRPlus_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.pairingRPlus_error

/-- info: 'LonelyRunner.Gain55.Almost.pairing_integral_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.pairing_integral_bound

/-- info: 'LonelyRunner.Gain55.tableProfile_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.tableProfile_quad

/-- info: 'LonelyRunner.Gain55.tableProfile_lipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.tableProfile_lipschitz

/-- info: 'LonelyRunner.Gain55.tableProfile_var' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.tableProfile_var

/-- info: 'LonelyRunner.Gain55.transport_error_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.transport_error_one

/-- info: 'LonelyRunner.Gain55.transport_error_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.transport_error_two

/-- info: 'LonelyRunner.Gain55.Almost.pairing_error_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.pairing_error_paid

/-- info: 'LonelyRunner.Gain55.Almost.pairing_error_slower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.pairing_error_slower

/-- info: 'LonelyRunner.Gain55.Almost.pairing_error_later' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.pairing_error_later

/-- info: 'LonelyRunner.Gain55.shift_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.shift_exact

/-- info: 'LonelyRunner.Gain55.Almost.shift_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.shift_regular

/-- info: 'LonelyRunner.Gain55.Almost.cap_far' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.cap_far

/-- info: 'LonelyRunner.Gain55.Almost.large_prime_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.large_prime_cap

/-- info: 'LonelyRunner.Gain55.Almost.charge_total_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.charge_total_eq

/-- info: 'LonelyRunner.Gain55.Almost.test_paid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.test_paid

/-- info: 'LonelyRunner.Gain55.Almost.test_slower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.test_slower

/-- info: 'LonelyRunner.Gain55.Almost.symmetric_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.symmetric_bound

/-- info: 'LonelyRunner.Gain55.Almost.joint_test_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.joint_test_one

/-- info: 'LonelyRunner.Gain55.Almost.joint_test_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.joint_test_two

/-- info: 'LonelyRunner.Gain55.Almost.table_symmetric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.table_symmetric

/-- info: 'LonelyRunner.Gain55.Almost.joint_inequality' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.joint_inequality

/-- info: 'LonelyRunner.Gain55.Almost.joint_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.joint_cap

/-- info: 'LonelyRunner.Gain55.Almost.strip_weighted_cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.strip_weighted_cap

/-- info: 'LonelyRunner.Gain55.ext_row_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.ext_row_le

/-- info: 'LonelyRunner.Gain55.ext_shiftKernel_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.ext_shiftKernel_le

/-- info: 'LonelyRunner.Gain55.ext_main_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.ext_main_kernel

/-- info: 'LonelyRunner.Gain55.ext_aux_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.ext_aux_kernel

/-- info: 'LonelyRunner.Gain55.JointTable.ext_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.JointTable.ext_shifted

/-- info: 'LonelyRunner.Gain55.JointTable.ext_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.JointTable.ext_mixed

/-- info: 'LonelyRunner.Gain55.LargeTable.ext_shifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.LargeTable.ext_shifted

/-- info: 'LonelyRunner.Gain55.EulerProduct.euler_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.EulerProduct.euler_comparison

/-- info: 'LonelyRunner.Gain55.EulerProduct.omegaLe_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.EulerProduct.omegaLe_tail

/-- info: 'LonelyRunner.Gain55.EulerProduct.tail_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.EulerProduct.tail_sum_le

/-- info: 'LonelyRunner.Gain55.EulerParams.omegaLe_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.EulerParams.omegaLe_of_cover

/-- info: 'LonelyRunner.Gain55.Almost.highMass_low_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.highMass_low_lt

/-- info: 'LonelyRunner.Gain55.Almost.high_mass_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.high_mass_first

/-- info: 'LonelyRunner.Gain55.Almost.high_mass_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.high_mass_second

/-- info: 'LonelyRunner.Gain55.Almost.high_cutoffs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.high_cutoffs

/-- info: 'LonelyRunner.Gain55.Almost.exc_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.exc_lower

/-- info: 'LonelyRunner.Gain55.highGraph_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.highGraph_row

/-- info: 'LonelyRunner.Gain55.Almost.highGraph_row_saving' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.highGraph_row_saving

/-- info: 'LonelyRunner.Gain55.Almost.highGraph_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.highGraph_mixed

/-- info: 'LonelyRunner.Gain55.highEdge_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.highEdge_pos

/-- info: 'LonelyRunner.Gain55.Almost.highGraph_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.highGraph_edge

/-- info: 'LonelyRunner.Gain55.Almost.high_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.high_selection

/-- info: 'LonelyRunner.Gain55.Almost.selection_with_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.selection_with_caps

/-- info: 'LonelyRunner.Gain55.boxRows_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.boxRows_geometry

/-- info: 'LonelyRunner.Gain55.BoxRow.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.BoxRow.lower_bound

/-- info: 'LonelyRunner.Gain55.BoxRow.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.BoxRow.valid

/-- info: 'LonelyRunner.Gain55.BoxRow.tailOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.BoxRow.tailOK

/-- info: 'LonelyRunner.Gain55.rows_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.rows_cover

/-- info: 'LonelyRunner.Gain55.Almost.row_selection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.row_selection

/-- info: 'LonelyRunner.Gain55.general_of_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.general_of_comparison

/-- info: 'LonelyRunner.Gain55.lattice_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.lattice_low

/-- info: 'LonelyRunner.Gain55.lowFinite_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.lowFinite_small

/-- info: 'LonelyRunner.Gain55.mixed_transport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.mixed_transport

/-- info: 'LonelyRunner.Gain55.mixedContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.mixedContinuous

/-- info: 'LonelyRunner.Gain55.lattice_mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.lattice_mixed

/-- info: 'LonelyRunner.Gain55.lattice_auxMixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.lattice_auxMixed

/-- info: 'LonelyRunner.Gain55.mixedFinite_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.mixedFinite_small

/-- info: 'LonelyRunner.Gain55.ArrTest.value_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.ArrTest.value_le

/-- info: 'LonelyRunner.Gain55.mainBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.mainBounds

/-- info: 'LonelyRunner.Gain55.auxBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.auxBounds

/-- info: 'LonelyRunner.Gain55.largeBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.largeBounds

/-- info: 'LonelyRunner.Gain55.jointBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.jointBounds

/-- info: 'LonelyRunner.Gain55.Almost.weighted_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.Almost.weighted_caps

/-- info: 'LonelyRunner.Gain55.treeTotal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.treeTotal_bound

/-- info: 'LonelyRunner.Gain55.low_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.low_scale

/-- info: 'LonelyRunner.Gain55.lattice_low_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.lattice_low_kernel

/-- info: 'LonelyRunner.Gain55.latticeBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.latticeBounds

/-- info: 'LonelyRunner.Gain55.mixed_of_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.mixed_of_size

/-- info: 'LonelyRunner.Gain55.mixedSmall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.mixedSmall

/-- info: 'LonelyRunner.Gain55.lattice_mixed_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.lattice_mixed_all

/-- info: 'LonelyRunner.Gain55.lattice_auxMixed_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.lattice_auxMixed_all

/-- info: 'LonelyRunner.Gain55.svRow_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.svRow_sound

/-- info: 'LonelyRunner.Gain55.volumeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.volumeOK

/-- info: 'LonelyRunner.Gain55.ScalarLocal.localOK_of_rowE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.ScalarLocal.localOK_of_rowE

/-- info: 'LonelyRunner.Gain55.localOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.localOK

/-- info: 'LonelyRunner.Gain55.scalarOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.scalarOK

/-- info: 'LonelyRunner.Gain55.rowComparison_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.rowComparison_of

/-- info: 'LonelyRunner.Gain55.general_of_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LonelyRunner.Gain55.general_of_product
