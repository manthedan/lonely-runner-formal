module

public import OddCubes.Reduction
public import OddCubes.Sharp

/-!
# Four cycles and the lower limit for symmetric groups of odd degree

All names below are relative to `OddCubes`. The four public statements are
in Solution. Only the lower bound in the group application uses an external
hypothesis, `PrimitiveFourCycleTypes`.

* Introduction. `Symmetric`, `cubes`, `NormalCover`, `gamma` and `sharp_example`
  give the definitions and equality example. `density_of_profiles` and
  `liminf_of_inputs` give the two reductions.
* §1, Lemma 1. `Profile.triple` is (1). See `shifts_neg`, `Profile.mem_shifts`,
  `Profile.shifts_sum_free`, `exists_threshold`, `Profile.support_bound`,
  `sum_free_two_fifths`. `Kneser.kneser` is the addition theorem for finite
  abelian groups, with `Kneser.period` the full translation stabilizer.
* §2, Lemma 2. `Tail.tail_bound`, `Tail.mask_bound`, `Tail.fifth_power_bound`
  and `Tail.stopping_margin` cover the numerical checks. `sieve`,
  `Eligible.mask_count`, `Eligible.reciprocal_loss`, `Eligible.power_loss`,
  `Eligible.density`, `eligibleClasses_density` and `eligible_row_bound`
  supply the counting and unit estimates.
* §3. `link_count`, `bad_links_bound`, `UniformRemoval.clean`,
  `eligible_gcd_mul` (2), `stopping`, `unmarked_cost`. `uniformRemoval` proves the
  symmetric common-set case of primitive-removal.md. See `Removal.extract`,
  `Removal.regularity`, `Removal.cleaned_edges`, `Removal.count_primitive`
  and `Removal.transfer` for the finite graph proof.
* §4, Lemma 3. `crt_prefix_holes`, `profile_weight_sums`, `linkProfile_mean`
  (3), `row_kneser`, `exists_lift_matching`, `three_row_rounding`,
  `profile_triple_bound`, `assemble_profile`, `Profile.shifts_card` (5).
  `Counts.Stage.missing` proves (4). `Counts.current_lifts` transports
  this inequality to `LiftWeights` and `cyclic_profile` applies the
  resulting triple bound to the cleaned link. See `Counts.Stage.mean`
  for (3) including the finite errors.
* §5, Lemma 4. `Counts.pair_count` uses pairs whose second entry lies in
  (x,n) for both §§4 and 5. `Counts.Stage.prefix_bound` and
  `Counts.Stage.pairs` account for both omitted intervals.
  `Counts.earlier_lifts`, `EarlierWeights.row_bound`, `Counts.Stage.earlier`,
  `Counts.Ready.build`, `Counts.Ready.step`, `profileConstruction`.
* §6. `Marking.periodic_count`, `Marking.LocalTests.extract`,
  `Marking.LocalTests.marked_bound`, `unmarked_bound`, `profiles_unmarked`.
* §7. `gamma_perm_attained`, `NormalCover.exists_symmetric`, `exists_four_cycles`,
  `NormalCover.exists_symmetric_cubes_subset`, `card_cellCandidates`,
  `rectangular_cells`, `card_oneOrRepeated`, `exceptional_small_of_sdiff_bound`,
  `odd_symmetric_lower`. `imprimitive_partition` proves Eberhard–Mellon
  Lemma 3.1 and `imprimitive_cells` specializes it to four parts.
  `transitiveTypes` uses only Lemma 3.2, cases 6–10, for primitive groups.
  `common_divisor_subgroup`, `partition_cases`, `upper_cover`,
  `sparse_degrees` and `upper_along_odd_degrees` prove the upper half.
-/
