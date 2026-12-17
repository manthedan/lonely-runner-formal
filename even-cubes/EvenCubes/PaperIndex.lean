module

public import EvenCubes.Density
public import EvenCubes.Sharp
public import EvenCubes.Transitive
public import EvenCubes.Upper

/-!
# Primitive cubes at even orders and the alternating-group lower limit

Names are relative to `EvenCubes`. The four challenge theorems are in
`Solution`. The public imports above provide the proofs and definitions
independently of the challenge module.

## Introduction

* `Symmetric`, `cubes`, `NormalCover`, `gamma`, `PrimitiveFourCycleTypes`
  are the definitions in the challenge.
* `density` combines the two cases in §§5–6. `sharp_example` gives equality
  at every positive multiple of three.

## §1. Links and positive excess

* `link_count`, `sum_link_count`, `Screen.removable_links`, `Screen.directions`
  count wrapping pairs, remove exceptional totals and select the common
  direction of a short interval.
* Uniform primitive removal for three copies of a symmetric set follows
  from `Removal.extract`, `Removal.improve`, `Removal.regularity`,
  `Removal.cleaned_edges`, `Removal.count_primitive`, `Removal.graphRemoval`,
  `Removal.transfer` and `uniformRemoval`.
* `Kneser.kneser` proves the finite abelian addition theorem.
  `Cyclic.row_disjoint_map`, `row_kneser`, `project_rows`, `Counts.Window.mean`,
  `Counts.Window.overlap` and `Counts.Window.profile` prove (1).
* `Profile.excludes`, `Profile.shifts_sum_free`, `Projected.free`,
  `Profile.support_bound`, `sum_free_two_fifths` and `sum_free_four_elevenths`
  give the sum-free and support bounds for odd orders.

## §2. Conditional bounds

* `Counts.sparse_row`, `Counts.Window.compare` and `Counts.Window.shift`
  give (3). `Counts.projection_size` gives (4).
* `Marking.periodic_count`, `Marking.NearbyTests.bound`, `Screen.population`
  and `Screen.allowed_rate` implement (5). The arithmetic input comes
  from `Tail.mask_bound`, `Eligible.density` and `eligible_row_bound`.
* `Screen.oriented`, `Screen.Directed.local_bound` and `conditional_density`
  give (2) with a prescribed additive error, including short intervals.

## §3. Shared prime tests

* `UpperHalf.support_bound`, `UpperHalf.bad_bound`, `UpperHalf.total_bound`
  and `UpperHalf.upper_half` give (7), accounting for reflection.
* `Nonunit.level_bound`, `Nonunit.prime_bound`, `Nonunit.profile_bound`
  give (8) and (9). `three_bounds` treats all three cases in (6).
* `exclude_profile`, `Screen.window_profile`, `Screen.good_reciprocals`
  and `exclusion_of_conditional` apply (6) to the original totals.

## §4. Reciprocal sums

* `Tail.prime_tail`, `Tail.event_bound`, `Reciprocal.reciprocal_bad`,
  `Reciprocal.euler_bound` and `Reciprocal.passed_lower` give sufficient
  bounds in place of the separate numerical estimates (10).
* `Reciprocal.integral_mass` proves the weighted bound needed in (13)
  with constant 249/1000.

## §5. Even orders prime to three

* `First.classes` gives (11) with the stricter reciprocal cutoff 1/6.
  `unmarked_cost`, `eligible_gcd_mul`, `crt_prefix_bound`, `Counts.Stage.pairs`
  and `Counts.Stage.missing` control the first eligible step.
* The matching argument uses `exists_lift_matching`, `three_row_rounding`,
  `profile_triple_bound`, `Counts.current_lifts`, `cyclic_profile`
  and `Counts.Stage.profile`. `first_profile` and `three_free_density`
  finish this case.

## §6. Multiples of six

* `Midpoint.budget`, `Midpoint.repeated_bound`, `Midpoint.tests_lower`,
  `Midpoint.tests_upper`, `Midpoint.weighted_bound` and
  `Midpoint.midpoint_bound` give (12) with explicit error terms.
* `Midpoint.tail_exception`, `Midpoint.midpoint_cut`, `Midpoint.select_direction`
  and `Midpoint.count_by_rows` sum the residue-wise length bounds.
  `Midpoint.contradiction` and `six_density` finish the proof.

## Group application and the four-cycle count

* `gamma_alternating_attained`, `NormalCover.exists_symmetric`,
  `sign_four_cycles`, `exists_four_cycles` and
  `NormalCover.exists_symmetric_cubes_subset` give the symmetric complement.
* `imprimitive_partition` proves Eberhard–Mellon Lemma 3.1.
  `imprimitive_cells`, `rectangular_cells`, `card_cellCandidates`,
  `card_oneOrRepeated`, `transitiveTypes`, `TransitiveTypes.count` and
  `exceptional_small_of_sdiff_bound` bound the exceptional compositions.
  Only the primitive branch of `transitiveTypes` invokes the explicit
  hypothesis for Lemma 3.2 (6)–(10). See `lower_of_density`.
* `restrict_cover`, `set_group`, `common_divisor_subgroup`, `partition_cases`,
  `selected_family`, `upper_cover`, `sparse_degrees` and
  `upper_along_even_degrees` implement the upper construction along primorials.
-/
