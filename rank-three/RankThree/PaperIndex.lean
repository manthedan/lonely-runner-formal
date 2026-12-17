module

public import RankThree.FiberBound
public import RankThree.Lifting
public import RankThree.PlaneLinearFull
public import RankThree.Rational
public import RankThree.Weighted

/-!
# Index to the rank-three Davenport proof

Declaration names below are relative to `RankThree`. The two public
challenge statements are proved in the separate solution module. Positions
are distinct indices even when their labels agree.

## README.md

* The theorem follows from `lower_bound` and `rank_three_at_cutoff`.
  The latter gives the witness for `uniform_equality`.
* The outside theorem is `alonDubiner`, with `adBound` at dimension three.
  The induction in `alonDubiner_finrank` translates a large affine fiber
  into a kernel. In the other case `initial_density` uses `spanning_growth`
  and `grow_pair`. The Fourier estimate `Expansion.spectral_bound` feeds
  `expansion` and `amplify`. Finally `two_halves` and `spread_zero` produce
  a zero sum of exactly p terms.
* §1. Finiteness and the lower example are `force_of_card`,
  `davenport_forces`, `basisTuple`, `basisTuple_free` and `lower_bound`.
  The projection is `project`. Subspace descent and the three disjoint
  covers are `Reserve.point_indicator`, `Reserve.cover`, `exists_reserves`
  and `nonzero_space`.
* §2. See `BlockPacking`, `pack_blocks`, `BlockPacking.extend`,
  `pack_avoiding`, `blockResidue`, `BlockPacking.residues_free` and
  `BlockPacking.card_lt`. The cyclic estimates are `concentration` and
  `unit_of_majority`. The scale is transferred by `scale_reserve`,
  `pack_with_scale`, `small_weight`, `common_scale` and `normalized_scale`.
* §3. See `Reserves.representatives`, `Reserves.triple`, `Reserves.defect`,
  `approximate_character`, `Reserves.character`, `inside_labels` and
  `outside_lift`. The cyclic average is integral since p divides pq.
* §4. The stronger `unit_block` supplies a block of weight p inside
  every sufficiently large subset. Thus `no_wrap` can induct by deleting
  one such block. The exact range is `weight_range`.
* §5. See `transfer_alternating`, `choose_neg_one`, `choose_shift_zero`,
  `alternating_contradiction`, `force_of_cancellation` and
  `equality_of_cancellation`. The single shifted binomial test vanishes
  on weights from 1 through pq−p and is a unit at the empty set.

## labels.md

* §1. `DiffDegree` uses iterated differences. See `DiffDegree.alternating`,
  `DiffDegree.alternating_shift`, `DiffDegree.int_choose`, `choose_period`,
  `DiffDegree.period_pow`, `local_cancel` and `top_choose`.
* §2. The two line facts are `line_linear` and `line_hom`.
  `signedCount_line`, `signedCount_plane`, `plane_critical` and
  `block_linear` supply the coefficient argument. The balanced and full
  plane claims are `plane_linear` and `plane_linear_full`.
* §3. The top coefficient and the omitted-slope argument are `digit_top`,
  `slope_vanishing`, `Wronskian.product_wronskian`, `wronskian_two`,
  `no_two_heavy` and `no_digit_regular`. With enough vertical positions
  `no_digit` selects p−1 of them and 2p−1 other positions directly.
  See `Balanced.kill`, `plane_lift_obstruction` and `digit_descent`.
* §4. `fiber_hom` and `fiber_bound` prove the fiber restriction by
  completing to a target and showing that the labels form a homomorphism.

## lifting.md

The standalone lemma is `bounded_lifting`. It treats all admissible
signed equations at once, for an arbitrary cyclic modulus. The proof
uses finite Fourier estimates in place of the lattice and walk arguments.

* §1. The short relation hypothesis is `ShortRelations`.
  `Dense.reserve`, `Dense.common_shift`, `four_reserves` and `signed_anchor`
  give a dense set and compatible modular differences on four translates.
* §2. `smooth_corr`, `smooth_partition_explicit`, `anchor_compare` and
  `phase_compare_at` control translated phases uniformly over all groups.
* §3. The finite partition and pigeonhole argument in `phase_cells_at`
  and `fine_cells` give a bounded positive multiplier and a character.
* §4. `unwrap_small`, `sum_chunks_scaled`, `unwrap_four` and `signed_phase`
  make the equations exact. The initial rescaling in `lift_scale` and
  `ShortRelations.rescale` gives the bound on all rational subset sums.
  The main proof uses the sharper specializations below.

## cancel.md

* Proposition (1) is `weighted_line` and `weighted_plane`. Boolean
  polynomials are specified by their coefficients on subsets in
  `restrict_monomial` and `weighted_boolean_sum`. Dimension zero has no
  nonzero positions. Degrees below p are handled by `short_cancel`.
* §1. See `cyclic_cover`, `line_model`, `cyclic_primitive`,
  `LineModel.lipschitz`, `line_lift_full`, `line_lift` and `line_cancel`.
* §2. The coverage proof uses `wronskian_one`, `plane_cover` and
  `Balanced.complete`. See `Balanced.anchor`, `uniform_phase`,
  `Balanced.unwrap`, `scaled_lift`, `Balanced.large_lift`, `uniform_lift_at`
  and `local_cancel` for lifting and removing powers of p.
* §3. The split uses `factor_weights`, `split_cancel`, `signed_weight`
  and `long_line`. For the shorter line see `Fibers.factor`,
  `target_indicator`, `small_targets`, `target_lift`, `Fibers.exact`
  and `thin_line`. The cases are combined by `plane_at` and `high_of_plane`.
* §4. `zero_extend` and `all_cancel` allow arbitrary lengths and zero
  positions. `rational_crt` uses a modulus congruent to one modulo p
  times the common denominator. The consequences are `rational_cancel`,
  `rational_boolean_cancel`, `rational_max` and `rational_max_intrinsic`.

## constants.md

* §1. `phaseBound` and `finePhaseBound` count the phase cells and codes.
* §2. `liftConstant` includes the line cases and the plane multiplier.
* §3. `adBound`, `packLimit`, `weightLimit`, `boundFrom` and `cutoff`
  give the effective alternative threshold in `rank_three_at_cutoff`.
-/
