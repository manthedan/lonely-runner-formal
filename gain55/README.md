# A 5.5% gain in the Lonely Runner problem

For every finite set of $n \ge 2$ distinct positive integer speeds, the
Lebesgue measure of times in $[0,1]$ when every runner is farther than
$211/(400n)$ from the stationary observer exceeds $10^{-14}$. The threshold
is $1.055$ times the elementary bound $1/(2n)$. The observer is excluded
from $n$.

[Challenge.lean](Challenge.lean) states `LonelyRunner.gain55` using only
Mathlib. [Solution.lean](Solution.lean) proves the identical statement by
applying [`LonelyRunner.Gain55.general`](Gain55/Comparison.lean). The
absolute difference from the rounded position gives distance to the
nearest integer. Either choice at a half-integer gives the same distance.

The [preprint](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55.md) and [verification guide](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/README.md) give
the argument and the original computational checks. All proof data are
included here. Commands involving generators below refer to the original
preprint directory and are optional.

## Build and verify

From this directory with Lean 4.37.0 available through elan, run

```sh
./verify.sh --nanoda
```

The script fetches the Mathlib v4.37.0 cache for the imports used here,
builds the three libraries and runs the following checks. The single
warning in the challenge is the expected placeholder for the statement.

```sh
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
lake env lean Verify.lean
lake env leanexport Solution -- LonelyRunner.gain55 > .lake/gain55.jsonl
lake env nanoda_bin nanoda.json
```

[CheckSignatures.lean](CheckSignatures.lean) loads the modules separately,
checks the exported names against [comparator.json](comparator.json) and
compares elaborated theorem types. [CheckAxioms.lean](CheckAxioms.lean)
and [Verify.lean](Verify.lean) check the axiom lists of the result and
selected intermediate theorems. Nanoda checks the exported proof and its
dependencies with only `propext`, `Classical.choice` and `Quot.sound` allowed.

For additional Lean kernel replay, run `./verify.sh --skip-cache --replay`
or `./verify.sh --skip-cache --fresh`.

## License and provenance

The [MIT license](LICENSE) covers the code, build configuration and
documentation in this directory, including this README. The separately
hosted preprint is outside this grant. See the [preprint’s terms](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/docs/provenance.md#sources-and-terms).

The [project metadata](formalization.yaml) identifies the earlier Lean
proofs used here. The [LonelyRunner modules](LonelyRunner/) retain
[Ali Uyar’s MIT notice](LonelyRunner/LICENSE). [Small.lean](Gain55/Small.lean)
uses `pair_overlap` from [Overlap.lean](LonelyRunner/Overlap.lean) directly.
[ShiftCore.lean](DoubleGap/ShiftCore.lean) adapts its lattice count and
floor integrals to real offsets and both orderings of the speeds.

## Small cases and necessary conditions

* `LonelyRunner.Gain55.up_to_eight` proves the stated strict measure bound for two through eight speeds.
* `LonelyRunner.Gain55.necessary` assumes the small-measure hypothesis for an arbitrary set and proves necessary conditions, including the common divisor and bounds (10), (11) and (13). See the [alternative proof of (13)](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/docs/overlap.md). In these modules `n` denotes the real scale $`N`$ and `V.card` the integer $`n`$ of the paper.

## Interval pairing and profile estimates

* [Interval pairing](Gain55/PairingGeometry.lean) proves all three inequalities in (4), including the inverse-profile length and lifted displacement counts. The unpaid error is defined by its exact measure.
* [Transported error](Gain55/TransportError.lean) proves (4a) for all three payment rules, with separate profiles and multipliers on each interval, and its numerical form under the small-hole hypothesis. The count of outer regions is in [TransportCount](Gain55/TransportCount.lean) and [TransportGrid](Gain55/TransportGrid.lean).
* [Charge identity](Gain55/PairingCharge.lean) identifies the ordinary payment measure with the row used by the existing translation proofs and applies (4) under the small-hole hypothesis.
* [Quadrature](Gain55/Quadrature.lean) proves the signed trapezoid error and the two-sided version of (37) on all three sampling grids for ordinary and reverse plus rows. The profile and mesh hypotheses are explicit.
* [Pairing with quadrature](Gain55/PairingQuadrature.lean) applies the full-grid error bounds to the row functions of (4). For the ordinary charge this gives an integral estimate directly under the small-hole hypothesis.
* [Tabulated profiles](Gain55/ProfileTables.lean) are profiles in the sense of (4) and (37). Their Lipschitz constants and slope variations are finite expressions in the table. [ProfileData](Gain55/ProfileData.lean) holds the 31 tables of [data.py](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/data.py). Run `python3 scripts/generate_profiles.py --check` to compare them.
* [Summed tests](Gain55/ChargeTests.lean) prove the charge identities (1), the tests (4) summed over any set of primary speeds, and (5). [TableTests](Gain55/TableTests.lean) applies (5) to every table, with its errors inside the allowance $`\Delta`$.
* [Joint tests](Gain55/ChargeJoint.lean) count the representations at multiples and nonmultiples of $`p`$ and prove the weighted test of Section 5 with the charge bound (15).
* [Exterior bounds](Gain55/ExteriorChecks.lean) prove (36), (38) and, by rational checks in the kernel, the bounds (6), (7), (16) and (18) outside the bounded boxes of Section 9, for all tables.
* [Bounded boxes](Gain55/ArrangeSound.lean) cut each box into rational triangles on which every term is at most an affine function. The kernel checks integer inequalities at the vertices of about 43,000 triangles. This replaces the sweep along break lines in [profiles.cpp](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/profiles.cpp). [ArrangeMain](Gain55/ArrangeMain.lean) proves (6) and (7) and [ArrangeCaps](Gain55/ArrangeCaps.lean) proves (16) and (18), all without hypotheses. Run `python3 scripts/generate_arrange.py --check` to compare the certificate modules with their stored trees.

## High speeds

* [HighDefs](Gain55/HighDefs.lean) states the bounds (6) and (7) and the lattice estimates (20a) and (20b) as propositions. The results of Section 6 take them as hypotheses. All of them are proved, by `mainBounds`, `auxBounds` and `latticeBounds`.
* [Mass of the high speeds](Gain55/HighMass.lean) proves (21), both bounds of (22), the cutoffs $`h>1/2`$ and $`\ell<0.46`$ and the lower bound on $`z`$ used in Section 8. The hypotheses are the small hole, the divisor of Section 4, (7), (20a) and the auxiliary line of (20b).
* [The graph on the high integers](Gain55/HighGraph.lean) proves (23) without hypotheses in [HighGraphRow](Gain55/HighGraphRow.lean), and (24), (25) and the edge inequality before (26) from (6) and (20b). `Almost.high_selection` gives the weights and the selected set with (26), (29) and (30), assuming (28) for one column of (20b).
* [HighEntry](Gain55/HighEntry.lean) adds the prime caps of [boxes.txt](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/boxes.txt) for the same set. Beyond the small hole and (28) it assumes (6), (7), (16), (18) and (20), which are proved.

## Lattice estimates

* [LatticeLowMeshSize](Gain55/LatticeLowMeshSize.lean) proves (20a) for every size in the kernel, using from (7) only $`K^+\le1.001`$. [LatticeLowTreeCert](Gain55/LatticeLowTreeCert.lean) replaces the row by row optimization of [low.cpp](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/low.cpp) with one certificate for the symmetric quadratic form on blocks of cells. One certificate covers every scale $`N\ge600`$ and another the sizes 24 through 632. Sizes 9 through 23 are checked as in the paper.
* [LatticeLow](Gain55/LatticeLow.lean) follows the paper and derives (20a) from the two comparisons of low.cpp, `LowFinite` and `LowContinuous`. They are not proved in Lean and the theorems above do not need them.
* [LatticeMixed](Gain55/LatticeMixed.lean) proves both lines of (20b) for every size from `MixedFinite` and `MixedContinuous`, which follow [grids.cpp](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/grids.cpp) in [LatticeMixedDefs](Gain55/LatticeMixedDefs.lean). [LatticeMixedMeshAux](Gain55/LatticeMixedMeshAux.lean) proves `MixedContinuous` in the kernel with a block subdivision, so (20b) holds for $`N\ge2100`$. `MixedFinite` is checked for 9 through 16 speeds.
* [LatticeMixedSize](Gain55/LatticeMixedSize.lean) proves (20b) for the other sizes up to 2215 by a different computation and does not need `MixedFinite`. One table bounds the excess on a mesh of side 1/216 for both profiles. For each size the kernel multiplies it by the exact number of pairs in each cell that have no common factor 2, 3 or 5.

## Divisibility, selection and the Euler product

* [Prime shifts](Gain55/PrimeShift.lean) proves the exact formula (9) and bounds the shift statistic using (8) only on the exceptional pairs.
* [Prime caps](Gain55/PrimeCaps.lean) proves (19) for every prime $`p\ge53`$ under the small-hole hypothesis. For $`11\le p\le47`$ it derives (19) from the kernel bounds (18).
* [Caps at 2, 3, 5 and 7](Gain55/PrimeJoint.lean) derive (17) from the kernel bounds (16) and bound $`q-C`$ by concavity from eight strict inequalities. [PrimeCapRows](Gain55/PrimeCapRows.lean) decides these inequalities in rational arithmetic for all 224 pairs of a prime and a strip in [boxes.txt](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/boxes.txt). Together with (19) this gives the second inequality of (26) at every prime. `Almost.weighted_caps` states it under the small-hole hypothesis alone. Run `python3 scripts/generate_caps.py --check` to compare the proposed caps.
* [Weighted divisibility](Gain55/WeightedDivisibility.lean) proves (14), transfers a prime-power cap to the second part of (26), and constructs the high weights from (11). It also gives the coarse cap.
* `graph_selection` derives the first part of (26) and (29) given the unweighted estimate and (28). `selected_bounds` combines this with (30) and the finite logarithm step of (33) for the same positive-mass subset.
* `LonelyRunner.Gain55.exists_selection` supplies a maximizing subset. `LonelyRunner.Gain55.selection_cost_profile` proves (30) for a maximizing subset with the Section 6 penalty and cutoff. The weights, edge function and small-prime data are parameters.
* `pair_cost` proves the prime-factor summation in (31) assuming the local price bounds and the single-prime estimate. `small_prime` proves the small-prime inequality used in (32). `log_comparison` proves the final step of (33) given the finite exponential sum estimate.
* [Small-prime sum](Gain55/Discount.lean) bounds the Section 6 discount and sums the small-prime estimate of (32) using the transferred caps.
* [Local expansion](Gain55/LocalExpansion.lean) bounds a small-prime factor by a telescoping sum. Its coefficients decrease with position under the stated price hypotheses. [Divisor comparison](Gain55/DivisorComparison.lean) proves the sum–integral step and derives the finite form of (33) given a pointwise divisor expansion and an integral bound.
* [Euler product](Gain55/EulerProduct.lean) proves (33) for the local factors and the integral of Section 7, for any parameters satisfying (27). [EulerProductTail](Gain55/EulerProductTail.lean) proves (35) from explicit conditions on the parameters at 2048. [EulerProductCover](Gain55/EulerProductCover.lean) reduces each smaller prime to finitely many comparisons.

## Numerical certificates

* [Rectangle coverage](Gain55/Rectangles.lean) proves that every successful subdivision covers its parent rectangle. [BoxData](Gain55/BoxData.lean) checks the subdivision of the closed domain in Section 8 with 472 leaves using kernel reduction. From the package root, run `python3 scripts/generate_rectangles.py --check` to match the row labels and four endpoints to [boxes.txt](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/boxes.txt). This check does not establish the numerical bounds inside the rectangles.
* [Parameter rows](Gain55/RowsCover.lean) check the ten integers of every row of [boxes.txt](https://github.com/manthedan/lonely-runner/blob/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/gain55/boxes.txt) in rational arithmetic. `rows_cover` gives a row with (27), (28), (29) and the conditions at 2048 for (35) at every point of the domain, assuming the first bound of (22). Exactly nine rows have an empty interval for $`s`$. Run `python3 scripts/generate_rows.py --check` to compare the rows. The other 463 rows are treated next.
* [Scalar comparison](Gain55/ScalarDefs.lean) is the calculation of Section 8 on these 463 rows. [ScalarVolume](Gain55/ScalarVolume.lean) bounds the integral $`Z_0`$ of (33) and the residual terms by step functions and summation by parts. [ScalarLocal](Gain55/ScalarLocal.lean) bounds the contribution of every prime $`P_s<p\le2048`$ at all masses $`s`$ of the row. Together with (35) the right side of (34) is below $`Tb_0`$ on each row. The kernel checks all inequalities in integers. `generate_scalar_volume.py` and `generate_scalar_local.py` in [scripts](https://github.com/manthedan/lonely-runner/tree/bdb1ef22b0318449c538e6f4940ed20cc6d02187/gain55-preprint/scripts) wrote the hints, which need no trust.

## General bound

[Reduction](Gain55/Reduction.lean) produces a selection on a parameter row from the small-measure hypothesis. [LocalCost](Gain55/LocalCost.lean) proves (31), including the case of a single prime divisor of the gcd. [ProductBound](Gain55/ProductBound.lean) sums (31) over ordered pairs of multiples and uses (30) to pay for the heights. For large primes the first endpoint bounds the minimum, and the cap on multiples pays for the price above the first increment. This gives the cost estimate (32). Choosing a tilt for each actual mass of multiples and applying (33) gives (34).

[Comparison](Gain55/Comparison.lean) proves `productBound : ProductBound` for these selections. The scalar bounds and (35) now contradict (29). Applying `general_of_product` to `productBound` gives the unconditional theorem `general`.
