# Uniform kernel sums and the rank-three Davenport constant

This Lean 4.37.0 project proves **both main theorems** of
[the paper](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/uniform-count/README.md).
All 40 theorems in [Solution.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/Solution.lean) are unconditional.
[Challenge.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/Challenge.lean) states them using Mathlib alone. The proof library
and the solution are independent of the challenge.

Write $C_s=\mathbb Z/s\mathbb Z$. The Davenport constant $D(G)$ is
the least length forcing a nonempty zero-sum subsequence in every list
over $G$. Repeated elements count as separate positions.

**Theorem 1.** For every $\varepsilon>0$, there is a single $N$ such
that for all integers $n\ge N$ and **all** $q\ge1$,

```math
nq+2n-2\ \le\ D(C_n\oplus C_n\oplus C_{nq})\ \le\ nq+2n-2+\varepsilon n.
```

The error is additive. There is no coprimality or growth condition on $q$.

**Theorem 2.** For every $\varepsilon>0$, choose $N$ before $n,m,q$,
the extension and the list. For $n\ge N$ and $1\le m\le q$, take any
exact sequence $0\to C_q\to G\to C_n^3\to 0$ of finite abelian groups.
Every list in $G$ of length greater than $(m+2+\varepsilon)n$ has a
nonempty zero sum or attains at least $m$ distinct kernel elements
as sums of nonempty subsets of positions. This includes nonsplit extensions.

For Theorem 1, reduce the last coordinate of $C_n^2\oplus C_{nq}$
modulo $n$ and take $m=q$. Attaining every mark includes zero.
[Asymptotic](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Asymptotic.lean) uses $\varepsilon/2$ in the count so that rounding and the
additive two fit within $\varepsilon n$. [Sharp](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Sharp.lean) supplies the matching
lower bound.

## Proved results

All names below are in the namespace `UniformCount`. Write
$B=2\cdot10^{114}$ and $D(n,q)=D(C_n\oplus C_n\oplus C_{nq})$.
The input is a tuple indexed by positions. A mark is a residue $c$ whose
image under the kernel injection equals the sum on a nonempty set of
positions. Witness sets for different marks may overlap.

| Declaration | Result |
| --- | --- |
| `kernel_sums_exact_sequence` | Theorem 2, with a common cutoff for all counts, kernel orders and extensions. |
| `davenport_uniform_asymptotic` | Theorem 1, with a common cutoff for all positive cofactors. |
| `kernel_sums_sharp` | For every positive $n$ and $1\le m\le q$, the standard extension has a zero-sum-free tuple of length $(m+2)n-3$ with exactly the marks $1,\ldots,m-1$. |
| `davenport_lower` | $D(n,q)\ge nq+2n-2$ for all positive $n,q$. |
| `davenport_prime_powers` | Equality when $n=p^k$ and $q=p^j$, including zero exponents. |
| `short_vector_zero` | At least $Bn$ terms in $C_n^3$ force an exact $n$-term zero sum for every positive $n$. |
| `kernel_sums_linear` | Length at least $(m-1+B)n$ gives zero or at least $m$ marks in every extension. |
| `davenport_linear` | $D(n,q)\le(q-1+B)n$. |
| `kernel_sums_one` | Theorem 2 at $m=1$ for every kernel order, uniformly in the extension. |
| `davenport_shared_power` | Theorem 1's inequalities whenever $p^k\mid n$ is sufficiently large in terms of $\varepsilon$ and $q=p^j$, uniformly in $p,k,j,n$. |
| `davenport_cube` | $D(C_n^3)=3n-2+o(n)$ through all positive integers. |
| `kernel_sums_prime_kernel` | With $n=p^k$ and kernel order $p$, length $(m+2)n-2$ suffices for zero or $m$ marks, including nonsplit extensions. |
| `exchange_growth` | A translate of the subset sums of $m$ shifts outside the $(m-1)!$-torsion contains at least $m$ elements. |
| `exchange_exponent` | The pair, triple and generator comparisons in the exchange argument imply annihilation by $b$ on the kernel and by $bn$ on the generated subgroup. |
| `plane_disjoint` | For $b\mid c$, at least $b+lc-1$ positions over $C_b\oplus C_c$ force $l$ disjoint nonempty zero sums. |
| `box_disjoint` | For $a\mid b\mid c$, the threshold $B(a-1)+1+b+lc-2a$ suffices in rank three. |
| `first_vector_projection` | Over sufficiently large prime-power cubes, a list of length at least $(m+2)n$ with neither a zero of length at most $n$ nor $m$ disjoint zeros admits a first row of bounded index and height after any prescribed positive fractional loss. |
| `second_vector_projection` | For positive $L$ and length above $(m+2+\varepsilon)n$, assuming no vector zero of size at most $(1+\varepsilon/2)n$ and no $m$ disjoint vector zeros, two bounded rows have a common kernel of order $O(n)$ after losing at most $n/L$ positions. This holds at every sufficiently large prime power. |
| `class_lift_concentration` | If a vector zero uses more than $m$ entries of a single vector class and leaves at least $m$ unused, then outside at most $2m$ exceptions its lifts agree after multiplication by $(m-1)!$, provided fewer than $m$ marks are allowed. |
| `supported_selection_line` | On the line, total weight above $m$ forces zero or $m$ marks, even with all real counts strictly positive. |
| `translated_planar_long` | With horizontal color of order $s$, horizontal mass above $s$ and off-line mass above $m$, every open translate has at least $\min(ms,\lvert G\rvert)$ colors for an onto coloring. |
| `horizontal_packets` | The final horizontal packet inequality of Limits §8 forces a genuine zero, with an explicit floor allowance of one per packet type. |
| `third_projection_split` | At sufficiently large prime powers, the two-row data with loss $n/L$ give a bounded third row with bounded common kernel or `PlanarData`, with total loss at most $2n/L$. |
| `supported_moment_separation` | For any integer polynomial nonzero at the origin, weight above dimension plus total degree gives a supported site where it is nonzero. |
| `supported_selection_one` | Supported selection for integer triples of total weight above three, with no allowed marks. |
| `seven_parities` | If every nonzero nonnegative count vector below capacity hitting an integer point costs more than one and total weight exceeds $L\ge6$, then $L<7$ and compression gives seven distinct nonzero parities with a real pullback. |
| `translated_planar_short_runs` | Horizontal mass above $n$ and transverse mass above $m$ give at least $\min(n,s)\min(m,d)$ colors in every open translate, with $s$ the step order and $d$ the transverse order modulo that step. |
| `moving_lattice_bound` | Under the contracted-box and off-line conditions in the statement, a lattice basis gives weighted $\ell^1$ width at most $8(\lvert A\rvert+1)/\sigma$. |
| `supported_selection_plane` | For marked pairs of integers, positive weights of total above $2+\lvert A\rvert$ force a supported selection outside any finite mark set $A$ avoiding zero. |
| `supported_short_site` | In rank at most three, total weight above eight gives a supported site of cost below $1+\delta$ for every $\delta>0$. |
| `global_selection_prime` | In dimension $r$, total weight above $r+\lvert A\rvert$ gives a global integral site outside $A$ for prime-order marks. Counts have a common prime-power denominator. The integer coefficients can use the entire list. |
| `supported_selection_two` | Supported selection for integer triples of total weight above four, with at most one permitted nonzero mark. |
| `plane_case_two` | The two-row exclusion at $m=2$, including the full-rank branch. |
| `kernel_sums_two` | Theorem 2 at $m=2$, with the threshold chosen before the order $q\ge2$ and the extension. |
| `davenport_cofactor_two` | $D(n,2)=4n-2+o(n)$ through all positive integers. |
| `supported_selection` | For every $1\le m\le q$, integer triples of total weight above $m+2$ admit a supported selection outside any set of fewer than $m$ nonzero marks. |
| `planar_exclusion` | The terminal planar exclusion `PlanarCase m` holds for every $m\ge2$. |
| `plane_case_large` | The two-row exclusion `PlaneCase m` holds for every $m\ge6$, including the full-rank branch. |
| `plane_case` | The two-row exclusion holds for every positive target count. |
| `full_rank` | In a bounded full-rank chart, the strict count threshold rules out a list with fewer than $m$ allowed nonzero marks, uniformly in the cyclic order. |

## How the proofs fit together

[PaperIndex](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PaperIndex.lean) connects the two projection branches to the main results.
The full-rank branch uses [Selection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Selection.lean). The other branch uses the
planar exclusion in [PlanarClosure](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarClosure.lean). Together they give
`plane_exclusion` and `projection_exclusion` for every $m\ge1$.
The theorem `projectionInput` supplies all the cases used by [Uniform](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Uniform.lean).
A finite maximum handles $m<B$. For $m\ge B$, a short
vector zero advances the induction at cost exactly $n$. The passage
from large prime powers to arbitrary large $n$ uses a large prime-power
divisor chosen independently of $m$ and $q$.

See [Groups](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/uniform-count/groups.md), [Projection](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/uniform-count/projection.md), [Limits](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/uniform-count/limits.md),
[cyclic selection](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/cyclic-selection/README.md) and
[translated colors](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/cyclic-colors/README.md).

### Counting and transfer

* [Carry.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Carry.lean) lifts each coordinate generator.
  On a projected zero, the binomial coefficient of order $p^k$ recovers
  the corresponding carry modulo $p$. Multiplication by one linear
  factor per forbidden mark then gives Boolean cancellation in
  [PrimeKernel.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PrimeKernel.lean).
* [Marks.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Marks.lean) appends a deleted block to every
  residual witness, including the empty set. Unless the residual tuple
  already has a zero sum, including the empty set adds a distinct mark.
  This proves the induction for large $m$ without spending any surplus.
* [Transfer.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Transfer.lean) compresses disjoint blocks
  and tests their sums in a pullback extension. Every sufficiently large
  integer has a large prime-power divisor, since an integer greater than
  $D!$ has a prime-power divisor greater than $D$. This gives the passage
  to arbitrary moduli with a uniform length allowance.
* The Davenport basics, Boolean differences and prime Alon–Dubiner proof
  are adapted locally from the [rank-three development](https://github.com/manthedan/lonely-runner/tree/31be2205ece1d880a08ac7554599544f142490cd/rank-three/lean).
  This package has no build dependency on that checkout.

### Packing, exchanges and the first projection

* [PlanePacking.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanePacking.lean) proves the prime
  short-zero lemma and inducts on the smaller modulus.
  [BoxPacking.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/BoxPacking.lean) uses disjoint Alon–Dubiner
  packets. [CubeFactors.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/CubeFactors.lean) splits off
  successive coordinates of maximal image order at prime powers.
  [SmallSubgroup.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SmallSubgroup.lean) gives the quadratic
  and cubic size lower bounds of Groups §1 quantitatively.
* [PoolGrowth.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PoolGrowth.lean) proves a cover, descent
  or new row given robust generation and a valid exchange budget.
  [DigitGrowth.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/DigitGrowth.lean) groups digit lengths
  until their product reaches the truncation scale.
  [FourierProjection.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FourierProjection.lean) controls
  exceptional weight using translation boundaries. [ExtendRow.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ExtendRow.lean)
  uses finite duality to extend the reduced character.
  [FirstProjection.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FirstProjection.lean) iterates the
  test on actual subgroups. In dimension zero, a covering pool cancels
  one unused position, giving a short zero.
* [PoolBound.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PoolBound.lean) proves Projection (4) for
  labeled covering pools given a fillable site. It includes the disjoint
  configuration deletion and permits all subsequent subgroups.
* [FullRank.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FullRank.lean) proves the fixed-support
  rounding step given integral relations spanning the real correction,
  sufficient slack, and mark containment for feasible counts. Its bound
  is independent of the integral representative. [LiftConcentration.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/LiftConcentration.lean)
  supplies the exceptional-lift bound. [LineSites.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/LineSites.lean)
  and [PlanarSlices.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarSlices.lean) give the
  one-dimensional coset count and the long-slice planar result.

### The second projection and the full-rank transfer

* [RowExchange](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowExchange.lean) orients the smallest
  nonzero absolute row height $w$ positively. All first arms use pivot
  positions of height $w$. Exchanging $w$ copies of another height $z$
  against $z$ pivot copies (moving negative terms to the second arm)
  implements a class relation. [RowSamples](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowSamples.lean)
  charges each position a bounded family of comparisons. The estimates
  give either exact class relations in a smaller quotient or a bounded
  correction to the next row.
* [RowFill](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowFill.lean) and [RowCover](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowCover.lean)
  turn coverage into a short vector zero. Positive blocks of $w$ entries
  advance by at least $w$ pivot units. A negative class can instead cancel
  the initial pivots with a bounded final adjustment. This avoids the
  lifted phase in dimension one. [RowSize](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowSize.lean)
  proves the $w^3$ torsion allowance and common-kernel bound.
  [RowTest](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowTest.lean), [RowDescent](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowDescent.lean)
  and [RowBudget](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowBudget.lean) pay for all tests and losses.
  [SecondProjection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SecondProjection.lean) and
  [PlaneProjection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneProjection.lean) assemble the result.
* [ClassRelations](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ClassRelations.lean) realizes generators
  of the integer relation kernel as disjoint arms. [Incidence](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Incidence.lean)
  factors the quotient map through the column lattice. It keeps the
  whole preimage of the marks in unscaled coordinates, including sites
  outside the $n$-multiples. [PlaneVolume](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneVolume.lean)
  proves Groups (2) using a basis of the generated lattice.
  [LatticeRound](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/LatticeRound.lean) bounds the integral
  correction by a finite set of possible discrepancies.
  [SiteFill](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SiteFill.lean) reserves endpoints and realizes
  each permitted target given a covering pool and two-sided slack.
* In full rank [ClassSplit](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ClassSplit.lean) discards at
  most $2m$ exceptions from each concentrated vector class and splits it
  into at most $(m-1)!$ constant classes. [FullClasses](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FullClasses.lean)
  excludes any remaining diffuse class on a used support.
  [FullFibre](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FullFibre.lean) proves annihilation on all
  relations from bounded generators. [UniformSites](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/UniformSites.lean)
  chooses open representations uniformly on the finite set of sites.
  [SupportedTransfer](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SupportedTransfer.lean) and
  [FullTransfer](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FullTransfer.lean) use a finite capacity
  grid and all supports simultaneously. The cutoff is independent of
  the cyclic order and the integer witness.
* [PlaneLimits](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneLimits.lean) proves quantitative
  zero-column and line bounds and the last trivial-intersection deduction.
  [Survival](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Survival.lean) proves a finite form of Limits (9)
  with one rounding loss per type. [Allocation](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Allocation.lean)
  and [FractionalPackets](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FractionalPackets.lean) allocate
  integer packets from arbitrary feasible fractional demands.
  [Horizontal](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Horizontal.lean) applies this to the zero
  class and every positive-negative pair.

### The two-row exclusion

For fixed $m\ge2$ and $\varepsilon>0$, choose a loss denominator $L\ge1$.
For **every** integer bound $H\ge2$, a threshold may depend on
$m,\varepsilon,L,H$. Above it, exclude the following configuration.

* The modulus is $n=p^k$, with $q\ge m$ and $q\ne p$ (other multiples
  of $p$ are allowed). A tuple in an exact extension has length
  $r>(m+2+\varepsilon)n$. All nonempty vector zeros have more than
  $(1+\varepsilon/2)n$ positions.
* Exactly $m-1$ marks occur. They avoid zero, have trivial translation
  stabilizer, and all survive every deletion of at most
  $(1+\varepsilon/2)n$ positions.
* On some $S$ with $L(r-|S|)\le n$, two homomorphisms
  $f,g:C_n^3\to C_n$ have $|\ker(f,g)|\le Hn$. Both coordinates of
  every projected position in $S$ have signed representatives of
  absolute value at most $H$.

The first two conditions come from [Induction.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Induction.lean).
The second projection theorem supplies the two rows for any requested
$L$, since $m$ disjoint vector zeros would give zero or at least $m$
marks. Its bound $H$ depends only on $m,L,\varepsilon$. The exclusion
chooses the tolerable loss before seeing that bound.

### Dimension two and the split

* [PlaneCorrection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneCorrection.lean) constructs a scaled
  inverse on the column span, including deficient ranks. [PlaneSamples](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneSamples.lean)
  and [PlaneStage](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneStage.lean) turn comparisons against
  fixed representatives into exact relations or a bounded correction.
  [PlanePool](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanePool.lean), [PlaneTest](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneTest.lean)
  and [PlaneIteration](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneIteration.lean) perform the pool
  tests and subgroup descent. [PlaneLabels](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneLabels.lean)
  accounts for the positions used by the refinement.
* [PlanePhases](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanePhases.lean) first tests the vector
  exchanges. If the lifted quotient already has the required mark
  containment, the procedure stops. Otherwise a violating site provides
  the target needed to bound the kernel intersection and start the
  lifted iteration. [PlaneBudget](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneBudget.lean),
  [PlaneFixed](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneFixed.lean) and [PlaneUniform](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneUniform.lean)
  pay for both phases and pass to real counts uniformly in $q$.
* [ThirdProjection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ThirdProjection.lean) proves the split.
  [PlaneReduction](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneReduction.lean) uses the full-rank
  transfer on the third-row branch. In [Defs](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Defs.lean),
  `PlanarCase` keeps the length, short-zero, period and survival conditions
  above, takes $L\ge4$ and $\varepsilon L\ge4$, and permits loss $2n/L$.
  The surviving classes have distinct bounded integer pairs $y_i$ and
  values $c_i$ in $G/K$ respecting all integral relations, with
  $\pi(K)\subseteq\ker F$. Every site represented in the contracted
  box of class counts $[N_i/L,(1-1/L)N_i]$ has every lift of its
  quotient mark in $A$.

### Planar limit

[SiteCoordinates](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SiteCoordinates.lean) and
[PlanarModel](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarModel.lean) put the lattice of all kernel
sites in integer coordinates. They preserve subset incidence, cancellation
of zero-column sums modulo $K$, and mark containment on the real box.
[PlanarLines](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarLines.lean) proves the vertical mass
bound in every basis. [WidthReduction](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/WidthReduction.lean)
minimizes the sum of the two widths and tests integral shears.
[WidthSlices](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/WidthSlices.lean) and [MovingLattice](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/MovingLattice.lean)
bound the longer width by lifting integer levels inside the contraction.
[PlanarWidth](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarWidth.lean) applies this to the actual
quotient, giving (8) with bound $8m/\sigma$. [PlanarTightness](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarTightness.lean)
bounds the mass outside radius $R>0$ by the first moment divided by $R$.

[NormalizedCase](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/NormalizedCase.lean) proves that it suffices
to handle the planar configurations above with a bound $C$ on the weighted
first moment of the new integer columns. For any $C>0$ and prescribed
lower bound on $L$, the exclusion may choose $L$ before the original
height bound. The estimate does not require bounded character order.
[ShortSlices](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ShortSlices.lean) counts partial runs on
distinct quotient levels. [BoundaryRun](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/BoundaryRun.lean)
proves return to the horizontal subgroup and the pointed-ray contradiction
given the terminal-color condition. [BoundaryGrowth](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/BoundaryGrowth.lean)
proves growth upon restoring the shortened interval and the final
inequality given the off-line mass bound.

[PlanarGrid](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarGrid.lean) and
[PlanarSlack](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarSlack.lean) retain finitely many
positive types and correct the displacement from all lower endpoints
using two retained columns. The first moment controls that displacement
uniformly. [PlanarResidual](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarResidual.lean) transfers
deletion survival to the retained types. [PlanarPackets](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarPackets.lean)
counts disjoint packets in the original list, including rounding losses.

[PlanarSurvivors](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarSurvivors.lean) derives the mark
and cost restrictions in every basis. [PlanarExclusion](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarExclusion.lean)
straightens a cheap site and reduces to a half-plane. With the longer
horizontal reach at most one, [PlanarShort](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarShort.lean)
forces $m=2$ and applies the packet bound. Otherwise
[PlanarRay](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarRay.lean) forces both reaches above one.
[FirstLevel](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FirstLevel.lean) confines the height-one
off-axis slice to one gap between consecutive integers, even after
spending the unused cost horizontally. [LevelSpread](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/LevelSpread.lean)
uses the two bounding slopes to obtain a wide interval on that level
and too many marks. These finite estimates suffice for the planar branch.

[PrunedExclusion](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PrunedExclusion.lean) and
[PlanarClosure](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlanarClosure.lean) finish `NormalizedCase m`
and `PlanarCase m` for every $m\ge2$. The truncation radius, mesh and
loss denominator are chosen before the height bound.

## Supported cyclic selection in rank three

Write $y_i\in\mathbb Z^3$ for the columns, $w_i\ge0$ for their
weights, and $c_i\in C_q$ for their marks. Suppose $1\le m\le q$ and
$\sum_i w_i>m+2$. For each set $A$ of fewer than $m$ nonzero marks,
`Columns.Selection m` gives a nonempty support $S$ and coefficients
$t_i\in\mathbb R$, $z_i\in\mathbb Z$ on **that same support** with

```math
0<t_i<w_i,\qquad \sum_{i\in S}t_i y_i=\sum_{i\in S}z_i y_i,\qquad
\sum_{i\in S}z_i c_i\notin A.
```

The integers can be negative. A *global* site allows the integer
coefficients to use the whole list. A *supported* site only uses columns
with positive real counts. The difference matters when the site lies
on a face of the cone spanned by the columns.

For example, take the four columns $(1,0,0),(1,2,0),(0,0,1),(0,1,1)$,
each of weight one. The point $(1,1,0)$ is the midpoint of the first
two columns and the integer combination $y_1-y_3+y_4$. Every nonnegative
real representation uses only the first two columns, since the third
coordinate vanishes. Their integer span has even second coordinate.
Thus the point is a global site with no supported representation.

[SelectionReduction](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SelectionReduction.lean) organizes the induction by $k$, the number of
allowed marks. A minimal failure has total weight greater than $3+k$.
[Selection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Selection.lean) proves `Columns.critical` for every $k\ge1$ and
`Columns.selection` for every $m\ge1$. In particular,
`Columns.bounded_selection` proves both bounded instances $m=3,4$.

| Allowed marks | Lean proof | Main step |
| --- | --- | --- |
| $k=1$ | [OneMark](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/OneMark.lean) | Reflection and determinant descent |
| $k=2$ | [ThreeZero](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ThreeZero.lean) | Recover a supported zero modulo three |
| $k=3$ | [SixExclusion](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SixExclusion.lean) | Two lattice layers and a short progression of marks |
| $k=4$ | [FourMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FourMarks.lean) | A short step on a diagonal, using the smaller cases |
| $k\ge5$ | [EightDirections](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/EightDirections.lean) | The weight exceeds the eight-direction bound |

### Support and polynomial moments

[MomentCarry](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/MomentCarry.lean) and [SupportedMoment](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SupportedMoment.lean)
use signed binomial coefficients and a large prime avoiding the orders
of the finitely many relevant site classes modulo their support lattices.
[SelectionWitness](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SelectionWitness.lean) proves selection at $m=1$. [SelectionMinimal](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SelectionMinimal.lean) and
[ConeMix](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ConeMix.lean) prove aperiodicity, survival after
removing a unit and the lower cost bound on all representations of a
supported site. [ParityEnergy](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ParityEnergy.lean) and
[ParityCompression](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ParityCompression.lean) discretize the
weights, minimize integer energy by halving and averaging, then merge
equal particles. The pullback preserves the real site without increasing
cost. It makes no assertion about the support of an integer witness.

[ShortSupport](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ShortSupport.lean) lifts short zeros modulo
a sufficiently large prime on their actual support. [SupportCaps](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SupportCaps.lean)
bounds the mass of a line by one and a plane by three in the absence
of such a selection. [SelectionPlane](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SelectionPlane.lean)
uses the short planar selection and induction on the number of allowed
marks. The base case follows from the supported moment theorem.

### The eight-direction bound

[Available](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Available.lean) composes the real and integral
representations needed to pull a supported selection back to the
original list. [HullTransfer](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HullTransfer.lean) proves
that this property persists under limits of the weights and under a
transfer to a point of the convex hull with zero. [HullMinimum](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HullMinimum.lean)
minimizes the weighted sum of squared lengths on a compact set.
[HullSupport](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HullSupport.lean) restricts to positive weights.
Strict convexity forces each available point of the hull to be a vertex.
Here availability means that a nonnegative real representation has
positive entries on the support of an integer representation.

[RayParity](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RayParity.lean) takes parities in the lattice
generated by the current list, including on a plane. [HullVertex](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HullVertex.lean)
excludes a midpoint if its positive coefficients allow a representation
on the whole cone. [HullPlanes](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HullPlanes.lean) bounds
each plane by three columns. [OddPlane](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/OddPlane.lean)
shows that if two columns share a nonzero parity then their plane has
at most two odd columns.

[HullSector](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HullSector.lean) uses descent on an integral
minor to find new parity classes between two rays. [ParitySlots](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ParitySlots.lean)
associates each repeated parity with a missing nonzero parity.
[SlotCount](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SlotCount.lean) proves that different classes
cannot use the same missing parity and that a class of three needs
two missing parities. Counting the used and missing parities
bounds the list by eight. Equality requires an even column.
[PlaneParity](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneParity.lean) proves that equality also
requires a repeated parity. Thus in [HalfSite](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HalfSite.lean)
a minimizing list of mass above seven has an unsupported lattice point
formed by one or two counts of $1/2$.

[EightDirections](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/EightDirections.lean) proves
`Columns.critical_five` since weight above $3+k$ exceeds eight for
$k\ge5$. It also transfers a failure to rational weights on the same
active list. [BoundedSelection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/BoundedSelection.lean)
gives an equivalent formulation on these bounded lists.
[ShortRound](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ShortRound.lean) and [ShortTransfer](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ShortTransfer.lean)
turn the short supported site into a short vector zero in bounded
full-rank charts. [PlaneReduction](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PlaneReduction.lean)
therefore gives `PlaneCase m` for $m\ge6$ independently of the smaller cases.

### One and four allowed marks

**The eight-column case.** [TriangleForm](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/TriangleForm.lean) puts three coplanar columns
in the form $U,V,W=rU+V$ with $0<r\le1$. [PrimitiveRays](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PrimitiveRays.lean), [RayRectangle](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RayRectangle.lean)
and [SevenSteps](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SevenSteps.lean) count parities using the first lattice step on each
ray. Eight columns force a diagonal $W$ whose first step is at most
half of $W$. [DiagonalShift](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/DiagonalShift.lean) deletes portions of total weight at most
one. If both outer columns have pair sums above one with $W$, every
surviving site can absorb the short step. Aperiodicity makes its mark
zero in every representation, while $W$ itself is supported. [FourMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FourMarks.lean)
applies this contradiction when total weight exceeds seven. The
smaller cases supply survival after compression.

**One allowed mark.** [AxisDeletion](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AxisDeletion.lean) and [UniqueFace](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/UniqueFace.lean) show that a plane
contains at most one supported site realized entirely on that plane.
[OpenCounts](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/OpenCounts.lean) separates the open count box from a fiber. [FaceIncidence](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FaceIncidence.lean),
[FaceMoment](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FaceMoment.lean) and [InteriorSite](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/InteriorSite.lean) then give a site with all counts positive.
[FourRows](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FourRows.lean), [RowEquality](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RowEquality.lean) and [FourPoint](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FourPoint.lean) prove the inequality and equality
cases needed for [four-point reflection](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/three-colors/saturation.md).
[SiteFrame](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SiteFrame.lean), [SiteRelation](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SiteRelation.lean), [SiteDescent](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SiteDescent.lean) and [SiteResidues](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SiteResidues.lean) use a frame
of site differences minimizing the absolute determinant. A nontrivial
prime relation would give a smaller determinant. [OneMark](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/OneMark.lean) concludes
that the interior site is an integer combination of differences.
A constant mark would therefore be zero. [SecondCount](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SecondCount.lean) transfers the
result to the uniform count at $m=2$ and the Davenport bound at $q=2$.

### Reducing two and three marks to lattice characters

[BoundarySites](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/BoundarySites.lean) excludes four distinct
boundary sites. [IntegralReflection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/IntegralReflection.lean) handles any four sites whose sum
is even in the generated lattice, including repeated inputs. [SiteLabels](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SiteLabels.lean)
halves any nonzero discrepancy from an affine label using this
reflection. [LabelMoment](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/LabelMoment.lean) applies the degree-two moment to a binary
label. [BinaryMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/BinaryMarks.lean) forces a pair of opposite marks of order three.
[OrderThree](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/OrderThree.lean) uses saturation to extend the reduced character to the
whole lattice modulo three. The two-mark case thus reduces to the
[supported zero problem](https://github.com/manthedan/lonely-runner/blob/7f55c62bd64c8ba499829fa2367e935d21c255ba/supported/README.md).
At three allowed marks, [ThreeMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ThreeMarks.lean) proves descent to the lattice by
deleting the outer rays of a facet carrying the exceptional mark.

**Prime moduli.** [MomentCarry](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/MomentCarry.lean) and [PrimeSite](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PrimeSite.lean) use signed binomial
coefficients to detect division by a prime power. They yield a global
selection for prime marks in every dimension. If it has no supported
representation in a minimal failure, [PrimeFace](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/PrimeFace.lean) confines its real
support to a plane. The lattice generated there has at most two
generators among the selected columns. Division by the prime fails
only if a pair is dependent modulo the prime in the full lattice.
[BoundedSelection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/BoundedSelection.lean) collects these necessary conditions and proves the
equivalence with the unrestricted supported selection family.

### From a global site to a supported site

A global site of cost at most one has $\sum_i t_i\le1$. For the
two- and three-mark failures, [CheapMark](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/CheapMark.lean) and [CheapDiagonal](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/CheapDiagonal.lean) use
survival and aperiodicity to show that such a site has mark zero.
[AxisBasis](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AxisBasis.lean) and [AxisCoordinates](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AxisCoordinates.lean) project along its direction.
[AxisReserve](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AxisReserve.lean) reserves a step on that axis. The remaining planar
weights and widths allow [CenterOpen](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/CenterOpen.lean) to find a mark outside $A$,
and [AxisLift](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AxisLift.lean) lifts the planar counts. This proves `Few.no_cheap`
in [AxisExclude](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AxisExclude.lean).

The next minimization works in the lattice generated by the columns.
It can now use **every** lattice point in their convex hull with zero. [HullCharge](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/HullCharge.lean) and
[GlobalMinimum](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/GlobalMinimum.lean) keep track of how much weight can move onto a face.
[Compressed](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Compressed.lean) gives real pullbacks, and [SolidPairs](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SolidPairs.lean) bounds the new
list by seven columns. Its convex hull with zero contains no
lattice points other than the vertices.

Suppose a global site in the new box has a mark outside $A$.
[CompressedCut](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/CompressedCut.lean) and [FaceComparison](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FaceComparison.lean) confine its pullback to a face.
The compressed face has columns $p,r,x=p+r$, and the exceptional
site is $x$. Each of $p,r$ has combined weight above one with $x$.
[FaceAxes](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FaceAxes.lean), [FaceCrossing](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FaceCrossing.lean) and [FaceIntegral](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FaceIntegral.lean) compare the two faces.
After interchanging the axes if necessary, the coordinates have the form

```math
p=(1,\beta),\qquad r=(0,\eta),\qquad \eta>0,\qquad \beta+2\eta\le1.
```

[AlignedMass](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AlignedMass.lean) bounds the total original weight on the face by two.
With three allowed marks, the compressed mass exceeds six and each
of at most seven weights is below one. Thus every triple has mass
above two, contradicting the face bound. [FullSites](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/FullSites.lean) concludes that
all global sites are trapped in $A$ and exactly seven columns remain.

With two allowed marks the group has already been reduced to $C_3$.
The prime-order theorem finds a global zero. [AlignedCharge](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AlignedCharge.lean) shows
that the mass on the shorter ray is bounded by the original mass on
that ray. Its second estimate lets [AlignedProjection](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AlignedProjection.lean) reserve the
zero diagonal while keeping the vertical weight on the shorter vector.
[AlignedZero](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/AlignedZero.lean) applies the planar argument to rule out the exceptional
face. This gives `Columns.critical_two` in [ThreeZero](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ThreeZero.lean).

### Three marks and the eight-vertex hull

[EmptyHull](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/EmptyHull.lean) includes the origin with the seven compressed columns.
[MaxVolume](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/MaxVolume.lean) chooses a tetrahedron of maximum absolute determinant.
[Barycentric](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Barycentric.lean) and [TetraGrid](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/TetraGrid.lean) describe lattice points by their
barycentric numerators modulo the determinant $D$. Each nonzero
residue row has four positive entries summing to $2D$.
[ScarfRows](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ScarfRows.lean) and [White](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/White.lean) compare the rows to obtain a pair of
coordinates whose sum is integral on the lattice. The residue-table
argument follows Scarf's proof in [Haase, Nill and Paffenholz,
*A Course on Lattice Polytopes*, §6, Theorems 6.33–6.34](https://www2.mathematik.tu-darmstadt.de/~paffenholz/daten/preprints/20260324_Lattice_Polytopes.pdf#page=145).

[SevenParity](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SevenParity.lean) rules out a maximal tetrahedron generating the entire
lattice. [TetraSquare](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/TetraSquare.lean) and [WidthOne](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/WidthOne.lean) exclude vertices outside the
two consecutive levels of the integral coordinate sum. This proves
the needed eight-vertex case of Howe's width-one theorem in Lean.
[Layers](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/Layers.lean), [LayerSquare](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/LayerSquare.lean) and [LayerBasis](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/LayerBasis.lean) show that each level consists
of four vertices of a unimodular parallelogram. In the coordinates
of [TwoLayers](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/TwoLayers.lean) and [NormalBox](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/NormalBox.lean), the lower columns are
$e_1,e_2,e_1+e_2$ at height zero. The upper columns are
$0,a,b,a+b$ at height one, with $\det(a,b)=1$ in the plane.

[SliceBounds](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SliceBounds.lean) slightly decreases the weights while preserving total
mass above six. [RoofStrips](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/RoofStrips.lean) takes unit counts on each of two
opposite edges to construct intervals at height two. [EdgeBox](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/EdgeBox.lean) and
[EdgeMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/EdgeMarks.lean) use [CenterVariation](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/CenterVariation.lean) to obtain two different starting
marks for each nonzero edge difference. [ProgressionMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ProgressionMarks.lean) shows
that the three permitted values form an arithmetic progression
whose step has nonzero double.

For step order above six, a discrepancy in the reflection identities
for labels $0,1,2$ is a multiple of the order and has absolute value
at most six. Thus it vanishes, and the labels lift to an affine
functional $P$ after multiplication by a common denominator $D$. [TripleLabel](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/TripleLabel.lean) uses the cubic
$P(P-D)(P-2D)$. It vanishes at every supported site, so the moment
theorem forces it to vanish at the origin too. The origin would
then have an allowed mark, contradicting $0\notin A$.

For the remaining orders, [ShortOrder](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/ShortOrder.lean) restricts the character to the cyclic
subgroup generated by the step. Orders one and two cannot give three
distinct progression terms. At order three the set would have a nonzero
period. At order five the prime-order theorem applies. At even order [EvenMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/EvenMarks.lean) doubles the odd columns and halves
their weights. At most four columns are odd, so the new mass exceeds
four and at least two allowed marks must be even. [SixMarks](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SixMarks.lean) rules
out order four and leaves only $\{2,3,4\}$ at order six.

Finally [DiagonalGrid](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/DiagonalGrid.lean) and [DiagonalBox](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/DiagonalBox.lean) work in the index-two
horizontal lattice. A translate at height two in its odd coset has
two distinct marks by the planar variation theorem. Both must be
the unique odd allowed value, three. This contradiction proves
`Columns.critical_three` in [SixExclusion](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/UniformCount/SixExclusion.lean).

## Verification

Run from this directory with Lean and Mathlib v4.37.0. The manifest pins
[Mathlib](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).

```sh
lake exe cache get
lake build
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
lake env lean CheckStatements.lean
```

The only build warnings are the 40 deliberate proof placeholders in
[Challenge.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/Challenge.lean). [CheckSignatures.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/CheckSignatures.lean) loads the two modules in
separate environments, compares all 40 theorem types and eight
definition bodies, and rejects any solution importing the challenge.
[CheckAxioms.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/CheckAxioms.lean) reports exactly `propext`, `Classical.choice` and
`Quot.sound` for each theorem. The Palomar v0.4 metadata in
[formalization.yaml](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/formalization.yaml) lists the same 40 declarations as [comparator.json](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/comparator.json),
which has `definition_names` empty and `enable_nanoda` set to true.

[CheckStatements.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/CheckStatements.lean) runs in a separate process importing only the
challenge and Mathlib. It checks Theorem 2 against the expanded
exact-sequence statement and checks Theorem 1 against the two uniform
inequalities. It proves that the count is equivalent to a bound on
the cardinality of the full set of attained residues, with the extension
chosen before the target count. It derives the normalized error estimate
and proves
that the infimum defining the Davenport constant is attained in
every finite abelian group. It also constructs exact sequences for
every positive $n,q$, lengths above threshold, two coordinate rows
with common kernel of order $n$ and a nonempty planar class.

With matching LeanExport and Nanoda executables on the path, run

```sh
lake env leanexport Solution -- $(python3 -c 'import json; print(*json.load(open("comparator.json"))["theorem_names"])') > .lake/exports.jsonl
cat > .lake/nanoda.json <<'JSON'
{
  "export_file_path": ".lake/exports.jsonl",
  "num_threads": 8,
  "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "print_success_message": true
}
JSON
lake env nanoda_bin .lake/nanoda.json
```

For the extended check, [ListTheorems.lean](https://github.com/manthedan/lonely-runner/blob/formalize-uniform-count/uniform-count/lean/ListTheorems.lean) prints the theorem names
in `Solution` and the proof library, including generated equation lemmas.
Repeat the export and kernel check with this larger list.

```sh
lake env lean --run ListTheorems.lean > .lake/theorems.txt
lake env leanexport Solution -- $(cat .lake/theorems.txt) > .lake/exports.jsonl
lake env nanoda_bin .lake/nanoda.json
```

To replay the extended export with all six kernels bundled with Lean,
run the following on a machine with Bubblewrap support.

```sh
lake check --paranoid --from-export=.lake/exports.jsonl
```

### Verified build

The clean project build took 196.950 seconds with cached dependencies.
There are 263 Lean source files and 29,639 lines, with at most 377 lines
per file. Nanoda checked **49,592 declarations** for the 40 compared
theorems. The extended export had 1,435 theorem names and covered
**49,886 declarations**. Both checks finished with zero errors.

Lake Comparator accepted the saved challenge and solution exports.
The extended export also passed Lean's default and paranoid kernels,
`lean4lean`, `nanoda`, `con-leche` and `con-ron`. These extra replays
ran on the local export files without Bubblewrap because the host
denied loopback setup.
