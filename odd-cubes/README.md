# Four cycles and the lower limit for symmetric groups of odd degree

[Solution.lean](Solution.lean) proves all four statements in
[Challenge.lean](Challenge.lean) for the [preprint](https://github.com/manthedan/lonely-runner/blob/4abafa47bb4d57b1d31453d43538ea5c6be6bba5/odd-cubes/README.md).
The density theorem, the equality examples, and the upper bound along
odd degrees are unconditional. The two-sided lower-limit theorem takes
one argument, [PrimitiveFourCycleTypes](OddCubes/PrimitiveTypes.lean).
It states [Eberhard and Mellon, Lemma 3.2, cases 6–10](https://arxiv.org/pdf/2410.06999#page=8)
for primitive subgroups in degrees above 36. The classification itself
is outside this development.

## Which triples count?

Let A be a subset of {1, …, n−1} closed under reflection x ↦ n−x. We count
ordered triples (x, y, z) from A, allowing repetitions. The ordinary integer
sums x+y, x+z, y+z and x+y+z must all lie in A, and no prime dividing n
may divide all three entries.

For every fixed ε > 0 there is a constant δ > 0 such that, for all
sufficiently large odd n, every such A of size at least (2/3 + ε)n
contains at least δn³ qualifying triples. The threshold is sharp. For
every positive multiple n of three, the nonmultiples of three in
{1, …, n−1} form a symmetric set of size 2n/3 with no qualifying triples.

## Build and check

Use Lean and Mathlib v4.37.0 in this directory. On a fresh checkout with
elan and Lake installed, fetch the pinned Mathlib cache before building.

```sh
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env lean --run CheckSignatures.lean
```

The last command loads each module into its own Lean environment. It compares
universe parameters, elaborated types up to binder renaming and definition
bodies. It returns a nonzero exit code on missing declarations. A successful
Lake build by itself does not verify correspondence. [comparator.json](comparator.json)
lists the four theorem targets. The local signature check also discovers
and compares the five definitions in the challenge.

## Proof guide

[PaperIndex.lean](OddCubes/PaperIndex.lean) lists the declarations by section.
The proof uses finite estimates throughout. In particular it does not need a
subsequence on which all profiles converge.

* [UniformRemovalProof](OddCubes/UniformRemovalProof.lean) proves the symmetric
  common-set case of [primitive removal](https://github.com/manthedan/lonely-runner/blob/4abafa47bb4d57b1d31453d43538ea5c6be6bba5/coprime-finite-primes/primitive-removal.md).
  A direct application of ordinary removal after fixing a cutoff would
  introduce a dependence of the removal threshold on that cutoff. Instead
  the partition used for Mathlib’s triangle counting lemma controls prime
  residues. In each part the residue modulo p is fixed or each fiber has
  relative size at most p^(-2/3). With two diffuse parts a collision costs
  at most p^(-4/3). With two fixed parts the proof charges the edge between
  them. The minimum part size bounds every prime fixed in all three parts.
  [UniformTransfer](OddCubes/UniformTransfer.lean) converts deleted edges
  in the cyclic Cayley graph to deleted labels.
* [ProfileConstruction](OddCubes/ProfileConstruction.lean) proves the profile
  assertion at every required marking. For y ≤ x the proof counts pairs
  (v,v+y) with x < v+y < n. The first entry omits a prefix of length x-y
  and a tail of length y. Reflection and CRT give the same baseline as
  the length-x prefix omitted by the second entry. This single calculation
  in [HolePairs](OddCubes/HolePairs.lean) handles both the current and
  earlier links. Adding ε/100 to every normalized hole weight covers the
  finite errors while retaining a strict mean bound.
* [Imprimitive](OddCubes/Imprimitive.lean) groups cycles by their orbits
  on blocks, proving the necessary decomposition of Lemma 3.1 for any
  cycle count. [Transitive](OddCubes/Transitive.lean) applies that result
  and treats the classification argument separately. Cases 6–8 have fixed
  points, case 10 repeats a part, and case 9 has a two-cell partition.
  [Reduction](OddCubes/Reduction.lean) combines the resulting subcubic
  count with the density theorem. [Upper](OddCubes/Upper.lean) constructs
  covers independently of the classification.

## Reusing primitive removal

Import `OddCubes.UniformRemovalProof` for `OddCubes.uniformRemoval` and
`OddCubes.Removal.graphRemoval`. The latter applies to arbitrary simple
graphs on a cyclic group. Its prime tests compare the three vertex
residues. The additive specialization takes a symmetric set of positive
representatives in a cyclic group of any positive order.

## Reusing Kneser's theorem

Import `OddCubes.Kneser` and open `Finset` and `scoped Pointwise`.
For nonempty finsets `A B` in a finite abelian group with decidable equality,
`OddCubes.Kneser.kneser` gives
`#(A + H) + #(B + H) ≤ #(A + B) + #H`, with
`H = OddCubes.Kneser.period (A + B)`. The development follows
[DeVos](https://arxiv.org/abs/1303.3539) and uses induction on the sumset
size followed by induction on the first summand. Saturating both summands
preserves the sumset. This yields the full inequality without passing to
a quotient. No oddness or cyclicity assumption is required.
