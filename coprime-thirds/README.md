# Coprime sums at orders divisible by two or three

This Lean 4 project formalizes Theorems 1–3 of the
[preprint](https://github.com/manthedan/lonely-runner/blob/98307854dc648d67dc57433529292cd4b3b9ed8a/coprime-thirds/README.md)
and its [rank argument](https://github.com/manthedan/lonely-runner/blob/98307854dc648d67dc57433529292cd4b3b9ed8a/coprime-thirds/rank.md).
The additive theorems apply to **arbitrary sets**. Both covering formulas
take one explicit hypothesis from [Eberhard and Mellon, Lemma 3.2, cases 1–5](https://arxiv.org/pdf/2410.06999#page=8).

## Statements

All seven targets are in the `CoprimeThirds` namespace.
`Challenge.lean` imports only Mathlib. `Solution.lean` supplies the proofs
in a separate environment.

| Declaration | Conclusion | Literature hypothesis |
| --- | --- | --- |
| `coprime_thirds_max` | The tabulated size is attained and is an upper bound. | None |
| `coprime_thirds_maximizers` | A set is free and attains that size exactly when it is listed. | None |
| `coprime_thirds_stability` | Uniform sparse upper bound and stability in the specified odd rows. | None |
| `imprimitive_common_divisor` | If there are at least two cycles, every prime dividing all their lengths gives a full block stabilizer of that block size. | None |
| `imprimitive_criterion` | For relatively prime cycle lengths, existence of a transitive imprimitive overgroup is equivalent to the cycle grouping criterion. Each grouping gives the stated block size. | None |
| `alternating_gamma_nine` | Eventually γ(Aₙ) = (5n + 9)/18 for odd multiples of nine prime to five. | `PrimitiveTypes` |
| `alternating_gamma_three_q` | Eventually γ(Aₙ) = n/3 − n/(3q) + 2 for each fixed least prime divisor q ≥ 5 other than three, at odd multiples of three with q = 5 or 9 ∤ n. | `PrimitiveTypes` |

The primitive test for the ordered pair (x,y) is gcd(x,y,n) = 1. The
pair contributes to `triples A` if x, y and x+y are in A. Equal summands
are allowed. The maximum is stated as a cardinality, so dividing by the
positive order gives the density.

| Order | Maximum size | All maximizers |
| --- | --- | --- |
| Even, with least odd prime divisor q | n/2 + n/(2q) | Multiples of 2 or q |
| Positive power of two | n/2 | Either parity class |
| Odd multiple of 15 | 7n/15 | Multiples of 3 or 5 |
| Odd multiple of 9 prime to 5 | 4n/9 | Residues ±3 and ±u modulo 9, with 3 ∤ u |
| Odd, 3 ∣ n and 9 ∤ n, 5 ∤ n, n > 3 | n/3 + 2n/(3q) | Multiples of 3 or q, where q is the least prime divisor of n/3 |
| 3 | 1 | Every singleton |

At order 63 the three choices of the unit pair modulo nine each give
28 points. The union of the multiples of three and seven has 27.
For stability, δ bounds the proportion of primitive solutions among
all n² pairs and the allowed density deficit. Only the conclusion about
symmetric difference needs a fixed bound K on q in the fifth row.
The proof works with N = 0 under the separate condition n > 3.

For `imprimitive_criterion`, assume the gcd of all cycle lengths is 1,
counting each fixed point as a cycle of length 1. Partition the lengths,
keeping all multiplicities, into at least two nonempty cells and fewer
cells than cycles. Let g be the gcd of the cell sums. A grouping qualifies
if, in each cell of sum s, s/g divides every cycle length in that cell.
The permutation lies in a transitive imprimitive subgroup exactly when
such a grouping exists. Each qualifying grouping gives a full block
stabilizer containing the permutation, with blocks of size g.

The normal covering number minimizes the number of proper subgroups
whose conjugates inside the alternating group cover it. The degree
threshold may depend on q. `PrimitiveTypes` concerns primitive groups of
degree greater than 36 that do not contain the alternating group. It
specifies possible coprime partitions with two or three parts, counting
fixed points. The numerical results do not assert a classification of
all minimum covers.

## Proof guide

* `EvenEquality` handles even orders. `Endpoint` assembles the rank
  inequality for odd lengths at least seven. `Five` proves all 56 ordered
  cut cases at length five. The [finite certificates](https://github.com/manthedan/lonely-runner/blob/98307854dc648d67dc57433529292cd4b3b9ed8a/odd-normal-coverings/ranks.json.gz)
  selected inequalities for these proofs. Lean checks the linear
  combinations, and the build needs no certificate files.
* `DirectedRemoval` lifts to order 13n and projects deletions back to
  the original set. `CompactUnion` and `NineGap` prove the two stability
  estimates. The latter combines removal inside residue classes with
  Kneser's theorem and rounding. `Classification` assembles the rows.
* `Imprimitive` groups cycles by block orbits. `BlockSystems` constructs
  the converse for [Lemma 3.1](https://arxiv.org/pdf/2410.06999#page=7).
  A multiset of multisets preserves multiplicities. The stabilizer may
  permute the blocks, each of which is a fiber of the same size.
* `CoverLowerSparse` bounds primitive pairs of missed sizes.
  `Containment` combines stability, a progression sieve and an inverse
  moment bound to eliminate every outlier. `Forced` uses three cycle
  types with two equal parts to force two transitive members in the
  union case. `Gamma` combines these bounds with explicit covers.

The [earlier Lean development](https://github.com/manthedan/lonely-runner/tree/801ecf0f647ba45ccfe2a96b5b2bf8c60d295008/coprime-odd/lean)
provided the Kneser, uniform removal, even-order, block-orbit and cover
helpers. The needed sources are included here.

## Reproduction

Use Lean and Mathlib v4.37.0. The manifest pins Mathlib to
[`b19a33db3379b26e9dd8e640ee93c4f0548fca0a`](https://github.com/leanprover-community/mathlib4/commit/b19a33db3379b26e9dd8e640ee93c4f0548fca0a).
Run from the directory containing this README.

```sh
lake exe cache get
lake build
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
python3 verify.py
```

The last command requires Python with PyYAML and jsonschema, plus
`leanexport` and `nanoda_bin` on the Lake environment's search path.
It accepts a local copy of the [v0.4 schema](https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json)
as an optional argument. It checks the metadata, source rules, elaborated
signatures, shared definition bodies and axiom lists, then exports the
seven proofs and their dependencies for Nanoda replay. The deliberate placeholders
are confined to the challenge. Comparator's definition list is empty.
