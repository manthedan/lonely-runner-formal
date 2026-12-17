# A uniform large-cofactor theorem for the rank-three Davenport problem

[Solution.lean](Solution.lean) proves both statements in the Mathlib-only
[Challenge.lean](Challenge.lean). For every prime $p$, set
$G = C_p \oplus C_p \oplus C_{pq}$. In the namespace `RankThree`,

* `davenport_lower` proves $pq+2p-2 \le D(G)$ for every $q \ge 1$.
* `davenport_rank_three` proves that there is a single $Q$ such that
  $D(G)=pq+2p-2$ for all primes $p$ and all $q \ge Q$.

There are no additional hypotheses, including when $p$ divides $q$.
[PaperIndex.lean](RankThree/PaperIndex.lean) maps the sections of the
[paper](https://github.com/manthedan/lonely-runner/blob/main/rank-three/README.md) and its supporting chapters to Lean declarations.

## Reading the statements

A tuple of length $r$ is a function on `Fin r`. A nonempty zero sum is a
nonempty finite set of positions whose values sum to zero. Equal values
at distinct positions can be chosen separately. The infimum defining
`davenport` is attained for finite groups by `davenport_forces`.
[Lower.lean](RankThree/Lower.lean) proves this using partial sums and gives
the extremal tuple of $p-1,p-1,pq-1$ copies of the coordinate generators.

A fresh-context audit read only the challenge and recovered these
definitions and quantifiers. The threshold precedes the prime. Since
$p \ge 2$, the subtraction in the proposed value is exact, and at $p=2$
the value is $2q+2$. For $q=0$ the last factor is infinite and the
infimum defaults to zero. The equality would then be false, so any
witness must be positive.

## Proof and effective bound

[AlonDubiner.lean](RankThree/AlonDubiner.lean) proves the prime,
dimension-three case of [Alon and Dubiner, Theorem 1.1](https://www.tau.ac.il/~nogaa/PDFS/centroid.pdf#page=2).
The bound is $10^{114}p$. The induction translates a large affine fiber
into a lower-dimensional space. In the remaining case, growth of subset
sums followed by Fourier expansion gives two families of complementary
sizes whose sums meet after negation.

The packing argument finds a block of weight $p$ in every sufficiently
large subset. Removing one block at a time keeps every nonempty projected
zero sum in the weight interval $[1,pq-p]$. The final alternating test is
$\binom{w-1}{pq-p}$. It vanishes throughout that interval, while the
empty set contributes a unit.

[Lifting.lean](RankThree/Lifting.lean) proves the general bounded lifting
lemma for signed equations. The argument compares translates of a dense
set using four disjoint reserves. A finite partition of Fourier phases
gives a bounded multiplier and a character. Rescaling before this step
bounds all rational subset sums after division. The main proof uses a
two-reserve specialization in the balanced plane and direct cyclic
arguments on a line. [Weighted.lean](RankThree/Weighted.lean) gives
Boolean-weighted cancellation, and [Rational.lean](RankThree/Rational.lean)
derives the rational version and the maximum lower bound.

[Conclusion.lean](RankThree/Conclusion.lean) proves the result at the
explicit witness `cutoff`. This proof gives a different sufficient
threshold from [constants.md](https://github.com/manthedan/lonely-runner/blob/main/rank-three/constants.md). Its factors are

$$
\begin{aligned}
A &= 3\cdot 10^{114}, & S &= 3(A+(2A+200)),\\
K &= 10^{30}, & L &= 10^8K^8,\\
C &= ((4L+1)^2)^{(2L)^2}, & D &= 8L\cdot 100000^C,\\
Q &= \max(1400,100D)\cdot 15S+1.
\end{aligned}
$$

The proof treats these powers symbolically. Expanding the numeral is
impractical. The separate small-cofactor criterion is independent of the
large-cofactor theorem.

## Verification

Run from this directory with the pinned Lean and Mathlib v4.37.0.

```sh
lake exe cache get
lake build
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
```

The two intentional proof placeholders in the challenge produce warnings.
The signature checker loads the challenge and solution independently,
rejects a solution that imports the challenge, and compares the elaborated
types, universe parameters and definition bodies selected by
[comparator.json](comparator.json). [CheckAxioms.lean](CheckAxioms.lean)
prints the dependencies for both statements, both definitions and the
main auxiliary results.

For an independent kernel check using LeanExport and Nanoda, run

```sh
lake env leanexport Solution -- RankThree.davenport_lower \
  RankThree.davenport_rank_three > .lake/exports.jsonl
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
