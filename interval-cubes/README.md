# Proper three-cubes in an interval

[Challenge.lean](Challenge.lean) specifies the ordered count and all three
claims using Mathlib alone. [Solution.lean](Solution.lean) proves them without
additional hypotheses. The prefix discrepancy and the cube root are real.
The maximum includes the empty prefix, so it also works at `N = 0`.

* `IntervalCubes.supersaturation` proves the strict bound in (1).
* `IntervalCubes.size_bound` proves the cardinality estimate including
  the term `100 P(A)^(1/3)`.
* `IntervalCubes.sharp` takes the integers strictly above the first third.
  Every sum of three of these integers exceeds the endpoint.

## Reproduction

Use the pinned Lean toolchain and run these commands from this directory.

```sh
lake exe cache get
lake build
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
```

Only the three challenge placeholders give expected warnings.
[comparator.json](comparator.json) selects three theorems and no definitions.
The separate [signature check](CheckSignatures.lean) imports the two modules
in separate environments because they use the same public names. It compares
universe parameters, elaborated types and the bodies of the three definitions
(`cubes`, `excess` and `record`). The axiom report covers all six declarations.

## Reading the proof

[PaperIndex.lean](IntervalCubes/PaperIndex.lean) links the six stages of
the argument. The proof of the covering interval lemma is local to this
project. [Quotient.lean](IntervalCubes/Quotient.lean) reduces by the
stabilizer of the sumset. [Kneser.lean](IntervalCubes/Kneser.lean) adapts
the finite abelian group proof from OddCubes following Matt DeVos.
[Step.lean](IntervalCubes/Step.lean) finds a direction with one exit from
the quotient set by minimizing a sumset boundary twice. The resulting
progression is in the open middle third by [Progression.lean](IntervalCubes/Progression.lean).

The link argument counts possible repeated generators separately for each
sign. The small-order comparison uses a multiple of one order that shifts
the second arc off itself. Separate Fourier estimates for the harmonics
give at most 2100 occupied cells. The block argument uses the parity of
the corrected integer numerator to obtain three collinear points. The
crossing proof counts whole periods inside the test interval. These
changes preserve both constants in the supersaturation theorem.
