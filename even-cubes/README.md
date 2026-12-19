# Primitive cubes at even orders and the alternating-group lower limit

[Solution.lean](Solution.lean) proves the four statements in
[Challenge.lean](Challenge.lean). The challenge imports only Mathlib.
The proofs and their dependencies are local to this Lake project.

| Declaration in `EvenCubes` | Conclusion | Hypotheses beyond the problem data |
| --- | --- | --- |
| `even_cube_density` | Uniform positive excess above two thirds forces a positive cubic count at even orders. | None |
| `sharp` | The nonmultiples of three attain equality at every positive multiple of three. | None |
| `even_alternating_upper` | The covering ratio is at most one sixth plus any given positive tolerance for arbitrarily large even degrees. | None |
| `even_alternating_liminf` | The lower limit of the covering ratio along even degrees is one sixth. | `PrimitiveFourCycleTypes` |

[PrimitiveFourCycleTypes](EvenCubes/PrimitiveTypes.lean) states the
four-cycle cases (6)–(10) of [Eberhard–Mellon, Lemma 3.2](https://arxiv.org/pdf/2410.06999#page=8)
for degrees above 36. The classification is an argument to the last
theorem. The imprimitive case, including Lemma 3.1, is proved in
[Imprimitive.lean](EvenCubes/Imprimitive.lean).

The lower limit uses eventual lower and frequent upper inequalities.
The covering number is the minimum size of a finite family of proper
subgroups whose conjugates cover the group. The default value for an
empty set of possible sizes is zero. The proof establishes attainment
for alternating groups in the range needed for the lower bound.

## Verification

Run these commands from this directory with Lean and Mathlib v4.37.0.

```sh
lake exe cache get
lake clean EvenCubes
lake build
lake env lean --run CheckSignatures.lean
lake env lean CheckAxioms.lean
```

Comparator compares the four theorems listed in [comparator.json](comparator.json).
The configuration selects no definitions (`definition_names: []`).
The separate [signature check](CheckSignatures.lean) loads the two modules
in separate environments and verifies that the solution does not import the
challenge. It compares universe parameters, elaborated types and the bodies
of all five definitions. It also checks the generated match helper, whose
name may trigger a linter warning in the axiom report. The four intentional
proof placeholders are confined to the challenge.

### Independent kernel check

The pinned toolchain also includes LeanExport and Nanoda. To check the
dependency closure of the four proofs directly, run the following from
this directory after the build.

```sh
lake env leanexport Solution -- EvenCubes.even_cube_density EvenCubes.sharp \
  EvenCubes.even_alternating_upper EvenCubes.even_alternating_liminf > .lake/exports.jsonl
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

## Proof guide

[PaperIndex.lean](EvenCubes/PaperIndex.lean) maps the sections and
numbered estimates of the [paper](https://github.com/manthedan/lonely-runner/blob/main/even-cubes/README.md) to Lean declarations.
The formalization adapts the [odd-order development](https://github.com/manthedan/lonely-runner/tree/main/odd-cubes/lean)
and includes the relevant proofs locally.

* The row modulus controls doubling and the Kneser argument. Projection
  to its gcd with the degree implements the shared prime tests. Nearby
  totals use a common endpoint for their hole counts.
* The local estimate chooses one direction for every residue in an
  interval. Reflection sends class i to n−i. Only the primes outside
  the shared tests can spoil the unit condition.
* For orders prime to three, the stricter reciprocal cutoff 1/6 still
  supplies enough eligible steps. The first such step uses the matching
  argument at all bounded refinements.
* At multiples of six, repeated steps lie on the diagonal of an existing
  link. Its three deletion sets bound the diagonal directly. Second
  moments give a weighted bound below 249/1000, sufficient for the
  contradiction. Counting by full periods of length 6M sums the allowable
  lengths for individual residues with an explicit endpoint error.
* Four cycles including fixed points give sign (−1)^(n−4). A proper
  subgroup of the alternating group maps to a subgroup of the symmetric
  group missing some even permutation. In the upper construction, an odd
  element inside each ambient stabilizer corrects the parity of a
  conjugator. The degrees are primorials and the sieve uses a fixed
  finite set of primes at each tolerance.
