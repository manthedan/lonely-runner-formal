# Lonely Runner & Additive Combinatorics — Lean 4 Formalizations

Machine-checked Lean 4 / Mathlib formalizations prepared for [Palomar Registry](https://palomar-registry.org/), accompanying the research preprints in [`manthedan/lonely-runner`](https://github.com/manthedan/lonely-runner).

Every project in this repository is a self-contained Lake package using Lean's `module` system, declarative `lakefile.toml`, a Mathlib-only `Challenge.lean` statement file, a zero-`sorry` `Solution.lean` depending only on `[propext, Classical.choice, Quot.sound]`, `comparator.json`, and `formalization.yaml` (v0.4).

## Formalized Results

| Directory | Result | Toolchain | Status |
| --- | --- | --- | --- |
| [`interval-cubes/`](interval-cubes/) | **Proper three-cubes in an interval** — quantitative supersaturation $K \ge 10^{12} \implies P(A) > 10^{-6} K^3$, cardinality bound $|A| \le 2N/3 + 10^{12} + 100 P(A)^{1/3}$ (Eberhard–Pohoata / Meng Conjecture 1), and sharp terminal-interval example. | Lean / Mathlib `v4.37.0` | Unconditional, 0 `sorry` |
