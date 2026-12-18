# Lonely Runner & Additive Combinatorics — Lean 4 Formalizations

Machine-checked Lean 4 / Mathlib formalizations prepared for [Palomar Registry](https://palomar-registry.org/), accompanying the research preprints in [`manthedan/lonely-runner`](https://github.com/manthedan/lonely-runner).

Every project in this repository is a self-contained Lake package using Lean's `module` system, declarative `lakefile.toml`, a Mathlib-only `Challenge.lean` statement file, a zero-`sorry` `Solution.lean` depending only on `[propext, Classical.choice, Quot.sound]`, `comparator.json`, and `formalization.yaml` (v0.4).

## Formalized Results

| Directory | Result | Toolchain | Status |
| --- | --- | --- | --- |
| [`gain55/`](gain55/) | **A 5.5% gain in the Lonely Runner problem** — unconditional proof that for every finite set $V$ of $n \ge 2$ distinct positive integer speeds, simultaneous clearance exceeds $211/(400n) = 0.5275/n$ on a set of measure $> 10^{-14}$. | Lean / Mathlib `v4.37.0` | Unconditional, 0 `sorry` |
| [`interval-cubes/`](interval-cubes/) | **Proper three-cubes in an interval** — quantitative supersaturation $K \ge 10^{12} \implies P(A) > 10^{-6} K^3$, cardinality bound $|A| \le 2N/3 + 10^{12} + 100 P(A)^{1/3}$ (Eberhard–Pohoata / Meng Conjecture 1), and sharp terminal-interval example. | Lean / Mathlib `v4.37.0` | Unconditional, 0 `sorry` |
| [`rank-three/`](rank-three/) | **Uniform large-cofactor rank-three Davenport constant** — unconditional proof (including Alon–Dubiner in $\mathbb{F}_p^3$ proved from scratch) that $\exists Q$ such that $D(C_p \oplus C_p \oplus C_{pq}) = pq + 2p - 2$ for every prime $p$ and every $q \ge Q$. | Lean / Mathlib `v4.37.0` | Unconditional, 0 `sorry` |
| [`odd-cubes/`](odd-cubes/) | **Odd-order primitive cubes & Kourovka 20.17** — unconditional density bound $|A| \le (2/3+o(1))n$ for odd $n$, sharpness, unconditional upper bound on $\gamma(S_n)$, and $\liminf_{n\text{ odd}} \gamma(S_n)/n = 1/6$ given Eberhard–Mellon Lemma 3.2 (`PrimitiveFourCycleTypes`). | Lean / Mathlib `v4.37.0` | 3 unconditional + 1 explicit Lemma 3.2, 0 `sorry` |
| [`even-cubes/`](even-cubes/) | **Even-order primitive cubes & Kourovka 20.17** — unconditional density bound $|A| \le (2/3+o(1))n$ for even $n$, sharpness, unconditional upper bound on $\gamma(A_n)$, and $\liminf_{n\text{ even}} \gamma(A_n)/n = 1/6$ given Eberhard–Mellon Lemma 3.2 (`PrimitiveFourCycleTypes`). | Lean / Mathlib `v4.37.0` | 3 unconditional + 1 explicit Lemma 3.2, 0 `sorry` |
| [`coprime-thirds/`](coprime-thirds/) | **Coprime sums at orders divisible by two or three** — unconditional exact maximum, full classification of maximizers (without symmetry), and stability (Eberhard–Mellon 1.2 / Remark 5.5), plus exact $\gamma(A_n) = (5n+9)/18$ ($9\mid n, 5\nmid n$) and $\gamma(A_n) = (1-1/q)n/3 + 2$ ($3\parallel n$) given Eberhard–Mellon Lemma 3.2. | Lean / Mathlib `v4.37.0` | 5 unconditional + 2 explicit Lemma 3.2, 0 `sorry` |
| [`uniform-count/`](uniform-count/) | **Uniform kernel sums and the rank-three Davenport constant** — unconditional proof that $D(C_n \oplus C_n \oplus C_{nq}) = nq + 2n - 2 + o(n)$ uniformly over all cofactors $q \ge 1$ (no coprimality restriction), together with the uniform exact-sequence kernel-sum theorem across all extensions and target counts (40 unconditional compared theorems). | Lean / Mathlib `v4.37.0` | Unconditional, 0 `sorry` |
