# Uniform Separation for Runners with a Free Common Shift

Lean 4.37.0 · Mathlib v4.37.0 · MIT · Daniel Dubats

[Paper (TeX source)](https://github.com/manthedan/lonely-runner/blob/4a06bdb1056d24c85fbdabbf45c4e85ec2622be5/paper/uniform-free-shift-separation/manuscript.tex) · [Statement alignment](formalization.yaml)

## Context

Place $k\ge 2$ runners with distinct integer speeds and arbitrary starting points
on a circle of length 1. How large is the largest empty arc guaranteed to
become at some moment? The average gap is $1/k$, and since two runners meet at
some time, a gap larger than average must appear. Write $2a_k/k$ for the
length that is guaranteed whatever the speeds and starting points. A
forest argument gives $a_k\ge1$, guaranteeing a gap of at least $2/k$,
twice the average. The main theorem improves this bound uniformly over
all $k\ge3$ by showing that $a_k\ge1+\tfrac12\cdot10^{-600}$.

In terms of distances this is a lonely runner problem with an additional free
shift. The position of the origin on the circle may be chosen together with the
time. The Lonely Runner Conjecture (Wills 1967, Cusick 1973) has neither a free
shift nor starting points. The shifted version has starting points only. It
holds for three moving runners
([Cslovjecsek, Malikiosis, Naszódi and Schymura](https://arxiv.org/abs/2009.12080))
and for four ([Alcántara, Criado and Santos](https://arxiv.org/abs/2506.13379)).
It fails for 5 to 17 ([Blanco, Criado and Santos](https://arxiv.org/abs/2603.24784))
and for every number from 95 on ([Poliakova](https://arxiv.org/abs/2609.23952)).
The bounds here do not settle either problem. They transfer to the shifted problem
only for speeds clustered far from the origin, through `shifted_lower_bound`.

## Scope and provenance

The source is Daniel Dubats's own AI-assisted, unrefereed preprint, pinned
above at `manthedan/lonely-runner` commit `4a06bdb1`, directory
`paper/uniform-free-shift-separation/`. The author line of that TeX file is
still a placeholder. The preprint awaits independent human peer review. The
Lean development was written with Claude Code and the model claude-opus-5-6,
directed by Daniel Dubats. The automated checks below verify the Lean work. No
independent human review of the statements is recorded, and we make no
independent claim of priority.

This package formalizes the 22 statements listed under Results. They cover
Theorems 1.1 to 1.4, Lemma 2.2 and Proposition 2.3. Not formalized:

* the second, soft proof of $\inf_{k\ge3}a_k>1$ in Section 3, by a limiting line system and an infinite descent. Theorem 1.1 is proved by the argument of Appendix A,
* the table of minima by residue class modulo three and the Fourier comparison at the end of Section 4,
* Lemma 4.2 as stated, with the values $w_3,w_4,w_5$ (equivalently $a_3=\tfrac98$ and $a_4=a_5=\tfrac54$) and the bound $w(V)\ge\tfrac12+\tfrac1{288}$ for five integers not in progression. The library proves the three lower bounds, and of the matching upper bounds only that for $w_4$. None of these is among the compared theorems,
* Remark 4.1, and the statement after Theorem 1.4 that the infimum of $L_1$ is zero without $v_i\ge1$,
* the collision test of Section 4 with its stability argument. Theorem 1.3 has another finite check, described under Proof map.

## Reading the statements

* `Circ` is Mathlib's `UnitAddCircle`, the circle $\mathbb R/\mathbb Z$, and its norm is the distance to the nearest integer. In `freeSep` the pair `p` consists of the shift `p.1` and the time `p.2`. `Gamma`, `GammaRank` and `GammaReal` are $\Gamma$ for a set of integers with $t\in\mathbb R/\mathbb Z$, for a set of integer vectors with $t\in(\mathbb R/\mathbb Z)^r$, and for a tuple of real speeds with $t\in\mathbb R$. Phases are functions on the runners.
* `⨅` and `⨆` are the infimum and supremum of real numbers. In Mathlib an empty real infimum or supremum is zero, as is an infimum unbounded below or a supremum unbounded above. All distances lie in $[0,\tfrac12]$, so for at least one runner this convention is never used. The paper writes minimum and maximum. [CheckStatements.lean](CheckStatements.lean) proves that those in $\Gamma(V)$ and in $L_1$ are attained. It also shows that `aConst k` is a greatest lower bound in the usual sense. Both sides are zero by convention in `sInf_real_eq_sInf_nat` at $k=0$ and in the invariance clause of `six_values` at $P=\varnothing$.
* `V.card = k` with `V` a `Finset` says that the $k$ speeds are distinct. For tuples `Fin k → ℝ` this is `Function.Injective v`.
* `GammaRank` allows $r=0$, where $V$ has at most one element. The paper has $r\ge1$. This does not change the infimum in `isGLB_rank`, since the only new value is $\tfrac12$ for $k=1$, which $r=1$ also gives.
* `shifted_lower_bound` is stated for every nonempty $V$, the paper assumes $k\ge3$. `V.max' hV` and `V.min' hV` are the largest and smallest speed, and time runs over $\mathbb R/\mathbb Z$, which suffices for integer speeds.
* `IsSixAP S` says $S=\{a,a+d,\dots,a+5d\}$ with $d\ne0$. `IsCopy P V` says $V=a+bP$ with integers $a$ and $b\ne0$. The sets $P$ in the list contain 0 and 1, so this is the same as equivalence up to translation and nonzero rational dilation. `offLineValues` uses Mathlib's `Collinear ℝ` for the vectors in $\mathbb R^r$.
* `exists_large_gap` and `joins_forest` take real starting points, which are lifts of the phases, and real times. `gap v α i j t` is the forward distance from $i$ to $j$ in $[0,1)$. `IsNext v α i j t` says that every third runner is strictly further from $i$, so the arc from $i$ to $j$, without its first endpoint, contains no runner but $j$. When the gap is positive no other runner is at $i$ either.
* Lemma 2.2 is stated on the circle of length 1. The window $[z,z+1)$ and the length $b\in(1,2)$ of the paper become $[z,z+1/k)$ and $b/k$. `IsJoin` follows the pair linearly until its distance is $b/k$ and asks that $j$ is then the successor of $i$. The paper excludes finitely many $b$ at which a third runner meets one of the two. Here such a pair is not a join, since `IsNext` is strict. The condition $b<2$ is not needed. `SimpleGraph.fromRel` is the undirected graph of the relation, `IsAcyclic` says that it has no cycle, and subtraction on `ℕ` gives $(n-1)_+$.
* Proposition 2.3 is printed as $W\ge2$ for the largest gap $W$ on the circle of length $k$, and hence $a_k\ge1$. The Lean statements are about $k\,\Gamma(V)$ and $a_k$. The identity $W/2=k\max_{s,t}\min_i\Vert s+\alpha_i+v_it\Vert$ of Section 2.1 is not a separate theorem.

## Results

Write $\Vert x\Vert$ for the distance from $x$ to the nearest integer. For
distinct integers or integer vectors $v_1,\dots,v_k$ let
$\Gamma(V)=\min_\alpha\max_{s,t}\min_i\Vert s+\alpha_i+\langle v_i,t\rangle\Vert$,
and let $a_k$ be the infimum of $k\,\Gamma(V)$ over sets $V$ of $k$ integers.
For real speeds let $L(v;\alpha)=\sup_{t\ge0}\min_i\Vert v_it+\alpha_i\Vert$
and $L_1(v;\alpha)=\max_{0\le t\le1}\min_i\Vert v_it+\alpha_i\Vert$. A string
of digits such as $012345$ denotes the set of its digits. All names are in the
namespace `UniformFreeShift`. Statement numbers refer to the paper.

| Declaration | Paper | Statement |
| --- | --- | --- |
| `uniform_separation` | Theorem 1.1 | $a_k\ge1+\tfrac12\cdot10^{-600}$ for every $k\ge3$. |
| `one_lt_iInf_aConst` | Theorem 1.1, first sentence | $\inf_{k\ge3}a_k>1$. |
| `exists_large_gap` | Theorem 1.1, arc form | For $k\ge3$ distinct integer speeds and all starting points there are a time and a runner $i$ such that the arc from $i$ forward to the next runner is longer than $(2+10^{-600})/k$. |
| `uniform_separation_rank` | Consequence of Theorems 1.1 and 1.2(i) | $k\,\Gamma(V)\ge1+\tfrac12\cdot10^{-600}$ for every set $V\subset\mathbb Z^r$ of $k\ge3$ vectors and every $r$. |
| `uniform_separation_real` | Not printed, from `isGLB_real` | $k\,\Gamma(v)\ge1+\tfrac12\cdot10^{-600}$ for $k\ge3$ distinct real speeds, with the supremum over real time. |
| `isGLB_rank` | Theorem 1.2(i) | For $k\ge1$, $k\,\Gamma(V)\ge a_k$ for every set $V\subset\mathbb Z^r$ of $k$ vectors and every $r$, and $a_k$ is the infimum of these values. |
| `shifted_lower_bound` | Theorem 1.2(ii) | For a nonempty set $V$ of $k$ positive integers with $m=(\min V+\max V)/2$ and $D=\max V-\min V$, and all phases, $k\max_t\min_{v\in V}\Vert\alpha_v+vt\Vert\ge a_k-\frac{kD}{4m}$. |
| `grid_lower` | Theorem 1.2(iii) | $2n\,\Gamma(\{0,1\}\times\{0,\dots,n-1\})\ge1+\frac n{4(n-1)}$ for every $n\ge2$, and $4\,\Gamma(\{0,1\}^2)=\tfrac32$, which is equality at $n=2$. |
| `aConst_six_eq` | Theorem 1.3, integers | $a_6=\tfrac{48}{35}$, and a set $V$ of six integers has $6\,\Gamma(V)=\tfrac{48}{35}$ if and only if it is an arithmetic progression. |
| `six_rank` | Theorem 1.3, vectors | $6\,\Gamma(V)\ge\tfrac{48}{35}$ for every set $V\subset\mathbb Z^r$ of six vectors and every $r$, with equality if and only if $V=\{a,a+d,\dots,a+5d\}$ with $d\ne0$. |
| `six_real` | Theorem 1.3, real numbers | The same bound and equality case for six distinct real speeds, with the supremum over real time. |
| `six_lt_iff` | Theorem 1.3, the list | A set $V$ of six integers has $6\,\Gamma(V)<\tfrac{24}{17}$ if and only if $V=a+bP$ for integers $a$, $b\ne0$ and $P$ one of $012345$, $012456$, $012346$, $012347$. |
| `six_values` | Theorem 1.3, the table and the boundary | These four sets have $6\,\Gamma=\tfrac{48}{35},\tfrac{18}{13},\tfrac75,\tfrac75$, and $012567$ has $6\,\Gamma=\tfrac{24}{17}$. For integers $a$ and $b\ne0$, $\Gamma(a+bP)=\Gamma(P)$ for every finite $P\subset\mathbb Z$. |
| `noncollinear_minima` | Theorem 1.3, last paragraph | Over sets of $k$ integer vectors, of any length, that are not on a line, the minimum of $k\,\Gamma$ is $\tfrac32,\tfrac32,\tfrac{25}{16},\tfrac32$ for $k=3,4,5,6$. Also $6\,\Gamma(\{0,1\}\times\{0,1,2\})=\tfrac32$. |
| `sInf_real_eq_sInf_nat` | Theorem 1.4(i) | For all fixed phases, the infimum of $L(v;\alpha)$ over distinct positive real speeds equals its infimum over distinct positive integer speeds. |
| `isGLB_real` | Not a numbered statement. Analogue of Theorem 1.4(i) | For $k\ge1$, $a_k$ is the infimum of $k\,\Gamma(v)$ over $k$ distinct real speeds, with the supremum over real time. |
| `window_lower_bound` | Theorem 1.4(ii), the bound | $k\,L_1(v;\alpha)\ge\sqrt2-1$ for $k\ge1$, all real $v_i\ge1$, distinct or not, and all phases. |
| `window_sharp_even` | Theorem 1.4(ii), even $k$ | For each even $k>0$ the infimum of $k\,L_1$ over distinct real $v_i\ge1$ and all phases is $\sqrt2-1$. |
| `window_odd_tendsto` | Theorem 1.4(ii), odd $k$ | For $k=2m+1$ these infima tend to $\sqrt2-1$ as $m\to\infty$. |
| `joins_forest` | Lemma 2.2 | For distinct integer speeds and $1<b<k$, the joins with both ends in a window of length $1/k$ form a forest. If the window contains $n$ runners, it contains at most $(n-1)_+$ joins. |
| `baseline` | Proposition 2.3, for one set | $k\,\Gamma(V)\ge1$ for every set $V$ of $k\ge2$ integers, and $k\,\Gamma(V)>1$ if $k\ge3$. The strict form also follows from Theorem 1.1. |
| `baseline_aConst` | Proposition 2.3 and Section 1.1 | $a_2=1$, and $a_k\ge1$ for every $k\ge2$. |

## Reproduce

From this directory with Elan on the path, run

```sh
lake exe cache get
./verify.sh
```

The script checks the source tree, builds both environments, compares elaborated signatures and definition bodies, prints the axioms of each compared theorem and checks those of the whole library, runs the statement audit, exports both environments and runs Nanoda and Lake Comparator. All 22 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Nanoda checked 55,662 declarations. Comparator uses Bubblewrap by default. The local run used `./verify.sh --inadvisably-no-sandbox` because the host denied Bubblewrap loopback setup. Only use this option on trusted local inputs.

## Proof map

[Paper2UniformShift.lean](Paper2UniformShift.lean) imports the proof modules, in the namespace `Paper2`. [Solution.lean](Solution.lean) repeats the definitions of the challenge and deduces each theorem from the library. It adds the passage from circle phases to real phases for $L_1$, the two descriptions of progressions, and the forest form of Lemma 2.2, where the edges of a cycle would be as many as its vertices.

* **Theorem 1.1** follows Appendix A of the paper with the same constants. Suppose all gaps are at most $2+10^{-600}$ times the average at all times. The window inequality with a small gain ([Deficit](Paper2UniformShift/Deficit.lean), [Turnover](Paper2UniformShift/Turnover.lean)) shows that most consecutive pairs stay consecutive while their distance runs through nearly all of $(0,2)$ ([Persistence](Paper2UniformShift/Persistence.lean)). A runner faster than both neighbours is then approached by a still faster one ([Local](Paper2UniformShift/Local.lean)), which leads from a set of fastest runners to many much faster ones ([Step](Paper2UniformShift/Step.lean)). After two steps some runner must pass between two neighbours whose gap hardly changes ([Separation](Paper2UniformShift/Separation.lean)). The library also keeps a weaker bound from an earlier draft, which is not exported.
* **Lemma 2.2 and Proposition 2.3** are in [Forest](Paper2UniformShift/Forest.lean), [Joins](Paper2UniformShift/Joins.lean) and [Baseline](Paper2UniformShift/Baseline.lean). The strict inequality has its own proof in [Geometry](Paper2UniformShift/Geometry.lean).
* **Theorem 1.2** is in [Baseline](Paper2UniformShift/Baseline.lean) and [GridLower](Paper2UniformShift/GridLower.lean).
* **Theorem 1.3, six integers.** As in the paper, the speeds are reduced to residue patterns modulo 17, which are lifted through powers of two. The paper excludes patterns by a collision test. Here each excluded pattern has a decision tree that names a time and an arc containing all six runners. A checker for such trees is proved sound in [Certificate](Paper2UniformShift/Certificate.lean), and the Lean kernel evaluates it on every tree by `decide +kernel`. No compiled code is trusted. Six patterns survive at every modulus. For them, certificates independent of the modulus handle all higher powers of two ([Tail](Paper2UniformShift/Tail.lean)), in place of the stability argument of the paper. The trees in `Data/` were found by a randomised search outside Lean, on which the proof does not depend.
* **Theorem 1.3, sets off a line.** As in the paper, two vectors are made to coincide by a linear form, which leaves at most five integer speeds ([Planar](Paper2UniformShift/Planar.lean), [Noncollinear](Paper2UniformShift/Noncollinear.lean)). The direction is chosen differently. Three, four and five speeds are gathered on a short arc by splitting them into parity classes ([GatherSmall](Paper2UniformShift/GatherSmall.lean), [GatherFive](Paper2UniformShift/GatherFive.lean)), without the margin $\tfrac1{288}$ of Lemma 4.2.
* **Theorem 1.4** is in [Kronecker](Paper2UniformShift/Kronecker.lean), [RealSpeeds](Paper2UniformShift/RealSpeeds.lean), [Window](Paper2UniformShift/Window.lean) and [WindowSharp](Paper2UniformShift/WindowSharp.lean).

## Exact public statements

The following is the verbatim declaration text from [Challenge.lean](Challenge.lean) with proof placeholders omitted.

```lean
namespace UniformFreeShift

/-- The circle `ℝ/ℤ`. Its norm `‖x‖` is the distance from `x` to the nearest
integer. -/
abbrev Circ : Type := UnitAddCircle

/-- The free-shift separation `min_α max_{s,t} min_i ‖s + α_i + φ_i(t)‖` of
runners `i : ι` with motions `φ_i : T → ℝ/ℤ`. The common shift `s` and the
phases `α_i` range over the circle. `⨅` and `⨆` are the infimum and supremum
of real numbers. All values lie in `[0, 1/2]`, so for nonempty `ι` and `T`
these are the true infimum and supremum. -/
def freeSep {ι T : Type*} (φ : ι → T → Circ) : ℝ :=
  ⨅ α : ι → Circ, ⨆ p : Circ × T, ⨅ i, ‖p.1 + α i + φ i p.2‖

/-- `Γ(V)` for a finite set `V` of integers: the runner `v ∈ V` moves by
`v t`, with time `t ∈ ℝ/ℤ`. -/
def Gamma (V : Finset ℤ) : ℝ := freeSep fun (v : V) (t : Circ) => v.1 • t

/-- `Γ(V)` for a finite set `V` of vectors in `ℤ^r`: the runner `v ∈ V` moves
by `⟨v, t⟩ = ∑ j, v j t_j`, with time `t ∈ (ℝ/ℤ)^r`. -/
def GammaRank {r : ℕ} (V : Finset (Fin r → ℤ)) : ℝ :=
  freeSep fun (v : V) (t : Fin r → Circ) => ∑ j, v.1 j • t j

/-- `Γ` for real speeds `v_1, …, v_k`, with the supremum over real time. -/
def GammaReal {k : ℕ} (v : Fin k → ℝ) : ℝ :=
  freeSep fun (i : Fin k) (t : ℝ) => ((v i * t : ℝ) : Circ)

/-- `a_k`, the infimum of `k Γ(V)` over all sets `V` of `k` integers. -/
def aConst (k : ℕ) : ℝ := ⨅ V : {V : Finset ℤ // V.card = k}, (k : ℝ) * Gamma V.1

/-- The forward distance in `[0, 1)` on the circle from runner `i` to runner
`j` at time `t`, when runner `i` is at `α_i + v_i t`. The rescaled distance of
Section 2 of the paper is `k` times this. -/
def gap {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (i j : Fin k) (t : ℝ) : ℝ :=
  Int.fract (α j + v j * t - (α i + v i * t))

/-- Runner `j` is the successor of runner `i` at time `t`: every third runner
is strictly further from `i` in the forward direction. -/
def IsNext {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (i j : Fin k) (t : ℝ) : Prop :=
  i ≠ j ∧ ∀ m, m ≠ i → m ≠ j → gap v α i j t < gap v α i m t

/-- Runner `i` lies in the window `[z, z + 1/k)` at time `t`. This is the
window `[z, z + 1)` of the paper on the circle of length `k`. -/
def InWindow {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (z t : ℝ) (i : Fin k) : Prop :=
  Int.fract (α i + v i * t - z) < 1 / k

/-- `(i, j)` is a join for the length `b` at time `t`. The forward distance
`x` from `i` to `j` satisfies `0 < x < 1/k`, and `j` is the successor of `i`
at the time when this distance, followed linearly from time `t`, equals
`b/k`. -/
def IsJoin {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ) (b t : ℝ) (i j : Fin k) : Prop :=
  0 < gap v α i j t ∧ gap v α i j t < 1 / k ∧
    IsNext v α i j (t + (b / k - gap v α i j t) / (v j - v i))

/-- The six elements of `S` form an arithmetic progression with nonzero
common difference. -/
def IsSixAP {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∃ a d : G, d ≠ 0 ∧ S = {a, a + d, a + 2 • d, a + 3 • d, a + 4 • d, a + 5 • d}

/-- `V` is a copy of `P` up to translation and nonzero dilation by integers. -/
def IsCopy (P V : Finset ℤ) : Prop := ∃ a b : ℤ, b ≠ 0 ∧ V = P.image fun x => a + b * x

/-- The grid `{0, 1} × {0, 1, …, n - 1}` in `ℤ²`. -/
def grid (n : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset ![{0, 1}, Finset.Ico 0 (n : ℤ)]

/-- The values `k Γ(V)` over all sets `V` of `k` integer vectors, of any
length `r`, that do not lie on a line of `ℝ^r`. -/
def offLineValues (k : ℕ) : Set ℝ :=
  {x | ∃ (r : ℕ) (V : Finset (Fin r → ℤ)), V.card = k ∧
    ¬ Collinear ℝ ((fun (u : Fin r → ℤ) (j : Fin r) => (u j : ℝ)) '' (V : Set (Fin r → ℤ))) ∧
    x = k * GammaRank V}

/-- `L(v; α) = sup_{t ≥ 0} min_i ‖v_i t + α_i‖` for real speeds, without the
free shift. -/
def L {k : ℕ} (v : Fin k → ℝ) (α : Fin k → Circ) : ℝ :=
  ⨆ t : Set.Ici (0 : ℝ), ⨅ i, ‖((v i * t : ℝ) : Circ) + α i‖

/-- `L₁(v; α) = max_{0 ≤ t ≤ 1} min_i ‖v_i t + α_i‖`. -/
def L1 {k : ℕ} (v : Fin k → ℝ) (α : Fin k → Circ) : ℝ :=
  ⨆ t : Set.Icc (0 : ℝ) 1, ⨅ i, ‖((v i * t : ℝ) : Circ) + α i‖

/-- The values `k L₁(v; α)` over all distinct real speeds `v_i ≥ 1` and all
phases. -/
def windowValues (k : ℕ) : Set ℝ :=
  {x | ∃ (v : Fin k → ℝ) (α : Fin k → Circ),
    Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧ x = k * L1 v α}

/-- Theorem 1.1, the explicit bound. -/
theorem uniform_separation (k : ℕ) (hk : 3 ≤ k) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ aConst k

/-- Theorem 1.1, first sentence. -/
theorem one_lt_iInf_aConst : 1 < ⨅ k : {k : ℕ // 3 ≤ k}, aConst k

/-- Theorem 1.1 in terms of arcs: at some time the arc from some runner to the
next one is longer than `(2 + 10⁻⁶⁰⁰) / k`. -/
theorem exists_large_gap (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℤ) (hv : Function.Injective v)
    (α : Fin k → ℝ) :
    ∃ i j t, IsNext v α i j t ∧ (2 + (10 : ℝ) ^ (-600 : ℤ)) / k < gap v α i j t

/-- The bound of Theorem 1.1 for integer vectors of any length. -/
theorem uniform_separation_rank (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : 3 ≤ V.card) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ V.card * GammaRank V

/-- The bound of Theorem 1.1 for distinct real speeds and real time. -/
theorem uniform_separation_real (k : ℕ) (hk : 3 ≤ k) (v : Fin k → ℝ)
    (hv : Function.Injective v) :
    1 + 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) ≤ k * GammaReal v

/-- Theorem 1.2 (i): `k Γ(V) ≥ a_k` in every rank, and the infimum is `a_k`. -/
theorem isGLB_rank (k : ℕ) (hk : 1 ≤ k) :
    IsGLB {x : ℝ | ∃ (r : ℕ) (V : Finset (Fin r → ℤ)), V.card = k ∧ x = k * GammaRank V}
      (aConst k)

/-- Theorem 1.2 (ii), with `D = max V - min V` and `m = (min V + max V) / 2`. -/
theorem shifted_lower_bound (V : Finset ℤ) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (α : V → Circ) :
    aConst V.card - V.card * ((V.max' hV : ℝ) - V.min' hV) /
        (4 * (((V.min' hV : ℝ) + V.max' hV) / 2)) ≤
      V.card * ⨆ t : Circ, ⨅ v : V, ‖α v + v.1 • t‖

/-- Theorem 1.2 (iii), with equality at `n = 2`. -/
theorem grid_lower :
    (∀ n : ℕ, 2 ≤ n → 1 + (n : ℝ) / (4 * (n - 1)) ≤ 2 * n * GammaRank (grid n)) ∧
    4 * GammaRank (grid 2) = 3 / 2

/-- Theorem 1.3 for six integers: `a_6 = 48/35`, attained exactly by six-term
arithmetic progressions. -/
theorem aConst_six_eq :
    aConst 6 = 48 / 35 ∧
    ∀ V : Finset ℤ, V.card = 6 → (6 * Gamma V = 48 / 35 ↔ IsSixAP (V : Set ℤ))

/-- Theorem 1.3 for six distinct integer vectors of any length. -/
theorem six_rank (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : V.card = 6) :
    48 / 35 ≤ 6 * GammaRank V ∧
    (6 * GammaRank V = 48 / 35 ↔ IsSixAP (V : Set (Fin r → ℤ)))

/-- Theorem 1.3 for six distinct real speeds and real time. -/
theorem six_real (v : Fin 6 → ℝ) (hv : Function.Injective v) :
    48 / 35 ≤ 6 * GammaReal v ∧
    (6 * GammaReal v = 48 / 35 ↔ IsSixAP (Set.range v))

/-- Theorem 1.3, the complete list of sets of six integers below `24/17`. -/
theorem six_lt_iff (V : Finset ℤ) (hV : V.card = 6) :
    6 * Gamma V < 24 / 17 ↔
      IsCopy {0, 1, 2, 3, 4, 5} V ∨ IsCopy {0, 1, 2, 4, 5, 6} V ∨
      IsCopy {0, 1, 2, 3, 4, 6} V ∨ IsCopy {0, 1, 2, 3, 4, 7} V

/-- Theorem 1.3, the values on the list and at the boundary. The last clause
says that copies have the same value. -/
theorem six_values :
    6 * Gamma {0, 1, 2, 3, 4, 5} = 48 / 35 ∧
    6 * Gamma {0, 1, 2, 4, 5, 6} = 18 / 13 ∧
    6 * Gamma {0, 1, 2, 3, 4, 6} = 7 / 5 ∧
    6 * Gamma {0, 1, 2, 3, 4, 7} = 7 / 5 ∧
    6 * Gamma {0, 1, 2, 5, 6, 7} = 24 / 17 ∧
    ∀ P V : Finset ℤ, IsCopy P V → Gamma V = Gamma P

/-- Theorem 1.3, the minima over sets that are not on a line, and the
`2 × 3` grid. -/
theorem noncollinear_minima :
    IsLeast (offLineValues 3) (3 / 2) ∧
    IsLeast (offLineValues 4) (3 / 2) ∧
    IsLeast (offLineValues 5) (25 / 16) ∧
    IsLeast (offLineValues 6) (3 / 2) ∧
    6 * GammaRank (grid 3) = 3 / 2

/-- Theorem 1.4 (i). -/
theorem sInf_real_eq_sInf_nat (k : ℕ) (α : Fin k → Circ) :
    sInf {x : ℝ | ∃ v : Fin k → ℝ, (∀ i, 0 < v i) ∧ Function.Injective v ∧ x = L v α} =
    sInf {x : ℝ | ∃ w : Fin k → ℕ, (∀ i, 0 < w i) ∧ Function.Injective w ∧
      x = L (fun i => (w i : ℝ)) α}

/-- The analogue of Theorem 1.4 (i) with the free shift: `a_k` is also the
infimum over distinct real speeds. -/
theorem isGLB_real (k : ℕ) (hk : 1 ≤ k) :
    IsGLB {x : ℝ | ∃ v : Fin k → ℝ, Function.Injective v ∧ x = k * GammaReal v}
      (aConst k)

/-- Theorem 1.4 (ii), the bound on the first unit window. The speeds may
repeat. -/
theorem window_lower_bound (k : ℕ) (hk : 1 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, 1 ≤ v i)
    (α : Fin k → Circ) : √2 - 1 ≤ k * L1 v α

/-- Theorem 1.4 (ii), sharpness for each even `k`. -/
theorem window_sharp_even (k : ℕ) (hk : 0 < k) (he : Even k) :
    IsGLB (windowValues k) (√2 - 1)

/-- Theorem 1.4 (ii), the limit along odd `k = 2 m + 1`. -/
theorem window_odd_tendsto :
    Filter.Tendsto (fun m : ℕ => sInf (windowValues (2 * m + 1))) Filter.atTop
      (nhds (√2 - 1))

/-- Lemma 2.2. The joins with both ends in a window form a forest, and a
window with `n` runners contains at most `(n - 1)₊` joins. -/
theorem joins_forest (k : ℕ) (v : Fin k → ℤ) (hv : Function.Injective v) (α : Fin k → ℝ)
    (b t z : ℝ) (hb : 1 < b) (hbk : b < k) :
    (SimpleGraph.fromRel fun i j =>
      InWindow v α z t i ∧ InWindow v α z t j ∧ IsJoin v α b t i j).IsAcyclic ∧
    {e : Fin k × Fin k | InWindow v α z t e.1 ∧ InWindow v α z t e.2 ∧
      IsJoin v α b t e.1 e.2}.ncard ≤ {i | InWindow v α z t i}.ncard - 1

/-- Proposition 2.3 for one set of speeds, and its strict form for `k ≥ 3`. -/
theorem baseline (V : Finset ℤ) (hV : 2 ≤ V.card) :
    1 ≤ V.card * Gamma V ∧ (3 ≤ V.card → 1 < V.card * Gamma V)

/-- Proposition 2.3 for the constants, and the value at `k = 2`. -/
theorem baseline_aConst : aConst 2 = 1 ∧ ∀ k : ℕ, 2 ≤ k → 1 ≤ aConst k

end UniformFreeShift
```

## License and provenance

The [MIT license](LICENSE) covers this package’s code, build configuration
and documentation, including this README. The separately hosted paper is
outside this grant.
