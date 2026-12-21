# Half-Integer Shifts and Collision Defects in the Shifted Lonely Runner Conjecture

Lean 4.37.0 · Mathlib v4.37.0 · MIT · Daniel Dubats

[Paper](https://github.com/manthedan/lonely-runner/blob/f0b26af777c6ecf874c8c5b620e8175220c8ca49/paper/defect-shifts/paper.md) · [TeX source](https://github.com/manthedan/lonely-runner/blob/f0b26af777c6ecf874c8c5b620e8175220c8ca49/paper/defect-shifts/paper.tex) · [Statement alignment](formalization.yaml)

## Context

For $k$ distinct positive integer speeds, the Lonely Runner Conjecture
(Wills 1967, Cusick 1973) asks whether, starting together at the origin,
all runners are simultaneously at least $1/(k+1)$ from it at some time.
[Tao (2018)](https://arxiv.org/abs/1701.02048) improved the elementary
$1/(2k)$ bound for large $k$. [Perarnau and Serra](https://arxiv.org/abs/2409.20160v3)
survey the classical problem and its connections to Diophantine approximation.

The shifted version asks for the same guarantee with arbitrary starting
positions. Counting only moving runners, it holds through $k=4$
([Alcántara, Criado and Santos](https://arxiv.org/abs/2506.13379)).
[Blanco, Criado and Santos](https://arxiv.org/abs/2603.24784v4) give
counterexamples starting at $k=5$. [Poliakova](https://arxiv.org/abs/2609.23952v1)
writes the worst possible clearance as $1/(k+1+E_k)$ and proves
$\lfloor k/287\rfloor\le E_k\le k-1$. Thus the excess in the denominator
grows linearly.

Which restrictions preserve the classical bound? Half-integer starts are
the circle’s 2-torsion, precisely the starts fixed by negation. They preserve
reflection symmetry about time zero, yet even six speeds can violate the
bound. A second test is to move just one or two runners away from a common
collision. The One-Defect Fold controls a single displacement using two
half-integer endpoints. Two displacements can beat all four adjacent corners.
For infinitely many speed sets, complete nonzero residues restore the bound
in the ranges below. These results leave the general zero-start conjecture open.

## Scope and provenance

The source is Daniel Dubats’s own AI-assisted, unrefereed preprint,
version 2 (21 December 2026), pinned above at `manthedan/lonely-runner`
commit `f0b26af7`, directory `paper/defect-shifts/`. It awaits independent
human peer review. Daniel Dubats directed the formalization and rational
arc certificate generation with OpenAI Codex and GPT models and an
independent statement and editorial pre-audit with Anthropic Claude models.
The automated checks below verify the Lean work. We make no independent
claim of priority.

This package formalizes the 16 statements listed under Results. Not formalized: Theorem A(i) and (iii), the censuses (Theorems 2.8 and 5.8), the gauge lemma and the notion of collision defect (Definition 1.1, Lemma 2.2), Example 3.4, Proposition 3.7 and Theorem 3.8(a),(b), Examples 4.3 and Proposition 4.5, the contact decision procedure (Lemmas 5.3 and 5.5, Theorem 5.6), the defect ledger and Section 6. Corollary 3.6 is formalized only for the first of its five sets.

## Reading the statements

* A start is a function `ℕ → ℝ` evaluated at the speeds, so it is a real lift of the paper's start in $\mathbb T^k$, and its values off `V` are irrelevant. `distZ x = |x - round x|` is the distance to the nearest integer, whichever way `round` breaks ties. In the reflection row take $α_v=-a(v)$ to keep the same center $s$. The code uses positions `v * t - a v` where the paper uses $v t + \alpha_v$. Since $\|{-x}\|=\|x\|$, replacing $t$ by $-t$ gives $L(V;-\alpha)=L(V;\alpha)$, so every statement about maxima reads the same in both conventions.
* `Good V a r t` says that every runner is at distance at least `r` at time `t`. In `half_shift_reflection_iff`, equality of these predicates at `s - t` and `s + t` for all `r` says that the minimum distance takes the same value at the two times. For `V = ∅` both sides of that theorem hold trivially. `Exact V a r` says that at every time some runner is within `r` and that at some time all runners are at distance at least `r`. For nonempty `V` this is $L(V;\alpha)=r$. It is false for `V = ∅`.
* In `centers`, the function gives time offsets on the circle: the runner of speed `v` passes the origin at time `a v`. The offset for a real displacement is the displacement divided by the speed, as displayed in `collision_bound`. `effective` uses Mathlib's `∑ᶠ`, which is 0 when infinitely many terms are nonzero. `slow` uses `sInf` on `ℕ`, which is 0 on the empty set. `cyclic_compression` uses `Set.ncard`, which is 0 on an infinite set. Under the hypothesis that all speeds are positive, `centers` is finite, each of its points has a runner at the origin, and none of these conventions is used. `halfLevel` uses real `sInf`, which is 0 on the empty set. For nonempty `V` the set of exact values is nonempty and bounded below by 0, and `fold_half_level` assumes `u ∈ V`.
* The parity dictionary uses twice the projected distance. Membership in the half-shift set corresponds to an even coordinate. The residue statements take an integer modulus `q` with `V.card + 1 = q`. The hypothesis `0 < (v:ℤ) % q` says that the speed is nonzero modulo `q`, since `%` on `ℤ` is the nonnegative remainder for positive `q`. `Set.InjOn` says that the residues are pairwise distinct. `6 ≤ q` is `k ≥ 5`. `7 ≤ q` with `q % 2 = 1` is `k ≥ 6` even, which is the meaning of `even` in the theorem name. Both theorems are Theorem 5.1 for the starts `a e_u` and `a e_u + b e_w`. Collision defect and the gauge reduction of Lemma 2.2(b), which turn these into Theorem D for all starts of defect at most 1 or 2, are not formalized.
* The four corners in `two_defect_beats_half` vary only speeds 1 and 3. The separate `other_half_smaller` declaration records why a comparison against every half start would be false.

## Results

Write $\Vert x\Vert$ for the distance from $x$ to the nearest integer and
$L(V;\alpha)=\max_t\min_{v\in V}\Vert vt+\alpha_v\Vert$ for a nonempty finite set $V$ of
positive integer speeds and a real start $\alpha$. $\beta_B$ is the start with
$\tfrac12$ on $B$ and $0$ elsewhere, $e_u$ is the unit vector of the runner
of speed $u$, and $k=|V|$. All names are in the namespace `DefectShifts`.
Statement numbers refer to the paper. In the fold statements $u\in V$,
$a$ and $r$ are real. In all statements $B$ is any finite set of natural numbers unless
restricted explicitly. Only $B\cap V$ matters. A lower bound on $L$ means
there exists a real time attaining at least that clearance. At each distinct
time $x$ modulo one when some runner hits the origin, let $m(x)$ be the
least speed hitting it. The collision count $k_{\mathrm{eff}}$ sums
$1/m(x)$ over these times.

| Declaration | Paper | Statement |
| --- | --- | --- |
| `half_shift_six_exact` | Theorem A(ii), Theorem 2.7 | $L(\{1,2,3,4,6,9\};\beta_{\{2,3,4,6\}})=\tfrac3{22}$, and $\tfrac3{22}<\tfrac17$. |
| `two_defect_beats_half` | Theorem B (last sentence), Theorem 3.8(c) | On $\{1,2,3,5\}$ the start $\tfrac1{12}(e_1+e_3)$ has $L=\tfrac{17}{72}$. The starts $xe_1+ye_3$ with $(x,y)=(0,0),(0,\tfrac12),(\tfrac12,0),(\tfrac12,\tfrac12)$ have $L=\tfrac14,\tfrac13,\tfrac27,\tfrac14$. The value $17/72$ is below all four. |
| `other_half_smaller` | Not in the paper | $L(\{1,2,3,5\};\beta_{\{2,3\}})=\tfrac3{14}<\tfrac{17}{72}$. So $\tfrac{17}{72}$ is not below every half-integer value, the preceding theorem compares just four corners. |
| `one_defect_fold` | Theorem 3.3, first inequality | If at some time every runner is at distance at least $r$ under $\beta_B$, then at some time every runner is at distance at least $\min(r,\tfrac12-\Vert a\Vert)$ under $\beta_B+ae_u$. With $r=L(V;\beta_B)$ this is $L(V;\beta_B+ae_u)\ge\min(L(V;\beta_B),\tfrac12-\Vert a\Vert)$. |
| `fold_quarter` | Consequence of Corollary 3.5(a) | If every half-integer start $\beta_B$, $B\subseteq V$, has $L(V;\beta_B)\ge r$, then $L(V;ae_u)\ge\min(r,\tfrac14)$. Corollary 3.5(a) needs the bound only at $0$ and $\tfrac12e_u$. This form assumes more. |
| `consecutive_defect_sharp` | Theorem 5.1, last sentence | $L(\{1,\dots,k\};0)=1/(k+1)$ for every $k\ge1$. This is the classical extremal example at the zero start. |
| `residue_survival_one_defect` | Theorem 5.1(i) | Let $q=k+1\ge6$ and let the speeds be nonzero and pairwise incongruent modulo $q$. Then $L(V;ae_u)\ge1/q$ for every $u\in V$ and real $a$. |
| `residue_survival_two_defect_even` | Theorem 5.1(ii) | Let $q=k+1\ge7$ be odd, so $k\ge6$ is even, with all speeds nonzero and pairwise incongruent modulo $q$. Then $L(V;ae_u+be_w)\ge1/q$ for all $u\ne w$ in $V$ and real $a,b$. |
| `half_shift_reflection_iff` | Proposition 2.9 | For nonempty $V$, any real start $\alpha$ and real time $s$, the function $t\mapsto\min_v\Vert vt+\alpha_v\Vert$ is symmetric about $s$ if and only if $2(\alpha_v+vs)\in\mathbb Z$ for every $v\in V$. For empty $V$ the superlevel equivalence and integrality both hold vacuously. At $s=0$ this is $2\alpha\in\mathbb Z^k$. |
| `half_coset_dictionary` | Proposition 2.3, second formula | For nonempty $V$ and real $d$, $L(V;\beta_B)\ge(1-d)/2$ if and only if some integer vector $n$, with $n_v$ even for $v\in B$ and odd for $v\in V\setminus B$, has $\lvert vn_u-un_v\rvert\le d(u+v)$ for all $u,v\in V$. |
| `cyclic_compression` | Lemma 4.2, distinct orders | With $H_v=\tfrac1v\mathbb Z/\mathbb Z\subset\mathbb R/\mathbb Z$ and arbitrary $x_v\in\mathbb R/\mathbb Z$, $\lvert\bigcup_{v\in V}H_v\rvert\le\lvert\bigcup_{v\in V}(x_v+H_v)\rvert$. |
| `collision_count_minimality` | Theorem C, Theorem 4.4 | $k_{\mathrm{eff}}(V;0)\le k_{\mathrm{eff}}(V;\alpha)$ for arbitrary circle offsets $x_v$, with $\alpha_v=-v x_v$. |
| `collision_bound` | Theorem C, Lemma 4.1(a) | For nonempty $V$ and every real start, the maximum $L(V;\alpha)$ exists and $L(V;\alpha)\ge1/(2k_{\mathrm{eff}}(V;\alpha))$. |
| `fold_envelope` | Theorem B, Theorem 3.3 | With $r=L(V;\beta_B)$, $s=L(V;\beta_B+\tfrac12e_u)$ and $w=L(V;\beta_B+ae_u)$: $w\ge\max(\min(r,\tfrac12-\Vert a\Vert),\min(s,\Vert a\Vert))\ge\min(\tfrac14,r,s)$. The three maxima exist. |
| `fold_half_level` | Consequence of Corollary 3.5(a) | $L(V;ae_u)\ge\min(L_{\mathrm{half}}(V),\tfrac14)$, where $L_{\mathrm{half}}(V)=\min_{B\subseteq V}L(V;\beta_B)$. |
| `coordinate_minima` | Theorem 2.7 and Corollary 3.6 for $V_0=\{1,2,3,4,6,9\}$ | $L(V_0;0)=\tfrac15$. For every $u\in V_0$ and real $a$, $L(V_0;ae_u)\ge\tfrac15$ and $L(V_0;\beta_{\{2,3,4,6\}}+ae_u)\ge\tfrac3{22}$. The other four sets of Table 3 are not formalized. |

The theorems for a general $V$ assume that all speeds are positive,
through the hypothesis `hp` or `_hp` or, in the two residue theorems, through the
nonzero residues. `half_coset_dictionary` and `collision_bound` also assume
$V\ne\emptyset$. The proofs of `one_defect_fold` and of the two residue
theorems do not use the hypotheses named `_hp` and `_card`. They are kept
so that the statements match the paper. The residue proofs also work for incomplete sets of distinct nonzero residues.

## Reproduce

From this directory with Elan on the path, run

```sh
lake exe cache get
./verify.sh
```

The script checks the source tree, builds both environments, compares elaborated signatures and definition bodies, prints the axioms of each compared theorem, runs the statement audit, exports both environments and runs Nanoda and Lake Comparator. All 16 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Comparator uses Bubblewrap by default. The local export replay used `./verify.sh --inadvisably-no-sandbox` because the host denied Bubblewrap loopback setup. Only use this option on trusted local inputs.

## Proof map

[DefectShifts.lean](DefectShifts.lean) imports the proof modules. [Basic.lean](DefectShifts/Basic.lean) contains the rational arc certificates and pointwise distance estimates. [Reflection.lean](DefectShifts/Reflection.lean) uses a primitive lift and a local slope argument. [Grid.lean](DefectShifts/Grid.lean) treats the residue cases by testing a finite set of times. [Collision.lean](DefectShifts/Collision.lean) translates fibers and sums the weighted layers. [Measure.lean](DefectShifts/Measure.lean) handles compactness, the covering estimate and the coordinate certificates. [Solution.lean](Solution.lean) proves the coset dictionary directly from floors and an interval intersection, derives `consecutive_defect_sharp` from Mathlib's Dirichlet approximation lemma, splits `fold_quarter` at $\|a\|=\tfrac14$, and for two displaced runners tests the times $r/q$ with $r\in\{\pm1,\pm2,\pm4\}$ and then $r=3$ in the case where both displaced speeds are $q/3$ and $2q/3$ modulo $q$. Measure.lean also defines `slide` and `halfLevel` and proves the second fold bound.

## Exact public statements

The following is the verbatim declaration text from [Challenge.lean](Challenge.lean) with proof placeholders omitted.

```lean
namespace DefectShifts

/-- Distance from `x` to the nearest integer, written `‖x‖` in the paper.
The value does not depend on how `round` breaks ties. -/
def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

/-- At time `t` every runner of `V` is at distance at least `r` from the
origin. The runner of speed `v` is at position `v * t - a v`, so `a v` is
the negative of its start in the paper's convention `v t + α_v`. Only the
values of `a` on `V` matter. -/
def Good (V : Finset ℕ) (a : ℕ → ℝ) (r t : ℝ) : Prop :=
  ∀ v ∈ V, r ≤ distZ (v * t - a v)

/-- `r` is the maximum over real times of the least distance: at every
time some runner is within `r`, and at some time all runners are at
distance at least `r`. For nonempty `V` this says `L(V; a) = r` in the
paper's notation, since reversing time gives `L(V; -a) = L(V; a)`. It is
false for every `r` when `V` is empty. -/
def Exact (V : Finset ℕ) (a : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ t : ℝ, ∃ v ∈ V, distZ (v * t - a v) ≤ r) ∧ ∃ t, Good V a r t

/-- The half-integer start `β_B`: runners in `B` start at `1/2`, all
other runners at `0`. -/
def half (B : Finset ℕ) (v : ℕ) : ℝ := if v ∈ B then 1/2 else 0

/-- The start `a e_u + b e_w`: runner `u` starts at `a`, runner `w` at
`b`, all others at `0`. If `u = w` the value there is `a`. -/
def pair (u w : ℕ) (a b : ℝ) (v : ℕ) : ℝ :=
  if v = u then a else if v = w then b else 0

/-- The times on the circle `ℝ/ℤ` at which some runner of `V` is at the
origin, when the runner of speed `v` passes the origin at time `a v`. It
is the union over `v ∈ V` of the cosets `a v + (1/v)ℤ/ℤ`, the set `𝒞(α)`
of the paper for `α_v = -(v • a v)`. It is finite when every speed is
positive and is the whole circle when `0 ∈ V`. -/
def centers (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) : Set (AddCircle (1:ℝ)) :=
  {x | ∃ v ∈ V, v • (x-a v) = 0}

/-- The least speed of a runner of `V` at the origin at time `x`, written
`m(x)` in the paper. By the convention for `sInf` on `ℕ` it is `0` when
no runner is at the origin at `x`. It is used only for `x ∈ centers V a`. -/
def slow (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) (x : AddCircle (1:ℝ)) : ℕ :=
  sInf {v : ℕ | v ∈ V ∧ v • (x-a v) = 0}

/-- The zero-scale collision count `k_eff`, the sum of `1 / m(x)` over
`x ∈ centers V a`. `∑ᶠ` is Mathlib's `finsum`, which is `0` when
infinitely many terms are nonzero. When every speed is positive the index
set is finite and this is the ordinary finite sum. -/
def effective (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) : ℝ :=
  ∑ᶠ x : ↥(centers V a), 1/(slow V a x : ℝ)

/-- The start `β_B + a e_u`. When `u ∈ B` and `a = 1/2` the value at `u`
is `1`, which is the start `0` modulo one. -/
def slide (B : Finset ℕ) (u : ℕ) (a : ℝ) (v : ℕ) : ℝ :=
  half B v + if v = u then a else 0

/-- `L_half(V)`, the least of the values `L(V; β_B)` over `B ⊆ V`,
defined as the infimum of the set of exact values. For nonempty `V` that
set is nonempty, finite and bounded below by `0`, so the infimum is a
minimum. Real `sInf` of the empty set is `0`, which occurs for `V = ∅`. -/
def halfLevel (V : Finset ℕ) : ℝ :=
  sInf {r : ℝ | ∃ B ⊆ V, Exact V (half B) r}

theorem half_shift_six_exact :
    Exact {1,2,3,4,6,9} (half {2,3,4,6}) (3/22) ∧ (3:ℝ)/22 < 1/7

theorem two_defect_beats_half :
    Exact {1,2,3,5} (pair 1 3 (1/12) (1/12)) (17/72) ∧
    Exact {1,2,3,5} (pair 1 3 0 0) (1/4) ∧
    Exact {1,2,3,5} (pair 1 3 0 (1/2)) (1/3) ∧
    Exact {1,2,3,5} (pair 1 3 (1/2) 0) (2/7) ∧
    Exact {1,2,3,5} (pair 1 3 (1/2) (1/2)) (1/4) ∧
    (17:ℝ)/72 < min (1/4) (min (1/3) (2/7))

theorem other_half_smaller :
    Exact {1,2,3,5} (half {2,3}) (3/14) ∧ (3:ℝ)/14 < 17/72

theorem one_defect_fold (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (_hp : ∀ v ∈ V, 0 < v) (a r t : ℝ) (h : Good V (half B) r t) :
    ∃ s, Good V (fun v => half B v + if v = u then a else 0)
      (min r (1/2 - distZ a)) s

theorem fold_quarter (V : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a r : ℝ)
    (h : ∀ B ⊆ V, ∃ t, Good V (half B) r t) :
    ∃ s, Good V (fun v => if v = u then a else 0) (min r (1/4)) s

theorem consecutive_defect_sharp (k : ℕ) (hk : 0 < k) :
    Exact (Finset.Icc 1 k) (fun _ => 0) (1/((k:ℝ)+1))

theorem residue_survival_one_defect (V : Finset ℕ) (q : ℤ) (p : 6 ≤ q)
    (_card : (V.card : ℤ) + 1 = q) (nz : ∀ v ∈ V, 0 < (v:ℤ)%q)
    (inj : Set.InjOn (fun v : ℕ => (v:ℤ)%q) ↑V)
    (u : ℕ) (hu : u ∈ V) (a : ℝ) :
    ∃ t, Good V (fun v => if v = u then a else 0) (1/(q:ℝ)) t

theorem residue_survival_two_defect_even (V : Finset ℕ) (q : ℤ) (p : 7 ≤ q)
    (o : q%2 = 1) (_card : (V.card : ℤ) + 1 = q) (nz : ∀ v ∈ V, 0 < (v:ℤ)%q)
    (inj : Set.InjOn (fun v : ℕ => (v:ℤ)%q) ↑V)
    (u w : ℕ) (hu : u ∈ V) (hw : w ∈ V) (ne : u ≠ w) (a b : ℝ) :
    ∃ t, Good V (pair u w a b) (1/(q:ℝ)) t

theorem half_shift_reflection_iff (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → ℝ)
    (s : ℝ) :
    (∀ t r : ℝ, Good V a r (s-t) ↔ Good V a r (s+t)) ↔
      ∀ v ∈ V, ∃ n : ℤ, 2*(a v - v*s) = n

theorem half_coset_dictionary (V B : Finset ℕ) (ne : V.Nonempty)
    (hp : ∀ v ∈ V, 0 < v) (d : ℝ) :
    (∃ t, Good V (half B) ((1-d)/2) t) ↔
    ∃ n : ℕ → ℤ, (∀ v ∈ V, n v % 2 = if v ∈ B then 0 else 1) ∧
      ∀ u ∈ V, ∀ v ∈ V, |(v:ℝ)*n u - u*n v| ≤ d*(u+v)

theorem cyclic_compression (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → AddCircle (1:ℝ)) :
    (centers V 0).ncard ≤ (centers V a).ncard

theorem collision_count_minimality (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → AddCircle (1:ℝ)) :
    effective V 0 ≤ effective V a

theorem collision_bound (V : Finset ℕ) (ne : V.Nonempty) (hp : ∀ v ∈ V, 0 < v)
    (a : ℕ → ℝ) :
    ∃ r : ℝ, Exact V a r ∧
      1/(2 * effective V (fun v => ((a v/v:ℝ):AddCircle (1:ℝ)))) ≤ r

theorem fold_envelope (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a : ℝ) :
    ∃ r s w : ℝ, Exact V (half B) r ∧ Exact V (slide B u (1/2)) s ∧
      Exact V (slide B u a) w ∧
      max (min r (1/2-distZ a)) (min s (distZ a)) ≤ w ∧
      min (1/4) (min r s) ≤ max (min r (1/2-distZ a)) (min s (distZ a))

theorem fold_half_level (V : Finset ℕ) (u : ℕ) (hu : u ∈ V)
    (hp : ∀ v ∈ V, 0 < v) (a : ℝ) :
    ∃ t, Good V (fun v => if v = u then a else 0) (min (halfLevel V) (1/4)) t

theorem coordinate_minima (u : ℕ) (hu : u ∈ ({1,2,3,4,6,9} : Finset ℕ)) (a : ℝ) :
    Exact {1,2,3,4,6,9} (half ∅) (1/5) ∧
    (∃ t, Good {1,2,3,4,6,9} (slide ∅ u a) (1/5) t) ∧
    (∃ t, Good {1,2,3,4,6,9} (slide {2,3,4,6} u a) (3/22) t)

end DefectShifts
```

## License and provenance

The [MIT license](LICENSE) covers this package’s code, build configuration
and documentation, including this README. The separately hosted paper is
outside this grant.
