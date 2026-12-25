# First Lonely Times, Exact Small Cases and Dispersion

Lean 4.37.0 · Mathlib v4.37.0 · MIT · Daniel Dubats

[Paper (TeX source)](https://github.com/manthedan/lonely-runner/blob/97b19ce0babaa2b4cefb0480211c2a9e0ab7a55b/paper/rifford-first-arrival/manuscript.tex) · [Statement alignment](formalization.yaml)

## Context

Runners with distinct positive speeds $v_1<\dots<v_k$ start together on a
circle of length 1. The Lonely Runner Conjecture (Wills 1967, Cusick 1973) says
that at some time all of them are at distance at least $1/(k+1)$ from the
start. How long must one wait for the first such time? Let $\tau(v)$ be this
time in laps of the slowest runner, and let $S_k$ be the supremum of $\tau(v)$
over all $k$ speeds. Rifford studied how many laps suffice and conjectured that
$S_k$ is finite for every $k$
([Rifford 2022](https://arxiv.org/abs/2111.13688), see also the survey of
[Perarnau and Serra](https://arxiv.org/abs/2409.20160)). He proved that one lap
suffices for $k\le4$ and two laps for $k=5$.

This package proves the exact values

$$S_1=\tfrac12,\quad S_2=\tfrac23,\quad S_3=\tfrac34,\quad S_4=\tfrac{31}{45},\quad S_5=\tfrac{95}{66}.$$

For five speeds it also determines the supremum of $\tau(v)$ for every ratio
$v_5/v_1$ that allows an arrival after $\tfrac56$ of a lap. For general $k$ it
shows that a late arrival forces more than half of the speeds into one window
of polynomially bounded ratio, and it computes the supremum exactly when all
but a few speeds are slow. It does not prove that $S_k$ is finite for any
$k\ge6$, and it does not settle the Lonely Runner Conjecture for any $k$ that
was open.

## Scope and provenance

The source is Daniel Dubats's own AI-assisted, unrefereed preprint, pinned
above at `manthedan/lonely-runner` commit `97b19ce0`, directory
`paper/rifford-first-arrival/`. The manuscript discloses AI assistance with
research and drafting and awaits independent human review. The Lean
development was written with Claude Code and the model claude-opus-5-6,
directed by Daniel Dubats. The automated checks below verify the Lean work. No
independent human review of the statements is recorded, and we make no
independent claim of priority. The family of eight speeds in `bonfioli_family`
and the argument for `merging` are due to V. Bonfioli
([doi:10.5281/zenodo.24953580](https://doi.org/10.5281/zenodo.24953580)), as the
paper says.

This package formalizes the 22 statements listed under Results. They include
all of Theorem 1.1. Not formalized:

* the upper bound $S_6\le\tfrac{55}{42}$ in Theorem 1.2 and that this value is not attained. Only $S_6\ge\tfrac{55}{42}$ is proved here, so the equality $S_6=\tfrac{55}{42}$ is not,
* the range (1.4) of $v_6/v_1$ for late vectors of six speeds,
* the bound $\tau(v)\le\tfrac{26433}{17672}$ for seven speeds with $v_7/v_1\le32$ in Theorem 1.3. Only the lower bound is proved,
* the lemmas and propositions of Sections 3 and 5 that belong to the searches for six and seven speeds,
* what the paper draws from these results, namely $S_5>S_6<S_7$ and $\tau(v)\le\tfrac{223}{168}$ for $v_7\ge28^6v_1$.

The library also proves results that are not among the compared theorems.
These are the lemmas of Section 2 on chains, ratio bounds and components, Lemmas
4.1 and 4.7, Propositions 4.9 and 4.11, the rows $k=8,10,11,12,14,16$ of the
table in Section 6, the explicit families for $k=2,\dots,7$, and the consequences
stated after Theorem 4.8.

## Reading the statements

* `IsGood v t` says that $t>0$ is a good time. The norm on Mathlib's `UnitAddCircle`, the circle $\mathbb R/\mathbb Z$, is the distance to the nearest integer. Runners are numbered from 0, so `v 0` is $v_1$ and `v 4` is $v_5$. `NeZero k` says $k\ge1$.
* `tau v`, `S k` and `P k` take values in `EReal`, the extended real numbers. `tau v` is `⊤` if $v$ has no good time. The coercions `((x : ℝ) : EReal)` only embed real numbers. By `tau_eq_min`, `tau v` is a minimum whenever there is a good time.
* `IsSpeeds v` says that the speeds are positive and increasing, hence distinct. Integer speeds are tuples `Fin k → ℕ`, and `SInt` and `PInt` are the suprema over them.
* A vector of five speeds is late if $\tau(v)>\tfrac56$. `Phi` is the function $\Phi$ of (1.3). The printed cases overlap at $\tfrac{725}{133}$, $\tfrac{7163}{1309}$ and $\tfrac{89167}{14399}$, where the two formulas agree. [CheckStatements.lean](CheckStatements.lean) proves every printed line on its printed range. `five_profile` is stated for $\tau$ and $\Phi/6$, the paper has $6\tau$ and $\Phi$.
* `train D v` is the set of all $s$ in the intervals (2.1). The time variable is $s=Dt$ with $D=k+1$. The second part of `five_second_ratio` is the first one for $v_1=1$, by (2.2).
* `IsProgression v` constrains only $v_2,\dots,v_k$. The bound $P_k>\tfrac k{2(k+1)}$ holds for all $k\ge1$. The limits in `ap_supremum` run over $k=n+1$ with $n\to\infty$.
* In `dispersion` the parameters $\delta,\eta,H,R,\Theta$ are variables with their definitions (1.6) as hypotheses. The paper has $m\ge1$, and Lean also allows $m=0$. In `early_of_dispersed` the constant $C$ depends only on $c$, since it is chosen before $k$ and $v$. The paper assumes $k\ge1/c$, which is not needed.
* In `individual_train_barrier`, `J δ g y` is $J_\delta(g;y)$ of (1.7). A probability density on $[0,1]$ is a function that is nonnegative and integrable there with integral 1. Powers with real exponents are Mathlib's `Real.rpow` with a nonnegative base.
* In `outliers` the index `j` satisfies $j+1=k-m$. Numbering starts at 0, so `v j` is $v_{k-m}$. The first supremum runs over real speeds, the second over integer speeds.
* In `shifted_concentration`, `⌈x⌉₊` is the ceiling as a natural number. The paper has $M\ge1$. For $M=0$ the window condition fails at $b=1$, since $v_1=1$ lies in that window.
* `merging` has $k=n+1$, so `v (Fin.last n)` is $v_k$ and `S n` is $S_{k-1}$. The paper assumes $S_{k-1}<\infty$. Otherwise the right side is `⊤`.

## Results

Write $\Vert x\Vert$ for the distance from $x$ to the nearest integer and
$\delta=1/(k+1)$. A time $t>0$ is good for $v$ if $\Vert v_it\Vert\ge\delta$ for
all $i$, and $\tau(v)$ is $v_1$ times the infimum of the good times. All names are
in the namespace `RiffordFirstArrival`. Statement numbers refer to the paper.

| Declaration | Paper | Statement |
| --- | --- | --- |
| `tau_eq_min` | Section 1.1, after (1.1) | If $v$ has a good time, it has a first one $t$, and $\tau(v)=v_1t$. Otherwise $\tau(v)=\infty$. |
| `S_one` | Section 1.2 | $S_1=\tfrac12$ over real and over integer speeds, and $\tau(v)=\tfrac12$ for every single speed. |
| `S_two` | Section 1.2 | $S_2=\tfrac23$ over real and over integer speeds, and $\tau(v)<\tfrac23$ for all $v$. |
| `S_three` | Section 1.2 | $S_3=\tfrac34$ over real and over integer speeds, and $\tau(v)<\tfrac34$ for all $v$. |
| `S_four` | Section 1.2 | $S_4=\tfrac{31}{45}$ over real and over integer speeds, and $\tau(v)<\tfrac{31}{45}$ for all $v$. |
| `S_five` | Theorem 1.1 | $S_5=\tfrac{95}{66}$ over real and over integer speeds, and $\tau(v)<\tfrac{95}{66}$ for all $v$. |
| `five_late_iff` | Theorem 1.1, (1.2) | Five speeds with $\tau(v)>\tfrac56$ and $v_5/v_1=\rho$ exist if and only if $5<\rho<\tfrac{1235}{187}$. |
| `five_profile` | Theorem 1.1, (1.3) | For each such $\rho$ the supremum of $\tau(v)$ over all $v$ with $v_5/v_1=\rho$ is $\Phi(\rho)/6$. It is attained if and only if $\rho\ge\tfrac{89167}{14399}$. |
| `five_second_ratio` | Proposition 3.1 | Five speeds with $\tau(v)>\tfrac56$ have $v_2/v_1<\tfrac{17}5$. The trains of $\tfrac{17}5\le a<b<c<e$ do not cover $[1,5]$. |
| `S_six_ge` | Theorem 1.2, lower bound only | $S_6\ge\tfrac{55}{42}$, already over integer speeds. |
| `S_seven_ge` | Theorem 1.3, lower bounds only | $S_7\ge\tfrac{26433}{17672}$, already over integer speeds with $v_7/v_1\le32$. |
| `S_nine_ge` | Section 6, table, $k=9$ | The nine speeds in the table have $\tau(v)=\tfrac{5050}{3077}$, so $S_9\ge\tfrac{5050}{3077}$, already over integer speeds. |
| `bonfioli_family` | Section 6 | Bonfioli's eight speeds have $\tau(v)>\tfrac89$ for every $j\ge1$, while $v_8/v_1\to\infty$. For $j=1$, $\tau(v)=\tfrac{328000}{289251}$. |
| `ap_barrier` | Theorem 1.4, (1.5) | If $k\ge10$ and $v_2,\dots,v_k$ is an arithmetic progression, then $\tau(v)\le\min\{\tfrac k{k+1},\tfrac12+\tfrac5k\}$. |
| `ap_supremum` | Theorem 1.4 | The supremum $P_k$ of $\tau$ over this class exceeds $\tfrac k{2(k+1)}$ for every $k\ge1$ and tends to $\tfrac12$, for real and for integer speeds. |
| `dispersion` | Theorem 1.5 | Let $k\ge7$ and $m\le\lfloor k/2\rfloor$. If every window $[a,R^2a]$ contains at most $m$ speeds larger than $(1-\delta)v_1/\Theta$, then $\tau(v)<\Theta$, with $R$ and $\Theta$ as in (1.6). |
| `late_majority` | Corollary 1.6(i) | If $k\ge7$ and $\tau(v)\ge(40\delta^2)^{1/3}$, more than $k/2$ of the speeds exceed $(1-\delta)(40\delta^2)^{-1/3}v_1$ and lie in one window $[a,640000(k+1)^6a]$. |
| `early_of_dispersed` | Corollary 1.6(ii) | For $0<c<\tfrac12$ there is $C$ such that, for all $k\ge7$, if every window $[a,C(k+1)^4a]$ contains at most $ck$ speeds, then $\tau(v)<\tfrac{32}{(1-2c)(k+1)}$. |
| `individual_train_barrier` | Theorem 1.7 | The density $60u^2(1-u)^3$ respects the budget $2\delta$ of each runner at the horizon $(10\delta^2)^{1/3}$ if $0<\delta\le\tfrac18$. For $\delta<\tfrac1{2560}$, any density on $[0,1]$ that does so at a horizon $\Theta$ has $\Theta>(\delta^2/320)^{1/3}$. |
| `outliers` | Theorem 1.8 | Let $k\ge3$, $1\le m<k$ and $B=(1+\tfrac2k)^m\le2+\tfrac1k$. Over all $v$ with $v_{k-m}\le\tfrac kBv_1$ the supremum of $\tau(v)$ is $\tfrac B{k+1}$, for real and for integer speeds. It is not attained. |
| `shifted_concentration` | Theorem 4.8 | For $k\ge3$, runners with $v_1=1$ have starting points $\beta_i$, which are $0$ if $v_i<Q^2$. If every window $[b,Q^4b]$ with $b\ge1$ contains at most $M\le\lfloor k/2\rfloor$ speeds, some $0<t<\tfrac2{k+4-2M}$ has $\Vert v_it+\beta_i\Vert\ge\tfrac1{k+1}$ for all $i$. |
| `merging` | Proposition 5.2 | If $k\ge2$ and $v_k\ge(k(k+1)/2)^{k-1}v_1$, then $\tau(v)\le S_{k-1}+\tfrac1{k(k+1)}$. |

## Reproduce

From this directory with Elan on the path, run

```sh
lake exe cache get
./verify.sh
```

The script checks the source tree, builds both environments, compares elaborated signatures and definition bodies, prints the axioms of each compared theorem and checks those of the whole library, runs the statement audit, exports both environments and runs Nanoda and Lake Comparator. All 22 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Nanoda checked 47,771 declarations. Comparator uses Bubblewrap by default. The local run used `./verify.sh --inadvisably-no-sandbox` because the host denied Bubblewrap loopback setup. Only use this option on trusted local inputs.

## Proof map

[Paper3RiffordArrival.lean](Paper3RiffordArrival.lean) imports the proof modules, in the namespace `Paper3`. They are copied without changes from the paper's companion development. [Solution.lean](Solution.lean) repeats the definitions of the challenge and deduces each theorem from the library.

* **Lower bounds for $S_k$.** A chain of overlapping forbidden intervals shows that no earlier time is good ([Chain](Paper3RiffordArrival/Chain.lean), [RealChain](Paper3RiffordArrival/RealChain.lean)). Explicit integer families approach the values for $2\le k\le7$, and one explicit vector gives the bound for $k=9$ ([SmallCases](Paper3RiffordArrival/SmallCases.lean), [Families](Paper3RiffordArrival/Families.lean)). The finite checks use `decide +kernel`. Bonfioli's family is in [Bonfioli](Paper3RiffordArrival/Bonfioli.lean).
* **$S_4\le\tfrac{31}{45}$.** The paper quotes this bound from a separate computation. Here it is proved in [FourSpeeds](Paper3RiffordArrival/FourSpeeds.lean) by one linear-arithmetic certificate and by chain searches on matrices of ratio bounds. The search is proved sound in [ChainSearch](Paper3RiffordArrival/ChainSearch.lean) and evaluated by the kernel.
* **Theorem 1.1 and Proposition 3.1, upper bounds.** The paper uses box searches and a chain search. Here they are replaced by ten certificates in linear arithmetic, which show that trains do not cover given windows. The checker is proved sound in [Cover](Paper3RiffordArrival/Cover.lean), and the Lean kernel evaluates it on every certificate by `decide +kernel`. No compiled code is trusted. The certificates in [FiveCover1](Paper3RiffordArrival/FiveCover1.lean) to [FiveCover4](Paper3RiffordArrival/FiveCover4.lean) were found by a program outside Lean, on which the proof does not depend. The conclusions are drawn in [FiveSpeeds](Paper3RiffordArrival/FiveSpeeds.lean).
* **Theorem 1.1, the profile is sharp.** Five chains with closed matrices of ratio bounds give speeds with a prescribed ratio $v_5/v_1$ and with $\tau(v)$ as close to $\Phi/6$ as required ([FiveProfile](Paper3RiffordArrival/FiveProfile.lean), [RatioBounds](Paper3RiffordArrival/RatioBounds.lean)).
* **Theorem 1.4** is in [Progression](Paper3RiffordArrival/Progression.lean).
* **Theorems 1.5 and 1.7 and Corollary 1.6** rest on the two quadrature inequalities of Lemma 4.1, proved with six polynomial certificates ([Certificates1](Paper3RiffordArrival/Certificates1.lean), [Certificates2](Paper3RiffordArrival/Certificates2.lean), [Quadrature](Paper3RiffordArrival/Quadrature.lean)). Their Bernstein bases have the natural degrees and not the uniform degree of the paper. The barrier is in [Barrier](Paper3RiffordArrival/Barrier.lean). For the dispersion theorem, Lemma 4.2 is replaced by a bound for the total rise of the surviving density ([Fragment](Paper3RiffordArrival/Fragment.lean), [Refinement](Paper3RiffordArrival/Refinement.lean), [Losses](Paper3RiffordArrival/Losses.lean), [Cut](Paper3RiffordArrival/Cut.lean), [Dispersion](Paper3RiffordArrival/Dispersion.lean)).
* **Theorem 1.8** is in [LogLength](Paper3RiffordArrival/LogLength.lean) and [Outliers](Paper3RiffordArrival/Outliers.lean).
* **Theorem 4.8** is in [Budget](Paper3RiffordArrival/Budget.lean) and [Shifts](Paper3RiffordArrival/Shifts.lean). The library needs $\beta_i=0$ only for $v_i<Q$.
* **Proposition 5.2** is in [Merging](Paper3RiffordArrival/Merging.lean).

## Exact public statements

The following is the verbatim declaration text from [Challenge.lean](Challenge.lean) with proof placeholders omitted.

```lean
namespace RiffordFirstArrival

/-- `t` is a good time for the speeds `v`: it is positive and every `v_i t` is
at distance at least `1/(k+1)` from the integers. The norm on Mathlib's
`UnitAddCircle = ℝ/ℤ` is the distance to the nearest integer. Runners are
numbered from `0`, so `v 0` is `v₁`. -/
def IsGood {k : ℕ} (v : Fin k → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ ∀ i, 1 / ((k : ℝ) + 1) ≤ ‖((v i * t : ℝ) : UnitAddCircle)‖

/-- Equation (1.1): `τ(v)` is the infimum of `v₁ t` over the good times `t`,
in the extended reals. It is `⊤` if there is no good time. `NeZero k` says
`k ≥ 1`. -/
def tau {k : ℕ} [NeZero k] (v : Fin k → ℝ) : EReal :=
  ⨅ (t : ℝ) (_ : IsGood v t), ((v 0 * t : ℝ) : EReal)

/-- Distinct positive speeds, listed in increasing order. -/
def IsSpeeds {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Prop := 0 < v 0 ∧ StrictMono v

/-- `S_k`, the supremum of `τ` over all `k` distinct positive real speeds. -/
def S (k : ℕ) [NeZero k] : EReal := ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v), tau v

/-- The supremum of `τ` over all `k` distinct positive integer speeds. -/
def SInt (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ)), tau fun i => (v i : ℝ)

/-- The function `Φ` of (1.3) on the range (1.2). -/
def Phi (ρ : ℝ) : ℝ :=
  if ρ ≤ 725 / 133 then 475 / (11 * ρ)
  else if ρ ≤ 7163 / 1309 then 2527 / 319
  else if ρ ≤ 89167 / 14399 then 89167 / (2057 * ρ)
  else if 85 / 13 < ρ ∧ ρ < 361 / 55 then 49 / ρ
  else 7

/-- The train (2.1) of a runner of speed `v`, in the time variable `s = D t`:
the intervals `((D j - 1) / v, (D j + 1) / v)` for `j ∈ ℤ`. -/
def train (D : ℕ) (v : ℝ) : Set ℝ :=
  {s | ∃ j : ℤ, (D * j - 1) / v < s ∧ s < (D * j + 1) / v}

/-- Bonfioli's eight speeds of Section 6. -/
def bonfioli (j : ℕ) : Fin 8 → ℝ :=
  ![100000, 283329, 369499, 462079, 514224, 642780, 803475, 5785020 * j]

/-- `v₂, …, v_k` is an arithmetic progression. -/
def IsProgression {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Prop :=
  ∃ a d : ℝ, ∀ i : Fin k, i ≠ 0 → v i = a + i * d

/-- `P_k` of Theorem 1.4, the supremum of `τ` over all speeds for which
`v₂, …, v_k` is an arithmetic progression. -/
def P (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v) (_ : IsProgression v), tau v

/-- The same supremum over integer speeds. -/
def PInt (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
    (_ : IsProgression fun i => (v i : ℝ)), tau fun i => (v i : ℝ)

/-- `φ(u) = 60 u² (1 - u)³` on `[0, 1]`, and `0` elsewhere. -/
def phi (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then 60 * u ^ 2 * (1 - u) ^ 3 else 0

/-- Equation (1.7): `J_δ(g; y)` is `1/(2δ)` times the integral of `g` over the
`u ∈ [0, 1]` with `|y u - j| < δ` for some integer `j ≥ 1`. -/
def J (δ : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  1 / (2 * δ) * ∫ u in Set.Icc 0 1 ∩ {u : ℝ | ∃ j : ℤ, 1 ≤ j ∧ |y * u - j| < δ}, g u

/-- Section 1.1. If there is a good time, there is a first one, and `τ(v)` is
`v₁` times it. Otherwise `τ(v) = ∞`. -/
theorem tau_eq_min {k : ℕ} [NeZero k] (v : Fin k → ℝ) (hv : 0 < v 0) :
    ((∃ t, IsGood v t) →
      ∃ t, IsLeast {t | IsGood v t} t ∧ tau v = ((v 0 * t : ℝ) : EReal)) ∧
    ((¬ ∃ t, IsGood v t) → tau v = ⊤)

/-- Section 1.2, one speed. The value `1/2` is attained by every speed. -/
theorem S_one :
    S 1 = ((1 / 2 : ℝ) : EReal) ∧ SInt 1 = ((1 / 2 : ℝ) : EReal) ∧
    ∀ v : Fin 1 → ℝ, IsSpeeds v → tau v = ((1 / 2 : ℝ) : EReal)

/-- Section 1.2, two speeds. -/
theorem S_two :
    S 2 = ((2 / 3 : ℝ) : EReal) ∧ SInt 2 = ((2 / 3 : ℝ) : EReal) ∧
    ∀ v : Fin 2 → ℝ, IsSpeeds v → tau v < ((2 / 3 : ℝ) : EReal)

/-- Section 1.2, three speeds. -/
theorem S_three :
    S 3 = ((3 / 4 : ℝ) : EReal) ∧ SInt 3 = ((3 / 4 : ℝ) : EReal) ∧
    ∀ v : Fin 3 → ℝ, IsSpeeds v → tau v < ((3 / 4 : ℝ) : EReal)

/-- Section 1.2, four speeds. -/
theorem S_four :
    S 4 = ((31 / 45 : ℝ) : EReal) ∧ SInt 4 = ((31 / 45 : ℝ) : EReal) ∧
    ∀ v : Fin 4 → ℝ, IsSpeeds v → tau v < ((31 / 45 : ℝ) : EReal)

/-- Theorem 1.1, the value of `S₅` over real and over integer speeds. It is
not attained. -/
theorem S_five :
    S 5 = ((95 / 66 : ℝ) : EReal) ∧ SInt 5 = ((95 / 66 : ℝ) : EReal) ∧
    ∀ v : Fin 5 → ℝ, IsSpeeds v → tau v < ((95 / 66 : ℝ) : EReal)

/-- Theorem 1.1, the range (1.2) of `v₅/v₁` for late vectors. -/
theorem five_late_iff (ρ : ℝ) :
    (∃ v : Fin 5 → ℝ, IsSpeeds v ∧ v 4 / v 0 = ρ ∧ ((5 / 6 : ℝ) : EReal) < tau v) ↔
      5 < ρ ∧ ρ < 1235 / 187

/-- Theorem 1.1, the profile (1.3). For each `ρ` in the range (1.2) the
supremum of `τ(v)` over all `v` with `v₅/v₁ = ρ` is `Φ(ρ)/6`. It is attained
if and only if `ρ ≥ 89167/14399`. -/
theorem five_profile (ρ : ℝ) (h₁ : 5 < ρ) (h₂ : ρ < 1235 / 187) :
    (⨆ (v : Fin 5 → ℝ) (_ : IsSpeeds v ∧ v 4 / v 0 = ρ), tau v) =
      ((Phi ρ / 6 : ℝ) : EReal) ∧
    ((∃ v : Fin 5 → ℝ, IsSpeeds v ∧ v 4 / v 0 = ρ ∧ tau v = ((Phi ρ / 6 : ℝ) : EReal)) ↔
      89167 / 14399 ≤ ρ)

/-- Proposition 3.1. A late vector of five speeds has `v₂/v₁ < 17/5`. In terms
of trains, with `v₁ = 1` and `D = 6`: those of `17/5 ≤ a < b < c < e` do not
cover `[1, 5]`. -/
theorem five_second_ratio :
    (∀ v : Fin 5 → ℝ, IsSpeeds v → ((5 / 6 : ℝ) : EReal) < tau v →
      v 1 / v 0 < 17 / 5) ∧
    ∀ a b c e : ℝ, 17 / 5 ≤ a → a < b → b < c → c < e →
      ¬ Set.Icc 1 5 ⊆ train 6 a ∪ train 6 b ∪ train 6 c ∪ train 6 e

/-- Theorem 1.2, only the lower bound, over real and over integer speeds. -/
theorem S_six_ge :
    ((55 / 42 : ℝ) : EReal) ≤ S 6 ∧ ((55 / 42 : ℝ) : EReal) ≤ SInt 6

/-- Theorem 1.3, only the lower bounds: for `S₇`, and for the supremum over
integer speeds with `v₇/v₁ ≤ 32`. -/
theorem S_seven_ge :
    ((26433 / 17672 : ℝ) : EReal) ≤ S 7 ∧
    ((26433 / 17672 : ℝ) : EReal) ≤
      ⨆ (v : Fin 7 → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
        (_ : (v 6 : ℝ) / v 0 ≤ 32), tau fun i => (v i : ℝ)

/-- Section 6, the row `k = 9` of the table: the exact first arrival, and the
lower bound for `S₉` over real and over integer speeds. -/
theorem S_nine_ge :
    tau (![2000, 4596, 5642, 6479, 8056, 10239, 12308, 15043, 18006] : Fin 9 → ℝ) =
      ((5050 / 3077 : ℝ) : EReal) ∧
    ((5050 / 3077 : ℝ) : EReal) ≤ S 9 ∧ ((5050 / 3077 : ℝ) : EReal) ≤ SInt 9

/-- Section 6, Bonfioli's family for `k = 8`. All its members are late, the
ratio `v₈/v₁` is unbounded, and `τ = 328000/289251` for `j = 1`. -/
theorem bonfioli_family :
    (∀ j : ℕ, 1 ≤ j → IsSpeeds (bonfioli j) ∧ ((8 / 9 : ℝ) : EReal) < tau (bonfioli j)) ∧
    Filter.Tendsto (fun j => bonfioli j 7 / bonfioli j 0) Filter.atTop Filter.atTop ∧
    tau (bonfioli 1) = ((328000 / 289251 : ℝ) : EReal)

/-- Theorem 1.4, the bound (1.5). -/
theorem ap_barrier {k : ℕ} [NeZero k] (hk : 10 ≤ k) (v : Fin k → ℝ) (hv : IsSpeeds v)
    (hp : IsProgression v) :
    tau v ≤ ((min ((k : ℝ) / (k + 1)) (1 / 2 + 5 / k) : ℝ) : EReal)

/-- Theorem 1.4, the supremum `P_k` over real and over integer speeds. The
lower bound holds for every `k ≥ 1`. The limits are along `k = n + 1`. -/
theorem ap_supremum :
    (∀ (k : ℕ) [NeZero k], (((k : ℝ) / (2 * (k + 1)) : ℝ) : EReal) < P k ∧
      (((k : ℝ) / (2 * (k + 1)) : ℝ) : EReal) < PInt k) ∧
    Filter.Tendsto (fun n : ℕ => P (n + 1)) Filter.atTop (nhds ((1 / 2 : ℝ) : EReal)) ∧
    Filter.Tendsto (fun n : ℕ => PInt (n + 1)) Filter.atTop
      (nhds ((1 / 2 : ℝ) : EReal))

/-- Theorem 1.5, with the parameters (1.6). -/
theorem dispersion {k m : ℕ} [NeZero k] (hk : 7 ≤ k) (hm : m ≤ k / 2)
    {δ η H R Θ : ℝ} (hδ : δ = 1 / ((k : ℝ) + 1)) (hη : η = 1 - 2 * m * δ) (hH : H = 10 / δ)
    (hR : R = 8 * H ^ 2 / max δ (η ^ 2 / 16))
    (hΘ : Θ = min ((40 * δ ^ 2) ^ (1 / 3 : ℝ)) (32 * δ / η))
    (v : Fin k → ℝ) (hv : IsSpeeds v)
    (hwin : ∀ a : ℝ, 0 < a → (Finset.univ.filter fun i =>
      (1 - δ) * v 0 / Θ < v i ∧ a ≤ v i ∧ v i ≤ R ^ 2 * a).card ≤ m) :
    tau v < (Θ : EReal)

/-- Corollary 1.6 (i). -/
theorem late_majority {k : ℕ} [NeZero k] (hk : 7 ≤ k) {δ : ℝ} (hδ : δ = 1 / ((k : ℝ) + 1))
    (v : Fin k → ℝ) (hv : IsSpeeds v)
    (h : (((40 * δ ^ 2) ^ (1 / 3 : ℝ) : ℝ) : EReal) ≤ tau v) :
    ∃ a : ℝ, 0 < a ∧ (k : ℝ) / 2 < (Finset.univ.filter fun i =>
      (1 - δ) * (40 * δ ^ 2) ^ (-(1 / 3) : ℝ) * v 0 < v i ∧
        a ≤ v i ∧ v i ≤ 640000 * ((k : ℝ) + 1) ^ 6 * a).card

/-- Corollary 1.6 (ii). -/
theorem early_of_dispersed (c : ℝ) (hc : 0 < c) (hc' : c < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) [NeZero k], 7 ≤ k → ∀ v : Fin k → ℝ, IsSpeeds v →
      (∀ a : ℝ, 0 < a → ((Finset.univ.filter fun i =>
        a ≤ v i ∧ v i ≤ C * ((k : ℝ) + 1) ^ 4 * a).card : ℝ) ≤ c * k) →
      tau v < ((32 / ((1 - 2 * c) * ((k : ℝ) + 1)) : ℝ) : EReal)

/-- Theorem 1.7. In (ii), `g` is a probability density on `[0, 1]`. -/
theorem individual_train_barrier :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 / 8 → (∀ y, 0 < y → J δ phi y ≤ 1) ∧
      ∫ u in (0 : ℝ)..δ / (10 * δ ^ 2) ^ (1 / 3 : ℝ), phi u ≤ 2 * δ) ∧
    ∀ (δ Θ : ℝ) (g : ℝ → ℝ), 0 < δ → δ < 1 / 2560 → 0 < Θ →
      (∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g u) → MeasureTheory.IntegrableOn g (Set.Icc 0 1) →
      ∫ u in (0 : ℝ)..1, g u = 1 → (∀ y, 0 < y → J δ g y ≤ 1) →
      ∫ u in (0 : ℝ)..min 1 (δ / Θ), g u ≤ 2 * δ →
      (δ ^ 2 / 320) ^ (1 / 3 : ℝ) < Θ

/-- Theorem 1.8. Since runners are numbered from `0`, `v j` with `j + 1 = k - m`
is `v_{k-m}`. The supremum is over real speeds, then over integer speeds. It is
not attained. -/
theorem outliers {k m : ℕ} [NeZero k] (hk : 3 ≤ k) (hm : 1 ≤ m) (hmk : m < k)
    {B : ℝ} (hB : B = (1 + 2 / (k : ℝ)) ^ m) (hB' : B ≤ 2 + 1 / k)
    (j : Fin k) (hj : (j : ℕ) + 1 = k - m) :
    (⨆ (v : Fin k → ℝ) (_ : IsSpeeds v) (_ : v j ≤ k / B * v 0),
      tau v) = ((B / (k + 1) : ℝ) : EReal) ∧
    (⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
      (_ : (v j : ℝ) ≤ k / B * v 0),
      tau fun i => (v i : ℝ)) = ((B / (k + 1) : ℝ) : EReal) ∧
    ∀ v : Fin k → ℝ, IsSpeeds v → v j ≤ k / B * v 0 →
      tau v < ((B / (k + 1) : ℝ) : EReal)

/-- Theorem 4.8. The runners have starting points `β i`, which are zero for
the speeds below `Q²`. -/
theorem shifted_concentration {k M r : ℕ} [NeZero k] (hk : 3 ≤ k) (hM : M ≤ k / 2)
    {h Q Θ : ℝ} (hh : h = (k : ℝ) + 1 - 2 * M) (hr : r = ⌈6 * k / h⌉₊)
    (hQ : Q = 2 * ((k : ℝ) + 1) * r ^ 2) (hΘ : Θ = 2 / (h + 3))
    (v β : Fin k → ℝ) (hv₀ : v 0 = 1) (hv : StrictMono v)
    (hβ : ∀ i, v i < Q ^ 2 → β i = 0)
    (hwin : ∀ b : ℝ, 1 ≤ b →
      (Finset.univ.filter fun i => b ≤ v i ∧ v i ≤ Q ^ 4 * b).card ≤ M) :
    ∃ t : ℝ, 0 < t ∧ t < Θ ∧
      ∀ i, 1 / ((k : ℝ) + 1) ≤ ‖((v i * t + β i : ℝ) : UnitAddCircle)‖

/-- Proposition 5.2 with `k = n + 1`, so that `v (Fin.last n)` is `v_k`. If
`S_{k-1} = ∞`, the bound is trivial. -/
theorem merging {n : ℕ} [NeZero n] (v : Fin (n + 1) → ℝ) (hv : IsSpeeds v)
    (h : (((n : ℝ) + 1) * (n + 2) / 2) ^ n * v 0 ≤ v (Fin.last n)) :
    tau v ≤ S n + ((1 / (((n : ℝ) + 1) * (n + 2)) : ℝ) : EReal)

end RiffordFirstArrival
```

## License and provenance

The [MIT license](LICENSE) covers this package’s code, build configuration
and documentation, including this README. The separately hosted paper is
outside this grant.
