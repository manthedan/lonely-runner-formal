# The Fourier degree of slab-avoiding tests on the torus and shifted lonely runners

Lean 4.37.0 · Mathlib v4.37.0 · MIT · Daniel Dubats

[Paper (TeX source)](https://github.com/manthedan/lonely-runner/blob/4a06bdb1056d24c85fbdabbf45c4e85ec2622be5/paper/fourier-degree-theta-m-over-log-m/manuscript.tex) · [Statement alignment](formalization.yaml)

## Context

The Lonely Runner Conjecture (Wills 1967, Cusick 1973) asks whether $m$
runners with distinct positive integer speeds, starting together at the
origin of a circle of length 1, are at some time all at distance at least
$1/(m+1)$ from it. The shifted version allows arbitrary starting positions.
It holds for $m=3$
([Cslovjecsek, Malikiosis, Naszódi and Schymura](https://arxiv.org/abs/2009.12080))
and $m=4$
([Alcántara, Criado and Santos](https://arxiv.org/abs/2506.13379)), fails
for $5\le m\le17$
([Blanco, Criado and Santos](https://arxiv.org/abs/2603.24784v4)) and fails
for every $m\ge95$
([Poliakova](https://arxiv.org/abs/2609.23952v1)). A positive statement for
all starting positions and all large $m$ therefore needs a hypothesis on the
speeds. Here it is a lower bound on the length of the shortest integer
relation among them.

The Fourier method uses a *test*: a real trigonometric polynomial on
$\mathbb T^m$ with positive mean that is nonpositive wherever some runner is
within $r_i$ of the origin. If the speeds have no integer relation of length
at most the degree of the test, its mean along the orbit equals its mean over
the torus, so at some time every runner is clear. The question is how small
the degree of a test can be. The paper shows that the least degree
$d^*(m,r)$ has order $m/\log m$ for radii of order $1/m$. The sufficient
condition in Corollary 1.4(i) does not settle the classical Lonely Runner
Conjecture for structured lists such as $1,2,\dots,m$, where $1+2=3$ gives
a relation of length 3 for $m\ge 3$.

## Scope and provenance

The source is Daniel Dubats's own AI-assisted, unrefereed preprint, pinned
above at `manthedan/lonely-runner` commit `4a06bdb1`, directory
`paper/fourier-degree-theta-m-over-log-m/`. It awaits independent human peer
review. At that commit the author line of the TeX file is a placeholder and
the file has no AI disclosure yet. The Lean code was written with Claude Code
and `claude-opus-5-6`. The checks below verify the Lean proofs. We make no
independent claim of priority.

The package joins two libraries that were developed separately and do not
import each other. `Paper1WeightedSigns` proves the lower bound (Sections 2
to 4 of the paper) and `Paper1FourierCertificates` the upper bound and the
applications (Section 5). Each has its own definition of $d^*(m,r)$, with the
same text. `Solution.lean` identifies both with the definition in
`Challenge.lean`, which makes it possible to state the two-sided bound
`dStar_order` in Lean. The paper's paragraph on formal verification predates
this and says that no single Lean statement combines the two halves.

The 21 statements under Results cover every numbered theorem, proposition and
corollary of the paper except Proposition 3.3 (simultaneous dilation). That
proposition and the lemmas are proved in the libraries, some in modified form,
and are not part of the compared statements. Lemmas 5.6 and 5.7 are absorbed
into the proof of Theorem 5.5 and are not stated separately. The remarks and
the open problems of Section 6 are not formalized.

## Reading the statements

* `UnitAddTorus (Fin m)` is $\mathbb T^m=(\mathbb R/\mathbb Z)^m$, and `‖x i‖` is the distance from $x_i$ to the nearest integer. `mFourier n` is the character $e(n\cdot x)=\exp(2\pi i\,n\cdot x)$. Degree means total degree, measured by $\lvert n\rvert_1=\sum_i\lvert n_i\rvert$. `IsTrigPoly d P` says that the degree is at most `d`.
* `dStar`, `sqm` and `lambda1` are infima in `ℕ∞`, with value `⊤` when nothing qualifies. An infimum of natural numbers over a nonempty set is attained, so `dStar m r ≤ d` says that a test of degree at most `d` exists. `CheckStatements.lean` proves this and the analogous statement for `sqm` from the definitions.
* Upper bounds are stated as `∃ d : ℕ, dStar m r = d ∧ (d : ℝ) ≤ …`, which includes finiteness. Real-valued lower bounds and strict real thresholds for $\lambda_1$ use `ENNReal.ofReal`. The strict comparisons are exact because $\lambda_1\ge 1$. Integer bounds and direct degree comparisons use extended naturals.
* The paper takes $r\in[0,\tfrac12)^m$. Lower bounds are stated here for all $r\ge0$. If some $r_i\ge\tfrac12$, the slab is the whole torus, no test exists and `dStar m r = ⊤`, so this adds nothing of substance. `clear_time_of_dStar_lt` and `harmonic_taper` hold for arbitrary real radii.
* The paper leaves $c_0$, $C_0$ and $\delta$ unspecified. The Lean values are $c_0=10^{-18}$ (`1 / 10 ^ 18`), $C_0=2^{17}$ and $\delta=5\cdot10^{-18}$. They are not optimized. $10^{-18}m/\log m$ exceeds 1 only for $m$ above about $4.5\cdot10^{19}$, and it exceeds $\sqrt m$ only for $m$ above about $8.5\cdot10^{39}$. Below that scale the square-root bound in `sqrt_le_dStar` is often more informative.
* In `weighted_sign_inequality` the group with index `j : Fin (a + 1)` has weight $2^j$, so $J=2^a$. `𝔼 σ` is the average over all sign vectors, which is the expectation for independent fair signs. A term with `h j = 0` is `0` because division by zero gives `0` in Lean. This matches the restriction to $h_j>0$ in the paper.
* `supportFunctional` is $\Lambda_m$ for `m = k + 1`, acting on functions on $\mathbb T^k$. It is written with `∑'`, and for a trigonometric polynomial only finitely many terms are nonzero. `positivity_criterion` also allows `d = 0`. In `supportFunctional_ge`, `Nat.clog 2 d` is $\lceil\log_2d\rceil$, so `Nat.clog 2 d + 1` is $L$.
* In `positivity_criterion_supplement` the hypothesis is (c). By `positivity_criterion` it may be replaced by (a) or (b).
* `taperOmega`, `taperGamma`, `slabCost` and `slabMin` are $\Omega$, $\Gamma$, $\mathfrak c_i$ and $\varpi_i$ of Section 5.1. The bound $2B+M-3$ is computed in `ℕ`, and $B,M\ge1$ make the subtraction exact.

## Results

Write $\Vert x\Vert$ for the distance from $x$ to the nearest integer,
$\lvert n\rvert_1=\sum_i\lvert n_i\rvert$ and $\mathbb T=\mathbb R/\mathbb Z$. A test
for $r$ is a real trigonometric polynomial $P$ on $\mathbb T^m$ with $\int P>0$
and $P(x)\le0$ whenever $\Vert x_i\Vert\le r_i$ for some $i$, and $d^*(m,r)$
is the least degree of a test. A square-minus-majorant test is a pair $(A,Q)$
with $\int\lvert A\rvert^2=1$, $Q_i\ge0$, $Q_i\ge\lvert A\rvert^2$ where
$\Vert x_i\Vert\le r_i$, and $\int(\lvert A\rvert^2-\sum_iQ_i)>0$. Its cost is
$\max(2\deg A,\deg Q_1,\dots,\deg Q_m)$, and $\mathrm{sqm}(m,r)$ is the least
cost. $\lambda_1(v)$ is the least $\lvert w\rvert_1$ over integer vectors
$w\ne0$ with $w\cdot v=0$. All names are in the namespace
`FourierDegreeThreshold`. Statement numbers refer to the paper.

| Declaration | Paper | Statement |
| --- | --- | --- |
| `dStar_attained` | Section 1.1 | If $r_i<\tfrac12$ for all $i$, then $d^*(m,r)$ is finite and some test $P$ has degree at most $d^*(m,r)$. |
| `dStar_lower_bound` | Theorem 1.1(i) | $d^*(m,r)\ge 10^{-18}\,m/\log m$ for all $m\ge2$ and all $r\ge0$. |
| `sqrt_le_dStar` | Consequence of Proposition 2.3 | $d^*(m,r)\ge\lfloor\sqrt m\rfloor$ for all $m\ge1$ and all $r\ge0$. |
| `dStar_upper_asymptotic` | Theorem 1.1(ii) | For all $c,\varepsilon>0$ there is $m_0>2c$ such that $d^*(m,r)\le(1+\varepsilon)\,m/\log m$ for all $m\ge m_0$ and $r\in[0,c/m]^m$. |
| `dStar_order` | Theorem 1.1, last sentence | For every $c>0$ there is $m_0>2c$ such that $10^{-18}\,m/\log m\le d^*(m,r)\le2\,m/\log m$ for all $m\ge m_0$ and $r\in[0,c/m]^m$. |
| `hyperplane_cubature` | Theorem 1.1(iii) | For $m\ge2$ and $1\le d\le10^{-18}\,m/\log m$ there is a Borel probability measure $\mu$ on $\mathbb T^m$ with $\mu(\bigcup_i\{x_i=0\})=1$ and $\int e(n\cdot x)\,d\mu=0$ whenever $0<\lvert n\rvert_1\le d$. |
| `hyperplane_cubature_finite` | Theorem 1.1(iii) with Proposition 2.2 | In the same range of $d$ the measure can be finitely supported, with positive weights $w_i$ of sum $1$ at points $x_i$ of the hyperplanes. |
| `weighted_sign_inequality` | Theorem 1.2 | Let $J=2^a$, let $h_j\ge0$ for $j\in\{1,2,4,\dots,J\}$, and let $F\ge0$ be a function of the signs of weighted degree at most $\Delta$. Then $\mathbb E[F\sum_{h_j>0}jS_j^2/h_j]\le2^{17}(\Delta+J)\,\mathbb E F$. |
| `sqm_upper_asymptotic` | Theorem 1.3(i) | For all $c,\varepsilon>0$ there is $m_1>2c$ such that $d^*(m,r)\le\mathrm{sqm}(m,r)\le(1+\varepsilon)\,m/\log m$ for all $m\ge m_1$ and $r\in[0,c/m]^m$. |
| `sqm_lower_asymptotic` | Theorem 1.3(ii) | For every $\varepsilon>0$ there is $m_2$ such that $\mathrm{sqm}(m,r)\ge(1-\varepsilon)\,m/\log m$ for all $m\ge m_2$ and all $r\ge0$. |
| `sqm_226_le_111` | Theorem 1.3(iii) | $\mathrm{sqm}(226,r)\le111$ for $r_1=\dots=r_{226}=\tfrac1{227}$. In particular the cost is at most $113=m/2$. |
| `clear_time_of_dStar_lt` | Section 1.1, sentence after (1.3) | If $d^*(m,r)<\lambda_1(v)$, then for every $\phi\in\mathbb R^m$ there is a time $t$ with $\Vert v_it+\phi_i\Vert>r_i$ for all $i$. |
| `shifted_lonely_runners` | Corollary 1.4(i),(ii) | For $0<\xi<\tfrac12$ there is $k_0$ such that for all $k\ge k_0$ and $v\in\mathbb Z_{>0}^k$: (i) if $\lambda_1(v)>(\tfrac12+\xi)k/\log k$, then for every $\phi$ there is $t$ with $\Vert v_it+\phi_i\Vert>1/(k+1)$ for all $i$. (ii) If some $\phi$ has no such $t$, then $v$ satisfies at least $(\tfrac12-\xi)k$ linearly independent integer relations of length at most $(\tfrac12+\xi)k/\log k$. |
| `positivity_criterion` | Proposition 2.2 | For $m=k+1$ and $0\le d<m$ these are equivalent: (a) $\Lambda_m(f)\ge0$ for all nonnegative $f$ of degree at most $d$ on $\mathbb T^{m-1}$, (b) some probability measure as in Theorem 1.1(iii) exists for this $d$, (c) $d^*(m,0)>d$. |
| `positivity_criterion_supplement` | Proposition 2.2, last sentence | If $d^*(m,0)>d$, then $d^*(m,r)>d$ for all $r\ge0$, and the measure in (b) can be finitely supported. |
| `grid_cubature` | Proposition 2.3 | Let $d\ge1$, $m\ge d+1$ and $m(m-1)\ge d^3(d+1)$. The weights $w_j$ are nonnegative with $w_0=0$ and $\sum_jw_j=1$, the explicit law on $\mathbb T^m$ has property (b), and $d^*(m,r)\ge d+1$ for all $r\ge0$. |
| `supportFunctional_ge` | Proposition 4.7 | Let $m=k+1$, $d\ge1$ and $dL\le5\cdot10^{-18}m$, where $L=1+\log_2J$ and $J$ is the least power of two with $J\ge d$. Then $\Lambda_m(f)\ge\tfrac25\int f$ for every nonnegative $f$ of degree at most $d$ on $\mathbb T^{m-1}$. |
| `harmonic_taper` | Proposition 5.3 | If $B,D,M\ge1$, $\Gamma>0$, $\varpi_i>0$ for all $i$ and $\sum_i\mathfrak c_i^2/(M\varpi_i)<\Omega\Gamma^2$, then $\mathrm{sqm}(m,r)\le2B+M-3$. |
| `six_torus_cubature` | Proposition 5.4(ii), the cubature in its proof | Some probability measure on $\mathbb T^6$ is carried by the points with all coordinates in $\{0,\tfrac14,\tfrac12,\tfrac34\}$ and some coordinate $0$, and satisfies $\int e(n\cdot x)\,d\mu=0$ whenever $0<\lvert n\rvert_1\le3$. |
| `dStar_small_values` | Proposition 5.4(i)–(iv) | $d^*(2,0)=d^*(3,0)=2$. $d^*(6,r)\ge4$ for all $r\ge0$. $d^*(6,0)=d^*(7,0)=4$. $d^*(4,0),d^*(5,0)\in\{2,3\}$. |
| `sparse_extension` | Theorem 5.5 | For all $c,\varepsilon>0$ and $0<\varsigma<\tfrac12$ there is $m_3>2c$ such that the following holds for $m\ge m_3$. Let $v\in\mathbb Z_{>0}^m$ with $\lambda_1(v)>(1+\varepsilon)m/\log m$, $r\in[0,c/m]^m$ and $\phi\in\mathbb R^m$. Let $m'\le cm$ further triples $(u_a,r_a',\phi_a')$ have positive integer speeds, radii $r_a'\ge0$ with $\sum_ar_a'\le\tfrac12-\varsigma$ and any real $\phi_a'$. Then some $t$ has $\Vert v_it+\phi_i\Vert>r_i$ for all $i$ and $\Vert u_at+\phi_a'\Vert>r_a'$ for all $a$. |

The thresholds $m_0,m_1,m_2,m_3,k_0$ are existential and no value is given.
The upper-bound and sparse-extension arguments do not require $c>0$.
`dStar_order` passes that hypothesis to `dStar_upper_asymptotic`.
The proof of `sparse_extension` also does not use positivity of the core
speeds. The public hypotheses match the paper.

## Reproduce

From this directory with Elan on the path, run

```sh
lake exe cache get
./verify.sh
```

The script checks the source tree, builds both environments, compares elaborated signatures and definition bodies, prints the axioms of each compared theorem, runs the statement audit, exports both environments and runs Nanoda and Lake Comparator. All 21 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Comparator uses Bubblewrap by default. The local export replay used `./verify.sh --inadvisably-no-sandbox` because the host denied Bubblewrap loopback setup. Only use `--inadvisably-no-sandbox` on trusted local inputs.

## Proof map

[Paper1WeightedSigns.lean](Paper1WeightedSigns.lean) imports the lower bound library.

* [SignInequality.lean](Paper1WeightedSigns/SignInequality.lean) proves Theorem 1.2. It rests on the logarithmic drop in [Circle.lean](Paper1WeightedSigns/Circle.lean), simultaneous dilation in [Dilation.lean](Paper1WeightedSigns/Dilation.lean), the binomial weight in [Kernel.lean](Paper1WeightedSigns/Kernel.lean) and [Moments.lean](Paper1WeightedSigns/Moments.lean), and the pattern polynomials in [Pattern.lean](Paper1WeightedSigns/Pattern.lean).
* [ProductDensity.lean](Paper1WeightedSigns/ProductDensity.lean) and [Continuation.lean](Paper1WeightedSigns/Continuation.lean) treat Sections 4.1 to 4.3. [SupportFunctional.lean](Paper1WeightedSigns/SupportFunctional.lean) proves Proposition 4.7 and [LowerBound.lean](Paper1WeightedSigns/LowerBound.lean) Theorem 1.1(i) and (iii).
* [Criterion.lean](Paper1WeightedSigns/Criterion.lean), [GridCubature.lean](Paper1WeightedSigns/GridCubature.lean) and [Quarter.lean](Paper1WeightedSigns/Quarter.lean) prove Proposition 2.2, Proposition 2.3 and the cubature on $\mathbb T^6$.

[Paper1FourierCertificates.lean](Paper1FourierCertificates.lean) imports the upper bound library.

* [HarmonicTaper.lean](Paper1FourierCertificates/HarmonicTaper.lean) proves Proposition 5.3 and [Taper.lean](Paper1FourierCertificates/Taper.lean) checks its condition at $m=226$ in rational arithmetic. [UpperAsymptotic.lean](Paper1FourierCertificates/UpperAsymptotic.lean) and [LowerSqm.lean](Paper1FourierCertificates/LowerSqm.lean) prove the asymptotic bounds.
* [Certificates.lean](Paper1FourierCertificates/Certificates.lean) and [Cubature.lean](Paper1FourierCertificates/Cubature.lean) prove Proposition 5.4.
* [Transfer.lean](Paper1FourierCertificates/Transfer.lean), [ShortRelations.lean](Paper1FourierCertificates/ShortRelations.lean) and [SparseExtension.lean](Paper1FourierCertificates/SparseExtension.lean) prove the transfer to runners, Corollary 1.4 and Theorem 5.5.

[Solution.lean](Solution.lean) shows that the definitions of the challenge agree with those of both libraries, converts the comparisons between extended real numbers, and derives each theorem.

The proofs do not follow the paper line by line. The differences are listed under `fidelity` in [formalization.yaml](formalization.yaml).

## Exact public statements

The following is the verbatim declaration text from [Challenge.lean](Challenge.lean) with proof placeholders omitted.

```lean
namespace FourierDegreeThreshold

open MeasureTheory UnitAddTorus
open scoped BigOperators ENNReal

/-- The Haar probability measure of the torus `𝕋ᵐ = (ℝ/ℤ)ᵐ`. -/
def haar (m : ℕ) : Measure (UnitAddTorus (Fin m)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- The length `|n|₁ = ∑ᵢ |nᵢ|` of an integer vector. -/
def l1 {m : ℕ} (n : Fin m → ℤ) : ℕ := ∑ i, (n i).natAbs

/-- The size of the support of `n`, the number of `i` with `nᵢ ≠ 0`. -/
def suppCard {m : ℕ} (n : Fin m → ℤ) : ℕ := (Finset.univ.filter fun i => n i ≠ 0).card

/-- The complex trigonometric polynomials on `𝕋ᵐ` of total degree at most `d`: the complex span
of the characters `mFourier n : x ↦ exp(2πi n·x)` with `|n|₁ ≤ d`. -/
def trigSpan (m d : ℕ) : Submodule ℂ (UnitAddTorus (Fin m) → ℂ) :=
  Submodule.span ℂ ((fun n : Fin m → ℤ => ⇑(mFourier n)) '' {n | l1 n ≤ d})

/-- `P` is a real trigonometric polynomial on `𝕋ᵐ` of total degree at most `d`. -/
def IsTrigPoly {m : ℕ} (d : ℕ) (P : UnitAddTorus (Fin m) → ℝ) : Prop :=
  (fun x => (P x : ℂ)) ∈ trigSpan m d

/-- The conditions (1.1) on a test for the slabs `‖xᵢ‖ ≤ rᵢ`: `P` has positive mean, and
`P x ≤ 0` whenever `‖xᵢ‖ ≤ rᵢ` for some `i`. The norm on `ℝ/ℤ` is the distance to the nearest
integer. For `r = 0` the slabs are the hyperplanes `xᵢ = 0`. -/
def IsTest {m : ℕ} (r : Fin m → ℝ) (P : UnitAddTorus (Fin m) → ℝ) : Prop :=
  0 < ∫ x, P x ∂haar m ∧ ∀ x, (∃ i, ‖x i‖ ≤ r i) → P x ≤ 0

/-- `d*(m, r)`, the least `d` such that some trigonometric polynomial of degree at most `d` is a
test for the radii `r`. It is an extended natural number, equal to `⊤` if there is no test. -/
def dStar (m : ℕ) (r : Fin m → ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ P : UnitAddTorus (Fin m) → ℝ, IsTrigPoly d P ∧ IsTest r P), (d : ℕ∞)

/-- `(A, Q)` is a square-minus-majorant test (1.5) for the radii `r` of cost at most `d`:
`∫ |A|² = 1`, `2 deg A ≤ d`, `deg Qᵢ ≤ d`, `Qᵢ ≥ 0` everywhere, `Qᵢ ≥ |A|²` on the `i`th slab, and
`∫ (|A|² - ∑ᵢ Qᵢ) > 0`. -/
def IsSqm {m : ℕ} (d : ℕ) (r : Fin m → ℝ) (A : UnitAddTorus (Fin m) → ℂ)
    (Q : Fin m → UnitAddTorus (Fin m) → ℝ) : Prop :=
  ∫ x, ‖A x‖ ^ 2 ∂haar m = 1 ∧ (∃ e, 2 * e ≤ d ∧ A ∈ trigSpan m e) ∧
    (∀ i, IsTrigPoly d (Q i)) ∧ (∀ i x, 0 ≤ Q i x) ∧
    (∀ i x, ‖x i‖ ≤ r i → ‖A x‖ ^ 2 ≤ Q i x) ∧
    0 < ∫ x, (‖A x‖ ^ 2 - ∑ i, Q i x) ∂haar m

/-- `sqm(m, r)`, the least cost of a square-minus-majorant test, and `⊤` if there is none. -/
def sqm (m : ℕ) (r : Fin m → ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ A Q, IsSqm d r A Q), (d : ℕ∞)

/-- `λ₁(v)` of equation (1.2), the least `|w|₁` over the integer relations `w ≠ 0`, `w · v = 0`
among the speeds `v`, and `⊤` if there is none. -/
def lambda1 {m : ℕ} (v : Fin m → ℤ) : ℕ∞ :=
  ⨅ (w : Fin m → ℤ) (_ : w ≠ 0 ∧ ∑ i, w i * v i = 0), (l1 w : ℕ∞)

/-- The Fourier coefficient `F̂(n) = ∫ F(x) exp(-2πi n·x) dx`. -/
def fourierCoeff {k : ℕ} (F : UnitAddTorus (Fin k) → ℂ) (n : Fin k → ℤ) : ℂ :=
  ∫ x, mFourier (-n) x * F x ∂haar k

/-- The support functional `Λ_m(f) = ∑ₙ f̂(n) (-1)^s / C(m-1, s)`, `s = |supp n|`, of
equation (2.3) for `m = k + 1`. The function `f` lives on `𝕋^(m-1) = 𝕋ᵏ`. For a trigonometric
polynomial `f` only finitely many terms are nonzero, and for real `f` the sum is real. -/
def supportFunctional {k : ℕ} (f : UnitAddTorus (Fin k) → ℝ) : ℝ :=
  (∑' n : Fin k → ℤ, fourierCoeff (fun x => (f x : ℂ)) n *
    (((-1) ^ suppCard n / (k.choose (suppCard n) : ℝ) : ℝ) : ℂ)).re

/-- The sum `S_j` of the signs in group `j`. A sign vector `σ` assigns `±1`, a unit of `ℤ`, to
each pair `(j, i)` with `i < h j`. -/
def groupSum {a : ℕ} (h : Fin (a + 1) → ℕ) (j : Fin (a + 1)) (σ : (Σ j, Fin (h j)) → ℤˣ) : ℝ :=
  ∑ i : Fin (h j), ((σ ⟨j, i⟩ : ℤ) : ℝ)

/-- Every nonzero multilinear coefficient `c I` of the function `F` of the signs belongs to a
monomial `∏_{x ∈ I} σ x` of weight at most `Δ`, where each sign in group `j` has weight `2ʲ`. -/
def WeightedDegreeLE {a : ℕ} (h : Fin (a + 1) → ℕ) (Δ : ℝ)
    (F : ((Σ j, Fin (h j)) → ℤˣ) → ℝ) : Prop :=
  ∃ c : Finset (Σ j, Fin (h j)) → ℝ, (∀ I, c I ≠ 0 → ∑ x ∈ I, (2 : ℝ) ^ (x.1 : ℕ) ≤ Δ) ∧
    ∀ σ, F σ = ∑ I, c I * ∏ x ∈ I, ((σ x : ℤ) : ℝ)

/-- The weight `w_j` of Proposition 2.3. -/
def gridWeight (d m j : ℕ) : ℝ :=
  1 / ((d : ℝ) + 1) ^ m *
    ((m.choose j : ℝ) * (d : ℝ) ^ (m - j) - (-1) ^ j * ((d + 1).choose j : ℝ) * (d : ℝ) ^ m)

/-- The law of `x ∈ 𝕋ᵐ` in Proposition 2.3. Choose `j` with probability `w_j`, then the set `S` of
zero coordinates uniformly among the `j`-element sets, then the other coordinates independently
and uniformly from `{1/(d+1), …, d/(d+1)}`. -/
def gridLaw (d m : ℕ) : Measure (UnitAddTorus (Fin m)) :=
  ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (gridWeight d m j) •
    ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin m)),
      ENNReal.ofReal (1 / (m.choose j : ℝ)) •
        Measure.pi fun i => if i ∈ S then Measure.dirac (0 : UnitAddCircle) else
          ∑ a ∈ Finset.range d, ENNReal.ofReal (1 / (d : ℝ)) •
            Measure.dirac ((((a + 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ) : ℝ) : UnitAddCircle)

/-- The harmonic number `H_D = ∑_{1 ≤ j ≤ D} 1/j`. -/
def harmonicSum (D : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 D, 1 / (j : ℝ)

/-- `Ω = 1 + ½ ∑_{1 ≤ j ≤ D} p_j²` with `p_j = 1 / (j H_D)`, equation (5.1). -/
def taperOmega (D : ℕ) : ℝ :=
  1 + 1 / 2 * ∑ j ∈ Finset.Icc 1 D, (1 / (j * harmonicSum D)) ^ 2

/-- `Γ = B - m / (2 H_D Ω)`, equation (5.1). -/
def taperGamma (m D B : ℕ) : ℝ := B - m / (2 * harmonicSum D * taperOmega D)

/-- `𝔠 = ∑_{1 ≤ j ≤ D} p_j (j + 20 B j² r²)`, equation (5.5), for one radius `r`. -/
def slabCost (D B : ℕ) (r : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 D, 1 / (j * harmonicSum D) * (j + B * (20 * j ^ 2 * r ^ 2))

/-- `ϖ = 1 - 4 (M² - 1) r²` of Proposition 5.3, for one radius `r`. -/
def slabMin (M : ℕ) (r : ℝ) : ℝ := 1 - 4 * ((M : ℝ) ^ 2 - 1) * r ^ 2

/-- Section 1.1. For radii below `1/2`, `d*(m, r)` is finite and attained. -/
theorem dStar_attained (m : ℕ) (r : Fin m → ℝ) (hr : ∀ i, r i < 1 / 2) :
    ∃ (d : ℕ) (P : UnitAddTorus (Fin m) → ℝ),
      dStar m r = d ∧ IsTrigPoly d P ∧ IsTest r P

/-- Theorem 1.1 (i) with `c₀ = 10⁻¹⁸`, for all radii `r ≥ 0`. -/
theorem dStar_lower_bound (m : ℕ) (hm : 2 ≤ m) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ENNReal.ofReal (1 / 10 ^ 18 * (m / Real.log m)) ≤ (dStar m r : ℝ≥0∞)

/-- A consequence of Proposition 2.3: `d*(m, r) ≥ ⌊√m⌋` for all radii `r ≥ 0`. -/
theorem sqrt_le_dStar (m : ℕ) (hm : 1 ≤ m) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (Nat.sqrt m : ℕ∞) ≤ dStar m r

/-- Theorem 1.1 (ii). -/
theorem dStar_upper_asymptotic (c ε : ℝ) (_hc : 0 < c) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
        ∃ d : ℕ, dStar m r = d ∧ (d : ℝ) ≤ (1 + ε) * (m / Real.log m)

/-- The last sentence of Theorem 1.1: `d*(m, r)` has order `m / log m`, uniformly for
`0 ≤ rᵢ ≤ c / m`, with implied constants that do not depend on `c`. -/
theorem dStar_order (c : ℝ) (_hc : 0 < c) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
        ∃ d : ℕ, dStar m r = d ∧ 1 / 10 ^ 18 * (m / Real.log m) ≤ (d : ℝ) ∧
          (d : ℝ) ≤ 2 * (m / Real.log m)

/-- Theorem 1.1 (iii) with `c₀ = 10⁻¹⁸`. -/
theorem hyperplane_cubature (m d : ℕ) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ≤ 1 / 10 ^ 18 * (m / Real.log m)) :
    ∃ μ : Measure (UnitAddTorus (Fin m)), IsProbabilityMeasure μ ∧ μ {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0

/-- Theorem 1.1 (iii) with a finitely supported measure, as Proposition 2.2 allows: positive
weights `w i` at points `x i` of the hyperplanes. -/
theorem hyperplane_cubature_finite (m d : ℕ) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ≤ 1 / 10 ^ 18 * (m / Real.log m)) :
    ∃ (N : ℕ) (x : Fin N → UnitAddTorus (Fin m)) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, ∃ j, x i j = 0) ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0

/-- Theorem 1.2 with `J = 2ᵃ` and `C₀ = 2¹⁷`. The expectation `𝔼 σ` is the average over all sign
vectors. Group `j` has weight `2ʲ` and `h j` signs. A group with `h j = 0` contributes `0`. -/
theorem weighted_sign_inequality (a : ℕ) (h : Fin (a + 1) → ℕ) (Δ : ℝ)
    (F : ((Σ j, Fin (h j)) → ℤˣ) → ℝ) (hF : WeightedDegreeLE h Δ F) (hnn : ∀ σ, 0 ≤ F σ) :
    𝔼 σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * groupSum h j σ ^ 2 / h j ≤
      2 ^ 17 * (Δ + 2 ^ a) * 𝔼 σ, F σ

/-- Theorem 1.3 (i), with the inequality `d*(m, r) ≤ sqm(m, r)`. -/
theorem sqm_upper_asymptotic (c ε : ℝ) (_hc : 0 < c) (hε : 0 < ε) :
    ∃ m₁ : ℕ, 2 * c < m₁ ∧ ∀ m : ℕ, m₁ ≤ m →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
        dStar m r ≤ sqm m r ∧
          ∃ d : ℕ, sqm m r = d ∧ (d : ℝ) ≤ (1 + ε) * (m / Real.log m)

/-- Theorem 1.3 (ii), for all radii `r ≥ 0`. -/
theorem sqm_lower_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) →
      ENNReal.ofReal ((1 - ε) * (m / Real.log m)) ≤ (sqm m r : ℝ≥0∞)

/-- Theorem 1.3 (iii): cost at most `111` for `m = 226` and all radii equal to `1/227`. -/
theorem sqm_226_le_111 : sqm 226 (fun _ => 1 / 227) ≤ 111

/-- Section 1.1: if `λ₁(v) > d*(m, r)`, then (1.3) is solvable for every start `φ`. -/
theorem clear_time_of_dStar_lt (m : ℕ) (r : Fin m → ℝ) (v : Fin m → ℤ)
    (h : dStar m r < lambda1 v) (φ : Fin m → ℝ) :
    ∃ t : ℝ, ∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖

/-- Corollary 1.4 (i) and (ii), with one `k₀(ξ)`. -/
theorem shifted_lonely_runners (ξ : ℝ) (hξ : 0 < ξ) (hξ' : ξ < 1 / 2) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ v : Fin k → ℤ, (∀ i, 0 < v i) →
      (ENNReal.ofReal ((1 / 2 + ξ) * (k / Real.log k)) < (lambda1 v : ℝ≥0∞) →
        ∀ φ : Fin k → ℝ, ∃ t : ℝ, ∀ i,
          1 / ((k : ℝ) + 1) < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) ∧
      ((∃ φ : Fin k → ℝ, ¬ ∃ t : ℝ, ∀ i,
          1 / ((k : ℝ) + 1) < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) →
        ∃ (N : ℕ) (w : Fin N → Fin k → ℤ), (1 / 2 - ξ) * k ≤ N ∧ LinearIndependent ℤ w ∧
          ∀ j, ∑ i, w j i * v i = 0 ∧
            (l1 (w j) : ℝ) ≤ (1 / 2 + ξ) * (k / Real.log k))

/-- Proposition 2.2 for `m = k + 1`: the statements (a), (b) and (c) are equivalent. -/
theorem positivity_criterion (k d : ℕ) (hd : d < k + 1) :
    List.TFAE [
      ∀ f : UnitAddTorus (Fin k) → ℝ, IsTrigPoly d f → (∀ x, 0 ≤ f x) → 0 ≤ supportFunctional f,
      ∃ μ : Measure (UnitAddTorus (Fin (k + 1))), IsProbabilityMeasure μ ∧
        μ {x | ∃ i, x i = 0} = 1 ∧
        ∀ n : Fin (k + 1) → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0,
      (d : ℕ∞) < dStar (k + 1) (fun _ => 0)]

/-- Proposition 2.2, last sentence, from (c): the bound holds for all radii `r ≥ 0`, and the
measure in (b) can be chosen finitely supported. -/
theorem positivity_criterion_supplement (m d : ℕ) (h : (d : ℕ∞) < dStar m (fun _ => 0)) :
    (∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → (d : ℕ∞) < dStar m r) ∧
      ∃ (N : ℕ) (x : Fin N → UnitAddTorus (Fin m)) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ (∀ i, ∃ j, x i j = 0) ∧
        ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0

/-- Proposition 2.3: the weights, property (b) of Proposition 2.2 for the explicit law, and the
bound `d*(m, r) ≥ d + 1` for all radii `r ≥ 0`. -/
theorem grid_cubature (d m : ℕ) (hd : 1 ≤ d) (hdm : d + 1 ≤ m)
    (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) :
    ((∀ j ≤ m, 0 ≤ gridWeight d m j) ∧ gridWeight d m 0 = 0 ∧
      ∑ j ∈ Finset.range (m + 1), gridWeight d m j = 1) ∧
    (IsProbabilityMeasure (gridLaw d m) ∧ gridLaw d m {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂gridLaw d m = 0) ∧
    ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r

/-- Proposition 4.7 for `m = k + 1`, with `δ = 5 · 10⁻¹⁸`. Here `2 ^ Nat.clog 2 d` is the least
power of two `J ≥ d`, so `Nat.clog 2 d + 1` is `L = 1 + log₂ J`. -/
theorem supportFunctional_ge (k d : ℕ) (hd : 1 ≤ d)
    (hdL : (d : ℝ) * (Nat.clog 2 d + 1) ≤ 5 / 10 ^ 18 * (k + 1))
    (f : UnitAddTorus (Fin k) → ℝ) (hf : IsTrigPoly d f) (hnn : ∀ x, 0 ≤ f x) :
    2 / 5 * ∫ x, f x ∂haar k ≤ supportFunctional f

/-- Proposition 5.3, as a bound for the least cost: condition (5.6) gives a square-minus-majorant
test for the radii `r` of cost at most `2B + M - 3`. -/
theorem harmonic_taper (m D B M : ℕ) (r : Fin m → ℝ) (hD : 1 ≤ D) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hG : 0 < taperGamma m D B) (hr : ∀ i, 0 < slabMin M (r i))
    (hc : ∑ i, slabCost D B (r i) ^ 2 / (M * slabMin M (r i)) <
      taperOmega D * taperGamma m D B ^ 2) :
    sqm m r ≤ ((2 * B + M - 3 : ℕ) : ℕ∞)

/-- The cubature behind Proposition 5.4 (ii): a probability measure on the points of `𝕋⁶` with
all coordinates in `{0, 1/4, 1/2, 3/4}` and some coordinate `0`, whose nontrivial Fourier
coefficients vanish through degree `3`. -/
theorem six_torus_cubature :
    ∃ μ : Measure (UnitAddTorus (Fin 6)), IsProbabilityMeasure μ ∧
      μ {x | (∃ i, x i = 0) ∧ ∀ i, 4 • x i = 0} = 1 ∧
      ∀ n : Fin 6 → ℤ, n ≠ 0 → l1 n ≤ 3 → ∫ x, mFourier n x ∂μ = 0

/-- Proposition 5.4 (i) to (iv), with (ii) for all radii `r ≥ 0`. -/
theorem dStar_small_values :
    (dStar 2 (fun _ => 0) = 2 ∧ dStar 3 (fun _ => 0) = 2) ∧
    (∀ r : Fin 6 → ℝ, (∀ i, 0 ≤ r i) → 4 ≤ dStar 6 r) ∧
    (dStar 6 (fun _ => 0) = 4 ∧ dStar 7 (fun _ => 0) = 4) ∧
    ((dStar 4 (fun _ => 0) = 2 ∨ dStar 4 (fun _ => 0) = 3) ∧
      (dStar 5 (fun _ => 0) = 2 ∨ dStar 5 (fun _ => 0) = 3))

/-- Theorem 5.5: `m' ≤ c m` further runners with speeds `u a`, radii `r' a` and starts `φ' a` can
be added without any arithmetic hypothesis on their speeds. -/
theorem sparse_extension (c ε ς : ℝ) (_hc : 0 < c) (hε : 0 < ε) (hς : 0 < ς) (hς' : ς < 1 / 2) :
    ∃ m₃ : ℕ, 2 * c < m₃ ∧ ∀ m : ℕ, m₃ ≤ m → ∀ v : Fin m → ℤ, (∀ i, 0 < v i) →
      ENNReal.ofReal ((1 + ε) * (m / Real.log m)) < (lambda1 v : ℝ≥0∞) →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) → ∀ φ : Fin m → ℝ,
      ∀ m' : ℕ, (m' : ℝ) ≤ c * m → ∀ u : Fin m' → ℤ, (∀ a, 0 < u a) →
      ∀ r' : Fin m' → ℝ, (∀ a, 0 ≤ r' a) → ∑ a, r' a ≤ 1 / 2 - ς → ∀ φ' : Fin m' → ℝ,
      ∃ t : ℝ, (∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) ∧
        ∀ a, r' a < ‖((u a * t + φ' a : ℝ) : UnitAddCircle)‖

end FourierDegreeThreshold
```

## License and provenance

The [MIT license](LICENSE) covers this package's code, build configuration
and documentation, including this README. The separately hosted paper is
outside this grant.
