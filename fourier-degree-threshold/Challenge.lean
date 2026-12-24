module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Basic.Real.ENatENNReal
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic

@[expose] public section
noncomputable section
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
      dStar m r = d ∧ IsTrigPoly d P ∧ IsTest r P := by sorry

/-- Theorem 1.1 (i) with `c₀ = 10⁻¹⁸`, for all radii `r ≥ 0`. -/
theorem dStar_lower_bound (m : ℕ) (hm : 2 ≤ m) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    ENNReal.ofReal (1 / 10 ^ 18 * (m / Real.log m)) ≤ (dStar m r : ℝ≥0∞) := by sorry

/-- A consequence of Proposition 2.3: `d*(m, r) ≥ ⌊√m⌋` for all radii `r ≥ 0`. -/
theorem sqrt_le_dStar (m : ℕ) (hm : 1 ≤ m) (r : Fin m → ℝ) (hr : ∀ i, 0 ≤ r i) :
    (Nat.sqrt m : ℕ∞) ≤ dStar m r := by sorry

/-- Theorem 1.1 (ii). -/
theorem dStar_upper_asymptotic (c ε : ℝ) (_hc : 0 < c) (hε : 0 < ε) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
        ∃ d : ℕ, dStar m r = d ∧ (d : ℝ) ≤ (1 + ε) * (m / Real.log m) := by sorry

/-- The last sentence of Theorem 1.1: `d*(m, r)` has order `m / log m`, uniformly for
`0 ≤ rᵢ ≤ c / m`, with implied constants that do not depend on `c`. -/
theorem dStar_order (c : ℝ) (_hc : 0 < c) :
    ∃ m₀ : ℕ, 2 * c < m₀ ∧ ∀ m : ℕ, m₀ ≤ m →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
        ∃ d : ℕ, dStar m r = d ∧ 1 / 10 ^ 18 * (m / Real.log m) ≤ (d : ℝ) ∧
          (d : ℝ) ≤ 2 * (m / Real.log m) := by sorry

/-- Theorem 1.1 (iii) with `c₀ = 10⁻¹⁸`. -/
theorem hyperplane_cubature (m d : ℕ) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ≤ 1 / 10 ^ 18 * (m / Real.log m)) :
    ∃ μ : Measure (UnitAddTorus (Fin m)), IsProbabilityMeasure μ ∧ μ {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0 := by sorry

/-- Theorem 1.1 (iii) with a finitely supported measure, as Proposition 2.2 allows: positive
weights `w i` at points `x i` of the hyperplanes. -/
theorem hyperplane_cubature_finite (m d : ℕ) (hm : 2 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ≤ 1 / 10 ^ 18 * (m / Real.log m)) :
    ∃ (N : ℕ) (x : Fin N → UnitAddTorus (Fin m)) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ (∀ i, ∃ j, x i j = 0) ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0 := by sorry

/-- Theorem 1.2 with `J = 2ᵃ` and `C₀ = 2¹⁷`. The expectation `𝔼 σ` is the average over all sign
vectors. Group `j` has weight `2ʲ` and `h j` signs. A group with `h j = 0` contributes `0`. -/
theorem weighted_sign_inequality (a : ℕ) (h : Fin (a + 1) → ℕ) (Δ : ℝ)
    (F : ((Σ j, Fin (h j)) → ℤˣ) → ℝ) (hF : WeightedDegreeLE h Δ F) (hnn : ∀ σ, 0 ≤ F σ) :
    𝔼 σ, F σ * ∑ j : Fin (a + 1), 2 ^ (j : ℕ) * groupSum h j σ ^ 2 / h j ≤
      2 ^ 17 * (Δ + 2 ^ a) * 𝔼 σ, F σ := by sorry

/-- Theorem 1.3 (i), with the inequality `d*(m, r) ≤ sqm(m, r)`. -/
theorem sqm_upper_asymptotic (c ε : ℝ) (_hc : 0 < c) (hε : 0 < ε) :
    ∃ m₁ : ℕ, 2 * c < m₁ ∧ ∀ m : ℕ, m₁ ≤ m →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) →
        dStar m r ≤ sqm m r ∧
          ∃ d : ℕ, sqm m r = d ∧ (d : ℝ) ≤ (1 + ε) * (m / Real.log m) := by sorry

/-- Theorem 1.3 (ii), for all radii `r ≥ 0`. -/
theorem sqm_lower_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ m₂ : ℕ, ∀ m : ℕ, m₂ ≤ m → ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) →
      ENNReal.ofReal ((1 - ε) * (m / Real.log m)) ≤ (sqm m r : ℝ≥0∞) := by sorry

/-- Theorem 1.3 (iii): cost at most `111` for `m = 226` and all radii equal to `1/227`. -/
theorem sqm_226_le_111 : sqm 226 (fun _ => 1 / 227) ≤ 111 := by sorry

/-- Section 1.1: if `λ₁(v) > d*(m, r)`, then (1.3) is solvable for every start `φ`. -/
theorem clear_time_of_dStar_lt (m : ℕ) (r : Fin m → ℝ) (v : Fin m → ℤ)
    (h : dStar m r < lambda1 v) (φ : Fin m → ℝ) :
    ∃ t : ℝ, ∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖ := by sorry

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
            (l1 (w j) : ℝ) ≤ (1 / 2 + ξ) * (k / Real.log k)) := by sorry

/-- Proposition 2.2 for `m = k + 1`: the statements (a), (b) and (c) are equivalent. -/
theorem positivity_criterion (k d : ℕ) (hd : d < k + 1) :
    List.TFAE [
      ∀ f : UnitAddTorus (Fin k) → ℝ, IsTrigPoly d f → (∀ x, 0 ≤ f x) → 0 ≤ supportFunctional f,
      ∃ μ : Measure (UnitAddTorus (Fin (k + 1))), IsProbabilityMeasure μ ∧
        μ {x | ∃ i, x i = 0} = 1 ∧
        ∀ n : Fin (k + 1) → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂μ = 0,
      (d : ℕ∞) < dStar (k + 1) (fun _ => 0)] := by sorry

/-- Proposition 2.2, last sentence, from (c): the bound holds for all radii `r ≥ 0`, and the
measure in (b) can be chosen finitely supported. -/
theorem positivity_criterion_supplement (m d : ℕ) (h : (d : ℕ∞) < dStar m (fun _ => 0)) :
    (∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → (d : ℕ∞) < dStar m r) ∧
      ∃ (N : ℕ) (x : Fin N → UnitAddTorus (Fin m)) (w : Fin N → ℝ), (∀ i, 0 < w i) ∧
        ∑ i, w i = 1 ∧ (∀ i, ∃ j, x i j = 0) ∧
        ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∑ i, (w i : ℂ) * mFourier n (x i) = 0 := by sorry

/-- Proposition 2.3: the weights, property (b) of Proposition 2.2 for the explicit law, and the
bound `d*(m, r) ≥ d + 1` for all radii `r ≥ 0`. -/
theorem grid_cubature (d m : ℕ) (hd : 1 ≤ d) (hdm : d + 1 ≤ m)
    (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) :
    ((∀ j ≤ m, 0 ≤ gridWeight d m j) ∧ gridWeight d m 0 = 0 ∧
      ∑ j ∈ Finset.range (m + 1), gridWeight d m j = 1) ∧
    (IsProbabilityMeasure (gridLaw d m) ∧ gridLaw d m {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂gridLaw d m = 0) ∧
    ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i) → ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r := by sorry

/-- Proposition 4.7 for `m = k + 1`, with `δ = 5 · 10⁻¹⁸`. Here `2 ^ Nat.clog 2 d` is the least
power of two `J ≥ d`, so `Nat.clog 2 d + 1` is `L = 1 + log₂ J`. -/
theorem supportFunctional_ge (k d : ℕ) (hd : 1 ≤ d)
    (hdL : (d : ℝ) * (Nat.clog 2 d + 1) ≤ 5 / 10 ^ 18 * (k + 1))
    (f : UnitAddTorus (Fin k) → ℝ) (hf : IsTrigPoly d f) (hnn : ∀ x, 0 ≤ f x) :
    2 / 5 * ∫ x, f x ∂haar k ≤ supportFunctional f := by sorry

/-- Proposition 5.3, as a bound for the least cost: condition (5.6) gives a square-minus-majorant
test for the radii `r` of cost at most `2B + M - 3`. -/
theorem harmonic_taper (m D B M : ℕ) (r : Fin m → ℝ) (hD : 1 ≤ D) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hG : 0 < taperGamma m D B) (hr : ∀ i, 0 < slabMin M (r i))
    (hc : ∑ i, slabCost D B (r i) ^ 2 / (M * slabMin M (r i)) <
      taperOmega D * taperGamma m D B ^ 2) :
    sqm m r ≤ ((2 * B + M - 3 : ℕ) : ℕ∞) := by sorry

/-- The cubature behind Proposition 5.4 (ii): a probability measure on the points of `𝕋⁶` with
all coordinates in `{0, 1/4, 1/2, 3/4}` and some coordinate `0`, whose nontrivial Fourier
coefficients vanish through degree `3`. -/
theorem six_torus_cubature :
    ∃ μ : Measure (UnitAddTorus (Fin 6)), IsProbabilityMeasure μ ∧
      μ {x | (∃ i, x i = 0) ∧ ∀ i, 4 • x i = 0} = 1 ∧
      ∀ n : Fin 6 → ℤ, n ≠ 0 → l1 n ≤ 3 → ∫ x, mFourier n x ∂μ = 0 := by sorry

/-- Proposition 5.4 (i) to (iv), with (ii) for all radii `r ≥ 0`. -/
theorem dStar_small_values :
    (dStar 2 (fun _ => 0) = 2 ∧ dStar 3 (fun _ => 0) = 2) ∧
    (∀ r : Fin 6 → ℝ, (∀ i, 0 ≤ r i) → 4 ≤ dStar 6 r) ∧
    (dStar 6 (fun _ => 0) = 4 ∧ dStar 7 (fun _ => 0) = 4) ∧
    ((dStar 4 (fun _ => 0) = 2 ∨ dStar 4 (fun _ => 0) = 3) ∧
      (dStar 5 (fun _ => 0) = 2 ∨ dStar 5 (fun _ => 0) = 3)) := by sorry

/-- Theorem 5.5: `m' ≤ c m` further runners with speeds `u a`, radii `r' a` and starts `φ' a` can
be added without any arithmetic hypothesis on their speeds. -/
theorem sparse_extension (c ε ς : ℝ) (_hc : 0 < c) (hε : 0 < ε) (hς : 0 < ς) (hς' : ς < 1 / 2) :
    ∃ m₃ : ℕ, 2 * c < m₃ ∧ ∀ m : ℕ, m₃ ≤ m → ∀ v : Fin m → ℤ, (∀ i, 0 < v i) →
      ENNReal.ofReal ((1 + ε) * (m / Real.log m)) < (lambda1 v : ℝ≥0∞) →
      ∀ r : Fin m → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ c / m) → ∀ φ : Fin m → ℝ,
      ∀ m' : ℕ, (m' : ℝ) ≤ c * m → ∀ u : Fin m' → ℤ, (∀ a, 0 < u a) →
      ∀ r' : Fin m' → ℝ, (∀ a, 0 ≤ r' a) → ∑ a, r' a ≤ 1 / 2 - ς → ∀ φ' : Fin m' → ℝ,
      ∃ t : ℝ, (∀ i, r i < ‖((v i * t + φ i : ℝ) : UnitAddCircle)‖) ∧
        ∀ a, r' a < ‖((u a * t + φ' a : ℝ) : UnitAddCircle)‖ := by sorry

end FourierDegreeThreshold
