module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Data.ENat.Lattice

/-!
# Definitions from Paper 1

Paper 1 is `paper/fourier-degree-theta-m-over-log-m/manuscript.tex`. Everything here is stated with
Mathlib's torus `UnitAddTorus (Fin m) = (Fin m → ℝ / ℤ)`, its characters
`UnitAddTorus.mFourier n x = e(n · x)` and its Fourier coefficients `UnitAddTorus.mFourierCoeff`.
The norm on `UnitAddCircle = ℝ / ℤ` is the distance to the nearest integer
(`UnitAddCircle.norm_eq : ‖(x : UnitAddCircle)‖ = |x - round x|`).
-/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus

/-- The Haar probability measure on `𝕋ᵐ`. -/
abbrev haar (m : ℕ) : Measure (UnitAddTorus (Fin m)) :=
  Measure.pi fun _ => AddCircle.haarAddCircle

/-- The length `|n|₁ = ∑ |nᵢ|` of a frequency. -/
def l1 {m : ℕ} (n : Fin m → ℤ) : ℕ := ∑ i, (n i).natAbs

/-- The size `|supp n|` of the support of a frequency. -/
def suppCard {m : ℕ} (n : Fin m → ℤ) : ℕ := (Finset.univ.filter fun i => n i ≠ 0).card

/-- Complex linear combinations of the characters `e(n · x)` with `|n|₁ ≤ d`. -/
def trigSpan (m d : ℕ) : Submodule ℂ (UnitAddTorus (Fin m) → ℂ) :=
  Submodule.span ℂ ((fun n : Fin m → ℤ => ⇑(mFourier n)) '' {n | l1 n ≤ d})

/-- `P` is a real trigonometric polynomial on `𝕋ᵐ` of total degree at most `d`. -/
def IsTrigPoly {m : ℕ} (d : ℕ) (P : UnitAddTorus (Fin m) → ℝ) : Prop :=
  (fun x => (P x : ℂ)) ∈ trigSpan m d

/-- Equation (1.1): `P` has positive mean and is nonpositive on every slab `‖xᵢ‖ ≤ rᵢ`. -/
structure IsTest {m : ℕ} (r : Fin m → ℝ) (P : UnitAddTorus (Fin m) → ℝ) : Prop where
  mean_pos : 0 < ∫ x, P x ∂haar m
  nonpos : ∀ x, (∃ i, ‖x i‖ ≤ r i) → P x ≤ 0

/-- `d*(m, r)`: the least degree of a test for the radii `r` (`⊤` if there were none). -/
def dStar (m : ℕ) (r : Fin m → ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ P : UnitAddTorus (Fin m) → ℝ, IsTrigPoly d P ∧ IsTest r P), (d : ℕ∞)

/-- Equation (2.2): `γ_{m,s} = (-1)ˢ / C(m-1, s)`. -/
def gamma (m s : ℕ) : ℚ := (-1) ^ s / ((m - 1).choose s : ℚ)

/-- Equation (2.3): `Λ_m(f) = ∑ₙ f̂(n) γ_{m,|supp n|}` for `f` on `𝕋ᵏ` with `k = m - 1`. -/
def Lam {k : ℕ} (f : UnitAddTorus (Fin k) → ℝ) : ℂ :=
  ∑ᶠ n : Fin k → ℤ, mFourierCoeff (fun x => (f x : ℂ)) n * (gamma (k + 1) (suppCard n) : ℂ)

/-- `a_s(f)`: the sum of the Fourier coefficients `f̂(n)` with `|supp n| = s`. -/
def supportSum {k : ℕ} (s : ℕ) (f : UnitAddTorus (Fin k) → ℝ) : ℂ :=
  ∑ᶠ n : Fin k → ℤ, mFourierCoeff (fun x => (f x : ℂ)) n * (if suppCard n = s then 1 else 0)

/-- `u(x) = cos 2πx` on `ℝ / ℤ`. -/
def u (x : UnitAddCircle) : ℝ := (AddCircle.fourier 1 x).re

theorem u_coe (x : ℝ) : u (x : UnitAddCircle) = Real.cos (2 * Real.pi * x) := by
  rw [u, AddCircle.fourier_coe_apply]
  have : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * x / ((1 : ℝ) : ℂ) : ℂ)
      = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

end Paper1
