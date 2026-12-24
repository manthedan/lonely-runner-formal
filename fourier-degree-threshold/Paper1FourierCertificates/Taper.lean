module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Data.Rat.Floor

/-! # The numerical condition of Proposition 5.3 at `m = 226`

These are the quantities of Section 5.1, over `ℚ`, and the exact check of condition (5.6) for
`r = 1/227` and `(D, B, M) = (9, 50, 14)`. Proposition 5.3 itself, which turns the condition into a
test of cost at most `2B + M - 3`, is proved in `Paper1FourierCertificates.HarmonicTaper`. -/

@[expose] public section

namespace Paper1.Taper

open Finset

/-- `H_D = ∑_{j ≤ D} 1/j`. -/
def H (D : ℕ) : ℚ := ∑ j ∈ Icc 1 D, 1 / (j : ℚ)

/-- `p_j = 1 / (j H_D)`. -/
def p (D j : ℕ) : ℚ := 1 / (j * H D)

/-- `Ω = 1 + ½ ∑_{j ≤ D} p_j²`. -/
def Omega (D : ℕ) : ℚ := 1 + 1 / 2 * ∑ j ∈ Icc 1 D, p D j ^ 2

/-- `Γ = B - m / (2 H_D Ω)`. -/
def Gam (m D B : ℕ) : ℚ := B - m / (2 * H D * Omega D)

/-- `𝔠 = ∑_{j ≤ D} p_j (j + 20 B j² r²)`. -/
def slabC (D B : ℕ) (r : ℚ) : ℚ := ∑ j ∈ Icc 1 D, p D j * (j + B * (20 * j ^ 2 * r ^ 2))

/-- `ϖ = 1 - 4 (M² - 1) r²`. -/
def slabMin (M : ℕ) (r : ℚ) : ℚ := 1 - 4 * ((M : ℚ) ^ 2 - 1) * r ^ 2

/-- The hypotheses of Proposition 5.3 for equal radii `r`. -/
def Admissible (m D B M : ℕ) (r : ℚ) : Prop :=
  0 < Gam m D B ∧ 0 < slabMin M r ∧
    ∑ _i : Fin m, slabC D B r ^ 2 / (M * slabMin M r) < Omega D * Gam m D B ^ 2

/-- The cost bound `2B + M - 3` of Proposition 5.3. -/
def cost (B M : ℕ) : ℕ := 2 * B + M - 3

theorem H_nine : H 9 = 7129 / 2520 := by
  simp only [H]; norm_num [Finset.sum_Icc_succ_top]

theorem Omega_nine : Omega 9 = 111423423 / 101645282 := by
  simp only [Omega, p, H_nine]; norm_num [Finset.sum_Icc_succ_top]

theorem slabC_val : slabC 9 50 (1 / 227) = 2520 / 7129 * (9 + 45000 / 51529) := by
  simp only [slabC, p, H_nine]; norm_num [Finset.sum_Icc_succ_top]

theorem slabMin_val : slabMin 14 (1 / 227) = 50749 / 51529 := by
  norm_num [slabMin]

/-- The left side of (5.6) is `199.6515…`. -/
theorem lhs_bounds : 1996515 / 10000 < (226 : ℚ) * slabC 9 50 (1 / 227) ^ 2 /
      (14 * slabMin 14 (1 / 227)) ∧
    (226 : ℚ) * slabC 9 50 (1 / 227) ^ 2 / (14 * slabMin 14 (1 / 227)) < 1996516 / 10000 := by
  rw [slabC_val, slabMin_val]; norm_num

/-- The right side of (5.6) is `201.6050…`. -/
theorem rhs_bounds : 2016050 / 10000 < Omega 9 * Gam 226 9 50 ^ 2 ∧
    Omega 9 * Gam 226 9 50 ^ 2 < 2016051 / 10000 := by
  rw [Gam, Omega_nine, H_nine]; norm_num

/-- `Γ = 13.5614…`. -/
theorem Gam_bounds : 135614 / 10000 < Gam 226 9 50 ∧ Gam 226 9 50 < 135615 / 10000 := by
  rw [Gam, Omega_nine, H_nine]; norm_num

/-- The hypotheses of Proposition 5.3 hold at `m = 226`, `r = 1/227`, `(D, B, M) = (9, 50, 14)`. -/
theorem admissible_226 : Admissible 226 9 50 14 (1 / 227) := by
  refine ⟨by linarith [Gam_bounds.1], by rw [slabMin_val]; norm_num, ?_⟩
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
  have h₁ := lhs_bounds.2
  have h₂ := rhs_bounds.1
  push_cast
  linarith

/-- The cost at these parameters is `111 ≤ 113 = 226 / 2`. -/
theorem cost_226 : cost 50 14 = 111 ∧ cost 50 14 ≤ 226 / 2 := by decide

end Paper1.Taper
