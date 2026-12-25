module

public import Paper3RiffordArrival.Polynomials
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Paper3RiffordArrival.Certificates1
import Paper3RiffordArrival.Certificates2
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lemma 4.1

The two quadrature inequalities (4.2) and (4.3), for the functions `φ` and `ψ` of Section 4.1. The
six polynomial certificates are in `Certificates1` and `Certificates2`; here they are applied to the
sums over `j ≥ 1`. An index `j : ℕ` below stands for `j + 1` in the manuscript.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Finset

/-- `φ(u) = 60 u² (1 - u)³` on `[0, 1]`, and `0` elsewhere. -/
def phi (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then 60 * u ^ 2 * (1 - u) ^ 3 else 0

/-- `ψ(u) = (1 - u)⁴ (1 + 8 u)` on `[0, 1]`, and `0` elsewhere. -/
def psi (u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ 1 then (1 - u) ^ 4 * (1 + 8 * u) else 0

theorem phi_eq {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 1) : phi u = 60 * u ^ 2 * (1 - u) ^ 3 :=
  ite_eq_left ⟨h, h'⟩

theorem psi_eq {u : ℝ} (h : 0 ≤ u) (h' : u ≤ 1) : psi u = (1 - u) ^ 4 * (1 + 8 * u) :=
  ite_eq_left ⟨h, h'⟩

theorem phi_of_one_le {u : ℝ} (h : 1 ≤ u) : phi u = 0 := by
  unfold phi
  split_ifs with h'
  · rw [le_antisymm h'.2 h]; norm_num
  · rfl

theorem psi_of_one_le {u : ℝ} (h : 1 ≤ u) : psi u = 0 := by
  unfold psi
  split_ifs with h'
  · rw [le_antisymm h'.2 h]; norm_num
  · rfl

/-- Equation (4.1): `φ` is a probability density on `[0, 1]`. -/
theorem integral_phi : ∫ u in (0 : ℝ)..1, phi u = 1 := by
  have h : ∫ u in (0 : ℝ)..1, phi u =
      ∫ u in (0 : ℝ)..1, (60 * u ^ 2 - 180 * u ^ 3 + 180 * u ^ 4 - 60 * u ^ 5) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [phi_eq hu.1 hu.2]
    ring
  rw [h, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => 20 * u ^ 3 - 45 * u ^ 4 + 36 * u ^ 5 - 10 * u ^ 6) (fun u _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have := (((hasDerivAt_pow 3 u).const_mul 20).sub ((hasDerivAt_pow 4 u).const_mul 45)).add
      ((hasDerivAt_pow 5 u).const_mul 36) |>.sub ((hasDerivAt_pow 6 u).const_mul 10)
    convert this using 1
    norm_num
    ring

/-- Equation (4.1): `I = ∫₀¹ u² ψ(u) du = 4 / 105`. -/
theorem integral_sq_psi : ∫ u in (0 : ℝ)..1, u ^ 2 * psi u = 4 / 105 := by
  have h : ∫ u in (0 : ℝ)..1, u ^ 2 * psi u =
      ∫ u in (0 : ℝ)..1, (u ^ 2 + 4 * u ^ 3 - 26 * u ^ 4 + 44 * u ^ 5 - 31 * u ^ 6 + 8 * u ^ 7) := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    simp only [psi_eq hu.1 hu.2]
    ring
  rw [h, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ => 1 / 3 * u ^ 3 + u ^ 4 - 26 / 5 * u ^ 5 + 22 / 3 * u ^ 6 - 31 / 7 * u ^ 7
      + u ^ 8) (fun u _ => ?_) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · norm_num
  · have := ((((hasDerivAt_pow 3 u).const_mul (1 / 3)).add (hasDerivAt_pow 4 u)).sub
      ((hasDerivAt_pow 5 u).const_mul (26 / 5))).add ((hasDerivAt_pow 6 u).const_mul (22 / 3))
      |>.sub ((hasDerivAt_pow 7 u).const_mul (31 / 7)) |>.add (hasDerivAt_pow 8 u)
    convert this using 1
    norm_num
    ring

/-! ### Reduction to finite sums -/

theorem tsum_phi {y e : ℝ} {M : ℕ} (hy : 0 < y) (he : 0 ≤ 1 + e) (h : M + e ≤ y)
    (h' : y ≤ M + 1 + e) :
    ∑' j : ℕ, phi ((j + 1 + e) / y) = (∑ j ∈ range M, term1 (j + 1 + e) y) / y ^ 5 := by
  rw [tsum_eq_sum (s := range M), sum_div]
  · refine sum_congr rfl fun j hj => ?_
    have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp hj
    rw [phi_eq (div_nonneg (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]) hy.le)
      ((div_le_one hy).mpr (by linarith)), term1]
    field_simp
  · intro j hj
    have hj' : (M : ℝ) ≤ j := by exact_mod_cast not_lt.mp (mt mem_range.mpr hj)
    exact phi_of_one_le ((one_le_div hy).mpr (by linarith))

theorem tsum_psi {y e : ℝ} {M : ℕ} (hy : 0 < y) (he : 0 ≤ 1 + e) (h : M + e ≤ y)
    (h' : y ≤ M + 1 + e) :
    ∑' j : ℕ, (j + 1 + e) ^ 2 * psi ((j + 1 + e) / y) =
      (∑ j ∈ range M, term2 (j + 1 + e) y) / y ^ 5 := by
  rw [tsum_eq_sum (s := range M), sum_div]
  · refine sum_congr rfl fun j hj => ?_
    have hj' : (j : ℝ) + 1 ≤ M := by exact_mod_cast mem_range.mp hj
    rw [psi_eq (div_nonneg (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]) hy.le)
      ((div_le_one hy).mpr (by linarith)), term2]
    field_simp
  · intro j hj
    have hj' : (M : ℝ) ≤ j := by exact_mod_cast not_lt.mp (mt mem_range.mpr hj)
    rw [psi_of_one_le ((one_le_div hy).mpr (by linarith)), mul_zero]

theorem exists_ratio {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ a = b * s := by
  rcases ha.eq_or_lt with rfl | h
  · exact ⟨0, le_rfl, zero_le_one, by simp⟩
  · have hb := h.trans_le hab
    exact ⟨a / b, by positivity, (div_le_one hb).mpr hab, by field_simp⟩

/-- The upper limits of the two sums, and the parametrization (4.4) of the three regions. -/
theorem regions {x y : ℝ} (y₀ : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 8) (hy : y₀ + 1 ≤ y) :
    ∃ (N : ℕ) (q s : ℝ), 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧ x = q / 8 ∧
      ((y = (y₀ + 1) + N + q / 8 * s ∧ ((N + y₀ : ℕ) : ℝ) + x ≤ y ∧ y ≤ (N + y₀ : ℕ) + 1 + x ∧
          ((N + y₀ + 1 : ℕ) : ℝ) + -x ≤ y ∧ y ≤ (N + y₀ + 1 : ℕ) + 1 + -x) ∨
        (y = (y₀ + 1) + N + (q / 8 + (1 - 2 * (q / 8)) * s) ∧
          ((N + y₀ + 1 : ℕ) : ℝ) + x ≤ y ∧ y ≤ (N + y₀ + 1 : ℕ) + 1 + x ∧
          ((N + y₀ + 1 : ℕ) : ℝ) + -x ≤ y ∧ y ≤ (N + y₀ + 1 : ℕ) + 1 + -x) ∨
        (y = (y₀ + 1) + N + (1 - q / 8 * s) ∧
          ((N + y₀ + 1 : ℕ) : ℝ) + x ≤ y ∧ y ≤ (N + y₀ + 1 : ℕ) + 1 + x ∧
          ((N + y₀ + 2 : ℕ) : ℝ) + -x ≤ y ∧ y ≤ (N + y₀ + 2 : ℕ) + 1 + -x)) := by
  have hz : 0 ≤ y - (y₀ + 1) := by linarith
  have h1 := Nat.floor_le hz
  have h2 := Nat.lt_floor_add_one (y - (y₀ + 1))
  generalize ⌊y - (y₀ + 1)⌋₊ = N at h1 h2
  obtain ⟨θ, rfl⟩ : ∃ θ, y = (y₀ + 1) + N + θ := ⟨y - (y₀ + 1) - N, by ring⟩
  push_cast
  rcases le_total θ x with h | h
  · obtain ⟨s, hs, hs', e⟩ := exists_ratio (a := θ) (b := x) (by linarith) h
    refine ⟨N, 8 * x, s, by linarith, by linarith, hs, hs', by ring, Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [e]; ring
    all_goals linarith
  rcases le_total θ (1 - x) with h' | h'
  · obtain ⟨s, hs, hs', e⟩ := exists_ratio (a := θ - x) (b := 1 - 2 * x) (by linarith) (by linarith)
    refine ⟨N, 8 * x, s, by linarith, by linarith, hs, hs', by ring,
      Or.inr (Or.inl ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
    · linear_combination e
    all_goals linarith
  · obtain ⟨s, hs, hs', e⟩ := exists_ratio (a := 1 - θ) (b := x) (by linarith) (by linarith)
    refine ⟨N, 8 * x, s, by linarith, by linarith, hs, hs', by ring,
      Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
    · linear_combination -e
    all_goals linarith

/-! ### The two inequalities -/

theorem le_of_defect1 {x y : ℝ} {a b : ℕ} (hy : 0 < y) (hx : 0 ≤ x) (hx' : x ≤ 1 / 8)
    (h1 : a + x ≤ y) (h2 : y ≤ a + 1 + x) (h3 : b + -x ≤ y) (h4 : y ≤ b + 1 + -x)
    (h : 0 ≤ defect1 y x a b) :
    1 / 2 * (∑' j : ℕ, phi ((j + 1 + x) / y) + ∑' j : ℕ, phi ((j + 1 + -x) / y)) ≤ y := by
  rw [tsum_phi hy (by linarith) h1 h2, tsum_phi hy (by linarith) h3 h4, ← add_div, ← mul_div_assoc,
    div_le_iff₀ (by positivity)]
  rw [defect1_eq] at h
  linarith [show y * y ^ 5 = y ^ 6 by ring]

theorem le_of_defect2 {x y : ℝ} {a b : ℕ} (hy : 0 < y) (hx : 0 ≤ x) (hx' : x ≤ 1 / 8)
    (h1 : a + x ≤ y) (h2 : y ≤ a + 1 + x) (h3 : b + -x ≤ y) (h4 : y ≤ b + 1 + -x)
    (h : 0 ≤ defect2 y x a b) :
    4 / 105 * y ^ 3 - x ^ 2 ≤ 1 / 2 * (∑' j : ℕ, (j + 1 + x) ^ 2 * psi ((j + 1 + x) / y) +
      ∑' j : ℕ, (j + 1 + -x) ^ 2 * psi ((j + 1 + -x) / y)) := by
  rw [tsum_psi hy (by linarith) h1 h2, tsum_psi hy (by linarith) h3 h4, ← add_div, ← mul_div_assoc,
    le_div_iff₀ (by positivity)]
  rw [defect2_eq] at h
  linarith [show (4 / 105 * y ^ 3 - x ^ 2) * y ^ 5 = 4 / 105 * y ^ 8 - x ^ 2 * y ^ 5 by ring]

/-- **Lemma 4.1, inequality (4.2).** -/
theorem quadrature_upper {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 8) (hy : 0 < y) :
    1 / 2 * (∑' j : ℕ, phi ((j + 1 + x) / y) + ∑' j : ℕ, phi ((j + 1 + -x) / y)) ≤ y := by
  rcases lt_or_ge y 1 with h1 | h1
  · -- only the first term of the second sum can be nonzero
    have hA : ∑' j : ℕ, phi ((j + 1 + x) / y) = 0 := by
      refine (tsum_congr fun j => phi_of_one_le ((one_le_div hy).mpr ?_)).trans tsum_zero
      linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have hB : ∑' j : ℕ, phi ((j + 1 + -x) / y) = phi ((1 - x) / y) := by
      rw [tsum_eq_single 0]
      · simp [sub_eq_add_neg]
      · intro j hj
        have : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
        exact phi_of_one_le ((one_le_div hy).mpr (by linarith))
    rw [hA, hB]
    rcases le_total 1 ((1 - x) / y) with h2 | h2
    · rw [phi_of_one_le h2]; linarith
    · have h3 : 7 / 8 ≤ (1 - x) / y := by rw [le_div_iff₀ hy]; linarith
      have h4 : 1 - x ≤ y := (div_le_one hy).mp h2
      generalize (1 - x) / y = u at h2 h3
      rw [phi_eq (by linarith) h2]
      have h5 : (1 - u) ^ 3 ≤ (1 / 8) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h6 : u ^ 2 ≤ 1 := pow_le_one₀ (by linarith) h2
      nlinarith [pow_nonneg (sub_nonneg.mpr h2) 3]
  · obtain ⟨N, q, s, hq, hq', hs, hs', rfl, h⟩ := regions (y := y) 0 hx hx' (by simpa using h1)
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    rcases h with ⟨e, a1, a2, a3, a4⟩ | ⟨e, a1, a2, a3, a4⟩ | ⟨e, a1, a2, a3, a4⟩
    · refine le_of_defect1 hy hx hx' a1 a2 a3 a4 ?_
      convert cert1A hN hq hq' hs hs' using 2
      · rw [e]; norm_num
      push_cast; ring
    · refine le_of_defect1 hy hx hx' a1 a2 a3 a4 ?_
      convert cert1B hN hq hq' hs hs' using 2
      · rw [e]; norm_num
      all_goals push_cast; ring
    · refine le_of_defect1 hy hx hx' a1 a2 a3 a4 ?_
      convert cert1C hN hq hq' hs hs' using 2
      · rw [e]; norm_num
      all_goals push_cast; ring

/-- **Lemma 4.1, inequality (4.3)**, with `I = 4 / 105`. -/
theorem quadrature_lower {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 8) (hy : 8 ≤ y) :
    4 / 105 * y ^ 3 - x ^ 2 ≤ 1 / 2 * (∑' j : ℕ, (j + 1 + x) ^ 2 * psi ((j + 1 + x) / y) +
      ∑' j : ℕ, (j + 1 + -x) ^ 2 * psi ((j + 1 + -x) / y)) := by
  have hy0 : 0 < y := by linarith
  obtain ⟨N, q, s, hq, hq', hs, hs', rfl, h⟩ := regions (y := y) 7 hx hx' (by norm_num; exact hy)
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  rcases h with ⟨e, a1, a2, a3, a4⟩ | ⟨e, a1, a2, a3, a4⟩ | ⟨e, a1, a2, a3, a4⟩
  · refine le_of_defect2 hy0 hx hx' a1 a2 a3 a4 ?_
    convert cert2A hN hq hq' hs hs' using 2
    · rw [e]; norm_num
    all_goals push_cast; ring
  · refine le_of_defect2 hy0 hx hx' a1 a2 a3 a4 ?_
    convert cert2B hN hq hq' hs hs' using 2
    · rw [e]; norm_num
    all_goals push_cast; ring
  · refine le_of_defect2 hy0 hx hx' a1 a2 a3 a4 ?_
    convert cert2C hN hq hq' hs hs' using 2
    · rw [e]; norm_num
    all_goals push_cast; ring

end Paper3
