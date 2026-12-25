module

public import Paper3RiffordArrival.Outliers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Proposition 4.11: the outlier formula fails beyond `B = 2 + 1 / k`

Let `B = (1 + 2 / k) ^ m`. If `2 + 1 / k < B < 2 + 3 / k`, the first outlier `(k + 2) / z` of the
construction for Theorem 1.8 is near its start for the second time when the outliers release the
arrival, and this visit reaches beyond `B`. So the supremum of `τ` is larger than `B / (k + 1)`.

There are infinitely many such pairs `(k, m)`: for every `m ≥ 3` let `k + 1` be the least number with
`(1 + 2 / (k + 1)) ^ m ≤ 2 + 1 / (k + 1)`.
-/

public section
noncomputable section

namespace Paper3

open Set

/-! ### The second visit of the first outlier -/

section

variable {k m : ℕ} [NeZero k]

omit [NeZero k] in
/-- The hypotheses of Proposition 4.11 force `k ≥ 3` and `m ≥ 1`. -/
private theorem overrun_dims (hmk : m < k) (hL : 2 + 1 / (k : ℝ) < (1 + 2 / (k : ℝ)) ^ m)
    (hU : (1 + 2 / (k : ℝ)) ^ m < 2 + 3 / k) : 3 ≤ k ∧ 1 ≤ m := by
  have hm : 1 ≤ m := by
    by_contra! h
    have : (0 : ℝ) ≤ 1 / k := by positivity
    rw [show m = 0 by omega, pow_zero] at hL
    linarith
  refine ⟨?_, hm⟩
  by_contra! h
  obtain rfl : k = 2 := by omega
  obtain rfl : m = 1 := by omega
  norm_num at hL

/-- If the second visit of the outlier `(k + 2) / z` contains the time `z ^ m / (k + 1)`, there is no
good time before its end. -/
theorem le_of_mem_arrivals_second (hm : 1 ≤ m) (hmk : m < k) {z : ℚ} (hz : 1 < z)
    (hzR : z < 1 + 2 / k) (h : (2 * k + 1) * (z : ℝ) / (k + 2) < (z : ℝ) ^ m) {x : ℝ}
    (hx : x ∈ arrivals fun i => (outlierSpeeds k m z i : ℝ)) :
    (2 * k + 3) * (z : ℝ) / (k + 2) / (k + 1) ≤ x := by
  have h1 := le_of_mem_arrivals_outlierSpeeds hmk hz hzR hx
  have h0 : (outlierSpeeds k m z 0 : ℝ) = 1 := by rw [outlierSpeeds_zero hmk, Rat.cast_one]
  obtain ⟨t, ⟨ht, hc⟩, hxt⟩ := hx
  beta_reduce at hxt
  rw [h0, one_mul] at hxt
  subst hxt
  by_contra! hlt
  have hz0 : (0 : ℝ) < z := by exact_mod_cast zero_lt_one.trans hz
  have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hD : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hv : (outlierSpeeds k m z ⟨k - 1, by omega⟩ : ℝ) = (k + 2) / z := by
    rw [outlierSpeeds, ite_eq_right (by simp only; omega)]
    simp only [Nat.sub_sub_self (by omega : 1 ≤ k), pow_one]
    push_cast
    rfl
  rw [div_le_iff₀ hD] at h1
  rw [lt_div_iff₀ hD, lt_div_iff₀ hk2] at hlt
  have h2 := h.trans_le h1
  rw [div_lt_iff₀ hk2] at h2
  refine absurd (hc ⟨k - 1, by omega⟩) (not_le.mpr (norm_coe_lt 2 ?_ ?_))
  · beta_reduce
    rw [hv, div_mul_eq_mul_div, lt_div_iff₀ hz0]
    have e : ((2 : ℤ) : ℝ) - 1 / (k + 1) = (2 * k + 1) / (k + 1) := by push_cast; field_simp; ring
    rw [e, div_mul_eq_mul_div, div_lt_iff₀ hD]
    linarith
  · beta_reduce
    rw [hv, div_mul_eq_mul_div, div_lt_iff₀ hz0]
    have e : ((2 : ℤ) : ℝ) + 1 / (k + 1) = (2 * k + 3) / (k + 1) := by push_cast; field_simp; ring
    rw [e, div_mul_eq_mul_div, lt_div_iff₀ hD]
    linarith

/-- **Proposition 4.11, one pair.** If `2 + 1 / k < B = (1 + 2 / k) ^ m < 2 + 3 / k`, there are integer
speeds with `v_{k-m} ≤ (k / B) v₁` and `τ(v) > B / (k + 1)`. -/
theorem exists_overrun (hmk : m < k) (hL : 2 + 1 / (k : ℝ) < (1 + 2 / (k : ℝ)) ^ m)
    (hU : (1 + 2 / (k : ℝ)) ^ m < 2 + 3 / k) :
    ∃ v : Fin k → ℕ, IsSpeeds (fun i => (v i : ℝ)) ∧
      (v ⟨k - m - 1, by omega⟩ : ℝ) ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0 ∧
      (((1 + 2 / (k : ℝ)) ^ m / (k + 1) : ℝ) : EReal) < tau fun i => (v i : ℝ) := by
  obtain ⟨hk3, hm⟩ := overrun_dims hmk hL hU
  have hk3' : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hk0 : (0 : ℝ) < k := by linarith
  have hBk : (1 + 2 / (k : ℝ)) ^ m < k := by
    refine hU.trans_le ?_
    have : 3 / (k : ℝ) ≤ 1 := by rwa [div_le_one hk0]
    linarith
  have hR : (k + 2 : ℝ) = k * (1 + 2 / k) := by field_simp
  -- `z` close to `1 + 2 / k`
  have hopen : IsOpen {z : ℝ | (2 * k + 1) * z / (k + 2) < z ^ m ∧
      (1 + 2 / (k : ℝ)) ^ m < (2 * k + 3) * z / (k + 2)} :=
    IsOpen.inter (isOpen_lt (f := fun z : ℝ => (2 * k + 1) * z / (k + 2)) (g := fun z => z ^ m)
      (by fun_prop) (by fun_prop)) (isOpen_lt (f := fun _ : ℝ => (1 + 2 / (k : ℝ)) ^ m)
      (g := fun z => (2 * k + 3) * z / (k + 2)) (by fun_prop) (by fun_prop))
  have hmem : 1 + 2 / (k : ℝ) ∈ {z : ℝ | (2 * k + 1) * z / (k + 2) < z ^ m ∧
      (1 + 2 / (k : ℝ)) ^ m < (2 * k + 3) * z / (k + 2)} := by
    constructor
    · refine lt_of_eq_of_lt ?_ hL
      rw [hR]
      field_simp
    · refine hU.trans_eq ?_
      rw [hR]
      field_simp
  obtain ⟨l, hl, hl'⟩ := exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds hmem)
    ⟨_, sub_one_lt (1 + 2 / (k : ℝ))⟩
  have h1 : max 1 l < 1 + 2 / (k : ℝ) := max_lt (lt_add_of_pos_right _ (by positivity)) hl
  obtain ⟨z, hz, hzR⟩ := exists_rat_btwn h1
  obtain ⟨hz1, hzl⟩ := max_lt_iff.mp hz
  have hz1 : 1 < z := by exact_mod_cast hz1
  obtain ⟨h2, h3⟩ := hl' ⟨hzl, hzR.le⟩
  have hzR : z < 1 + 2 / (k : ℚ) := by
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact hzR
  obtain ⟨v, hv, hs, ha⟩ := exists_nat_outliers hmk hBk hz1 hzR
  refine ⟨v, hv, hs, lt_tau hv.1 fun x hx => ?_⟩
  rw [ha] at hx
  exact ((div_lt_div_iff_of_pos_right (by positivity)).mpr h3).trans_le
    (le_of_mem_arrivals_second hm hmk hz1 hzR h2 hx)

/-- **Proposition 4.11, one pair, for integer speeds.** The supremum of `τ` over the class of
Theorem 1.8 is larger than `B / (k + 1)`. -/
theorem lt_iSup_tau_overrun_nat (hmk : m < k) (hL : 2 + 1 / (k : ℝ) < (1 + 2 / (k : ℝ)) ^ m)
    (hU : (1 + 2 / (k : ℝ)) ^ m < 2 + 3 / k) :
    (((1 + 2 / (k : ℝ)) ^ m / (k + 1) : ℝ) : EReal) <
      ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
        (_ : (v ⟨k - m - 1, by omega⟩ : ℝ) ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0),
          tau (fun i => (v i : ℝ)) := by
  obtain ⟨v, hv, hs, h⟩ := exists_overrun hmk hL hU
  exact h.trans_le (le_iSup_of_le v (le_iSup₂_of_le hv hs le_rfl))

/-- **Proposition 4.11, one pair, for real speeds.** -/
theorem lt_iSup_tau_overrun (hmk : m < k) (hL : 2 + 1 / (k : ℝ) < (1 + 2 / (k : ℝ)) ^ m)
    (hU : (1 + 2 / (k : ℝ)) ^ m < 2 + 3 / k) :
    (((1 + 2 / (k : ℝ)) ^ m / (k + 1) : ℝ) : EReal) <
      ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v)
        (_ : v ⟨k - m - 1, by omega⟩ ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0), tau v := by
  obtain ⟨v, hv, hs, h⟩ := exists_overrun hmk hL hU
  exact h.trans_le (le_iSup_of_le (fun i => (v i : ℝ)) (le_iSup₂_of_le hv hs le_rfl))

end

/-! ### Infinitely many pairs -/

/-- `log y ≤ (y - 1 / y) / 2` for `y ≥ 1`. -/
private theorem log_le_half_sub_inv {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (y - y⁻¹) / 2 := by
  rw [← Real.sinh_log (by linarith)]
  exact Real.self_le_sinh_iff.mpr (Real.log_nonneg hy)

/-- `log (2 + 1 / (k + 1)) · log (1 + 2 / k) < log (2 + 3 / k) · log (1 + 2 / (k + 1))`: from `k` to
`k + 1` the critical exponent grows by less than the length of the range. -/
private theorem log_step {k : ℝ} (hk : 4 ≤ k) :
    Real.log (2 + 1 / (k + 1)) * Real.log (1 + 2 / k) <
      Real.log (2 + 3 / k) * Real.log (1 + 2 / (k + 1)) := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k + 1 := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = Real.log (1 + 2 / k) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log (1 + 2 / (k + 1)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = Real.log (1 + 1 / k) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log (2 + 1 / (k + 1)) := ⟨_, rfl⟩
  have h1 : Real.log (2 + 3 / k) = y + c := by
    rw [hy, hc, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  have ha1 : a ≤ (k + 1) / k * (2 / (k + 2)) := by
    rw [ha]
    refine (log_le_half_sub_inv (le_add_of_nonneg_right (by positivity))).trans_eq ?_
    field_simp
    ring
  have hb1 : 2 / (k + 2) ≤ b := by
    rw [hb]
    refine le_trans (le_of_eq ?_) (Real.le_log_one_add_of_nonneg (by positivity))
    field_simp
    ring
  have hc1 : 1 / (k + 1) ≤ c := by
    rw [hc]
    refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos (by positivity))
    field_simp
    ring
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact Real.log_nonneg (by have : 0 ≤ 1 / (k + 1) := by positivity
                              linarith)
  have hy1 : y < 4 / 5 := by
    have h2 : 1 / (k + 1) ≤ 1 / 5 := by gcongr; linarith
    have h3 : 2 + 1 / (k + 1) ≤ 2 * (11 / 10) := by linarith
    have h4 : y ≤ Real.log (2 * (11 / 10)) := by rw [hy]; exact Real.log_le_log (by positivity) h3
    rw [Real.log_mul (by norm_num) (by norm_num)] at h4
    have h5 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 / 10 by norm_num)
    have h6 := Real.log_two_lt_d9
    linarith
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb1
  rw [h1, ← ha, ← hb, ← hy]
  have h2 : a ≤ (1 + 1 / k) * b := by
    calc a ≤ (k + 1) / k * (2 / (k + 2)) := ha1
      _ ≤ (k + 1) / k * b := by gcongr
      _ = _ := by field_simp
  have h3 : y * (1 / k) < c := by
    refine lt_of_lt_of_le ?_ hc1
    rw [mul_one_div, div_lt_div_iff₀ hk0 hk1]
    nlinarith
  calc y * a ≤ y * ((1 + 1 / k) * b) := by gcongr
    _ = (y + y * (1 / k)) * b := by ring
    _ < (y + c) * b := by gcongr

/-- For every `m ≥ 3` there is `k > m` with `2 + 1 / k < (1 + 2 / k) ^ m < 2 + 3 / k`. -/
theorem exists_overrun_pair {m : ℕ} (hm : 3 ≤ m) : ∃ k : ℕ, m < k ∧
    2 + 1 / (k : ℝ) < (1 + 2 / (k : ℝ)) ^ m ∧ (1 + 2 / (k : ℝ)) ^ m < 2 + 3 / k := by
  classical
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- the least `n` for which the hypothesis of Theorem 1.8 holds
  have hex : ∃ n : ℕ, 0 < n ∧ (1 + 2 / (n : ℝ)) ^ m ≤ 2 + 1 / n := by
    refine ⟨4 * m, by omega, ?_⟩
    obtain ⟨x, hx⟩ : ∃ x, x = 2 / ((4 * m : ℕ) : ℝ) := ⟨_, rfl⟩
    have hx1 : m * x = 1 / 2 := by rw [hx]; push_cast; field_simp; norm_num
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hx0 : 0 < x := by rw [hx]; exact div_pos two_pos (by exact_mod_cast (by omega : 0 < 4 * m))
    have hx2 : x ≤ 1 / 2 := by nlinarith
    have h1 := one_add_mul_le_pow (show -2 ≤ -x by linarith) m
    have h2 : (1 + x) ^ m * (1 + -x) ^ m ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (by nlinarith) (by nlinarith)
    have h3 : 0 < (1 + x) ^ m := by positivity
    rw [← hx]
    have h4 : (1 + x) ^ m ≤ 2 := by nlinarith
    have : (0 : ℝ) ≤ 1 / ((4 * m : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨hn0, hn⟩ := Nat.find_spec hex
  have hmin := fun j => Nat.find_min hex (m := j)
  generalize Nat.find hex = n at hn0 hn hmin
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  -- it is at least `2 m - 1`
  have hnm : 2 * m ≤ n + 1 := by
    have h1 := one_add_mul_le_pow (show -2 ≤ 2 / (n : ℝ) by
      have : 0 ≤ 2 / (n : ℝ) := by positivity
      linarith) m
    have h2 := h1.trans hn
    have h3 : (1 + m * (2 / (n : ℝ))) * n = n + 2 * m := by field_simp
    have h4 : (2 + 1 / (n : ℝ)) * n = 2 * n + 1 := by field_simp
    have h5 : (n : ℝ) + 2 * m ≤ 2 * n + 1 := by
      rw [← h3, ← h4]
      gcongr
    have h6 : n + 2 * m ≤ 2 * n + 1 := by exact_mod_cast h5
    omega
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := Nat.exists_eq_add_one_of_ne_zero (by omega)
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
  have hk0 : (0 : ℝ) < k := by linarith
  have hlow : 2 + 1 / (k : ℝ) < (1 + 2 / (k : ℝ)) ^ m := by
    by_contra! h
    exact hmin k (by omega) ⟨by omega, h⟩
  refine ⟨k, by omega, hlow, ?_⟩
  by_contra! h
  push_cast at hn
  have h1 := Real.log_le_log (by positivity) h
  have h2 := Real.log_le_log (by positivity) hn
  rw [Real.log_pow] at h1 h2
  have h3 : 0 ≤ Real.log (1 + 2 / k) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h4 : 0 ≤ Real.log (1 + 2 / ((k : ℝ) + 1)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  have h5 := mul_le_mul_of_nonneg_right h1 h4
  have h6 := mul_le_mul_of_nonneg_right h2 h3
  linarith [log_step hk4]

/-- In the range of Proposition 4.11, `m` is the first exponent that violates the hypothesis of
Theorem 1.8. -/
theorem first_violation {k m : ℕ} (hk : 0 < k) (hU : (1 + 2 / (k : ℝ)) ^ m < 2 + 3 / k) {m' : ℕ}
    (hm' : m' < m) : (1 + 2 / (k : ℝ)) ^ m' ≤ 2 + 1 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hR1 : 1 ≤ 1 + 2 / (k : ℝ) := le_add_of_nonneg_right (by positivity)
  have h1 : (1 + 2 / (k : ℝ)) ^ m' * (1 + 2 / k) < 2 + 3 / k := by
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hR1 hm').trans_lt hU
  have h2 : 2 + 3 / (k : ℝ) ≤ (2 + 1 / k) * (1 + 2 / k) := by
    have e : (2 + 1 / (k : ℝ)) * (1 + 2 / k) = 2 + 3 / k + (2 / k + 2 / k ^ 2) := by
      field_simp
      ring
    rw [e]
    exact le_add_of_nonneg_right (by positivity)
  exact (lt_of_mul_lt_mul_right (h1.trans_le h2) (by linarith)).le

/-- **Proposition 4.11.** For infinitely many `k` there is `m < k` with
`2 + 1 / k < B = (1 + 2 / k) ^ m < 2 + 3 / k`. This `m` is the first one that violates the hypothesis
`B ≤ 2 + 1 / k` of Theorem 1.8, and the supremum of `τ` over the class of that theorem is larger than
`B / (k + 1)`, already for integer speeds. -/
theorem infinite_overruns (N : ℕ) : ∃ (k m : ℕ) (_ : NeZero k) (_ : m < k), N < k ∧
    2 + 1 / (k : ℝ) < (1 + 2 / (k : ℝ)) ^ m ∧ (1 + 2 / (k : ℝ)) ^ m < 2 + 3 / k ∧
    (∀ m' < m, (1 + 2 / (k : ℝ)) ^ m' ≤ 2 + 1 / k) ∧
    (((1 + 2 / (k : ℝ)) ^ m / (k + 1) : ℝ) : EReal) <
      ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ))
        (_ : (v ⟨k - m - 1, by omega⟩ : ℝ) ≤ k / (1 + 2 / (k : ℝ)) ^ m * v 0),
          tau (fun i => (v i : ℝ)) := by
  obtain ⟨k, hmk, hL, hU⟩ := exists_overrun_pair (m := max N 3) (le_max_right _ _)
  have : NeZero k := ⟨by omega⟩
  exact ⟨k, max N 3, this, hmk, (le_max_left _ _).trans_lt hmk, hL, hU,
    fun _ => first_violation (by omega) hU, lt_iSup_tau_overrun_nat hmk hL hU⟩

end Paper3
