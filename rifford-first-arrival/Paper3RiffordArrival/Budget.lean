module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The reverse recurrence and the median cut

Steps 3 to 5 of the proof of Theorem 1.5, as a statement about finite sequences of real numbers. Row
`i` has a scale `a i`, a budget `b i` and a loss `L i`, and by Lemma 4.3 a loss is reduced by the
losses at much smaller scales (`hpair` below). If no window of ratio `R²` holds a budget near `1`, then
the total loss stays below `1`.

The rows are cut at half of the total budget. The manuscript splits the row at the cut into two copies;
here row `i` belongs with weight `w i` to the left side and with weight `1 - w i` to the right side.
-/

public section
noncomputable section

namespace Paper3

open Finset

/-! ### One side of the cut: Lemmas 4.5 and 4.6 -/

section Side

variable {ι : Type*} {s : Finset ι} {x b l : ι → ℝ} {δ η H R : ℝ}

/-- Lemma 4.5, first part. -/
theorem side_P (hη : η ≤ 1) (hx : ∀ i ∈ s, 0 < x i)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hlb : ∀ i ∈ s, l i ≤ b i)
    (hside : ∀ i ∈ s, l i ≤ b i * (1 - ∑ j ∈ s, (1 - min 1 (H * (x i / x j))) * l j))
    (hβ : ∑ i ∈ s, b i ≤ 1)
    (hnear : ∀ i ∈ s, b i ≠ 0 →
      ∑ j ∈ s with x j ≤ 2 * H * x i ∧ x i ≤ 2 * H * x j, b j ≤ 1 - η / 2) :
    η / 12 ≤ 1 - ∑ i ∈ s, l i := by
  have hb : ∀ i ∈ s, 0 ≤ b i := fun i hi => (hl i hi).trans (hlb i hi)
  set β := ∑ i ∈ s, b i with hβd
  set σ := ∑ i ∈ s, (b i - l i) with hσd
  have hσ : 0 ≤ σ := sum_nonneg fun i hi => sub_nonneg.mpr (hlb i hi)
  have hlσ : ∑ i ∈ s, l i = β - σ := by rw [hσd, sum_sub_distrib]; ring
  have hβ0 : 0 ≤ β := sum_nonneg hb
  -- the loss forced by the far pairs
  have h1 : ∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x i < x j then b i * l j / 2 else 0) ≤ σ := by
    refine sum_le_sum fun i hi => ?_
    have h2 : ∑ j ∈ s, (if 2 * H * x i < x j then b i * l j / 2 else 0) ≤
        b i * ∑ j ∈ s, (1 - min 1 (H * (x i / x j))) * l j := by
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have h3 : min 1 (H * (x i / x j)) ≤ 1 := min_le_left _ _
      split_ifs with h
      · have h4 : H * (x i / x j) ≤ 1 / 2 := by
          rw [← mul_div_assoc, div_le_iff₀ (hx j hj)]
          linarith
        have h5 : min 1 (H * (x i / x j)) ≤ 1 / 2 := (min_le_right _ _).trans h4
        nlinarith [mul_nonneg (hb i hi) (hl j hj)]
      · exact mul_nonneg (hb i hi) (mul_nonneg (by linarith) (hl j hj))
    linarith [hside i hi]
  -- half of the ordered far pairs
  have h2 : ∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x i < x j then b i * b j else 0) ≥
      β * (β - (1 - η / 2)) / 2 := by
    have h3 : ∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x i < x j then b i * b j else 0) =
        ∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x j < x i then b i * b j else 0) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_comm (b j)]
    have h4 : β * (β - (1 - η / 2)) ≤
        ∑ i ∈ s, ∑ j ∈ s, ((if 2 * H * x i < x j then b i * b j else 0) +
          (if 2 * H * x j < x i then b i * b j else 0)) := by
      rw [hβd, sum_mul]
      refine sum_le_sum fun i hi => ?_
      by_cases h0 : b i = 0
      · simp [h0]
      have h5 := hnear i hi h0
      have h6 := sum_filter_add_sum_filter_not s
        (fun j => x j ≤ 2 * H * x i ∧ x i ≤ 2 * H * x j) b
      have h7 : ∑ j ∈ s with ¬(x j ≤ 2 * H * x i ∧ x i ≤ 2 * H * x j), b i * b j ≤
          ∑ j ∈ s, ((if 2 * H * x i < x j then b i * b j else 0) +
          (if 2 * H * x j < x i then b i * b j else 0)) := by
        rw [sum_filter]
        refine sum_le_sum fun j hj => ?_
        have h8 := mul_nonneg (hb i hi) (hb j hj)
        by_cases ha : 2 * H * x i < x j <;> by_cases hc : 2 * H * x j < x i <;>
          simp only [ha, hc, ite_true, ite_false, not_and_or, not_le, or_true, or_false] <;> linarith
      refine le_trans ?_ h7
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by linarith) (hb i hi)
    simp_rw [sum_add_distrib] at h4
    linarith
  have h3 : ∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x i < x j then b i * b j / 2 else 0) - β * σ / 2 ≤
      ∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x i < x j then b i * l j / 2 else 0) := by
    have h4 : β * σ / 2 = ∑ i ∈ s, ∑ j ∈ s, b i * (b j - l j) / 2 := by
      rw [hβd, hσd, sum_mul_sum, sum_div]
      simp_rw [sum_div]
    rw [h4, ← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j hj => ?_
    split_ifs
    · linarith
    · linarith [mul_nonneg (hb i hi) (sub_nonneg.mpr (hlb j hj))]
  have h4 : ∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x i < x j then b i * b j / 2 else 0) =
      (∑ i ∈ s, ∑ j ∈ s, (if 2 * H * x i < x j then b i * b j else 0)) / 2 := by
    rw [sum_div]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have h5 : β * (β - (1 - η / 2)) / 4 ≤ σ * (1 + β / 2) := by linarith
  rw [hlσ]
  rcases le_total β (1 - η / 2) with h6 | h6
  · linarith
  · have h7 : β * (β - (1 - η / 2)) / 6 ≤ σ := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (show 0 ≤ 6 - β - η / 2 by linarith)]

/-- The last step of the proof of Lemma 4.6, with `hN` and `hF` the contributions of the near and the
far rows to `∑ bᵢ hᵢ`, and `H² / R = max(δ, η² / 16) / 8`. -/
theorem side_Y_arith {hN hF A Y W : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hδη : δ ≤ η) (hη : η ≤ 1)
    (hH : H * δ = 10) (hF0 : 0 ≤ hF) (hNA : hN ≤ A) (hA1 : A ≤ 1)
    (hFle : hF ≤ max δ (η ^ 2 / 16) / 8 / H) (hWh : δ + (hN + hF) ≤ W) (hWP : η / 12 ≤ W)
    (key : Y ≤ (hN + hF) * W + (hN + hF) * (A - hN) + max δ (η ^ 2 / 16) / 8 * (A + 1 / H)) :
    Y ≤ (A + η / 6) * W := by
  have hη0 : 0 < η := by linarith
  have hW0 : 0 < W := by linarith
  have hH0 : 0 < H := pos_of_mul_pos_left (by rw [hH]; norm_num) hδ.le
  have hHi : 1 / H = δ / 10 := by
    rw [div_eq_div_iff hH0.ne' (by norm_num), ← hH]
    ring
  rw [div_eq_mul_one_div _ H, hHi] at hFle
  rw [hHi] at key
  have hprod : δ * (A - hN) ≤ (A - hN) * (W - (hN + hF)) := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hFW := mul_le_mul_of_nonneg_right hFle hW0.le
  rcases le_total (η ^ 2 / 16) δ with hc | hc
  · rw [max_eq_left hc] at key hFW
    have h1 : δ / 8 * (hN + δ / 10) ≤ δ / 8 * (11 / 10 * W) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : δ / 8 * (δ / 10) * W ≤ δ / 8 * (1 / 80 * W) := by
      rw [mul_assoc]
      have : δ / 10 * W ≤ 1 / 80 * W := mul_le_mul_of_nonneg_right (by linarith) hW0.le
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : δ * W ≤ η * W := mul_le_mul_of_nonneg_right hδη hW0.le
    have h4 : 0 ≤ δ * (A - hN) := mul_nonneg hδ.le (by linarith)
    have h5 : 0 ≤ δ * W := by positivity
    linarith
  · rw [max_eq_right hc] at key hFW
    have h1 : η ^ 2 ≤ 12 * (η * W) := by
      have := mul_le_mul_of_nonneg_left hWP hη0.le
      linarith [show η * (η / 12) = η ^ 2 / 12 by ring]
    have h0 : 0 ≤ η ^ 2 := by positivity
    have h2 : η ^ 2 * (A + δ / 10) ≤ η ^ 2 * (81 / 80) :=
      mul_le_mul_of_nonneg_left (by linarith) h0
    have h3 : η ^ 2 * δ * W ≤ 1 / 8 * (η * W) := by
      have h4 : η ^ 2 * δ ≤ η * (1 / 8) := by
        have : η ^ 2 ≤ η := by nlinarith
        exact mul_le_mul this hδ' hδ.le hη0.le
      linarith [mul_le_mul_of_nonneg_right h4 hW0.le]
    have h5 : 0 ≤ δ * (A - hN) := mul_nonneg hδ.le (by linarith)
    have h6 : 0 ≤ η * W := by positivity
    linarith

/-- Lemma 4.6: `Y ≤ (A + η / 6) W`, where `A` is the budget of the rows near the cut. -/
theorem side_Y (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hδη : δ ≤ η) (hη : η ≤ 1) (hH : H * δ = 10)
    (hR : R * max δ (η ^ 2 / 16) = 8 * H ^ 2) (hx : ∀ i ∈ s, 0 < x i)
    (hl : ∀ i ∈ s, 0 ≤ l i) (hlb : ∀ i ∈ s, l i ≤ b i)
    (hside : ∀ i ∈ s, l i ≤ b i * (1 - ∑ j ∈ s, (1 - min 1 (H * (x i / x j))) * l j))
    (hβ : ∑ i ∈ s, b i ≤ 1 - δ) (hP : η / 12 ≤ 1 - ∑ i ∈ s, l i) :
    ∑ i ∈ s, min 1 (H / x i) * l i ≤ (∑ i ∈ s with x i ≤ R, b i + η / 6) *
      (1 - ∑ i ∈ s, l i + ∑ i ∈ s, min 1 (H / x i) * l i) := by
  have hb : ∀ i ∈ s, 0 ≤ b i := fun i hi => (hl i hi).trans (hlb i hi)
  have hH80 : 80 ≤ H := by nlinarith
  have hH0 : 0 < H := by linarith
  have hM : 0 < max δ (η ^ 2 / 16) := lt_max_of_lt_left hδ
  have hR0 : 0 < R := pos_of_mul_pos_left (by rw [hR]; positivity) hM.le
  set h : ι → ℝ := fun i => min 1 (H / x i) with hh
  have hh0 : ∀ i ∈ s, 0 ≤ h i := fun i hi => le_min zero_le_one (div_nonneg hH0.le (hx i hi).le)
  have hh1 : ∀ i, h i ≤ 1 := fun i => min_le_left _ _
  set ε := max δ (η ^ 2 / 16) / 8 with hε
  have hε0 : 0 < ε := by positivity
  have hεR : ε * R = H ^ 2 := by rw [hε]; linarith
  set A := ∑ i ∈ s with x i ≤ R, b i with hA
  set hN := ∑ i ∈ s with x i ≤ R, b i * h i with hhN
  set hF := ∑ i ∈ s with ¬ x i ≤ R, b i * h i with hhF
  set Y := ∑ i ∈ s, h i * l i with hY
  set W := 1 - ∑ i ∈ s, l i + Y with hW
  have hY0 : 0 ≤ Y := sum_nonneg fun i hi => mul_nonneg (hh0 i hi) (hl i hi)
  have hsum : ∑ i ∈ s, b i * h i = hN + hF := (sum_filter_add_sum_filter_not s _ _).symm
  have hA0 : 0 ≤ A := sum_nonneg fun i hi => hb i (mem_filter.mp hi).1
  have hA1 : A ≤ 1 := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hb i hi).trans
    (by linarith)
  have hN0 : 0 ≤ hN := sum_nonneg fun i hi =>
    mul_nonneg (hb i (mem_filter.mp hi).1) (hh0 i (mem_filter.mp hi).1)
  have hF0 : 0 ≤ hF := sum_nonneg fun i hi =>
    mul_nonneg (hb i (mem_filter.mp hi).1) (hh0 i (mem_filter.mp hi).1)
  have hNA : hN ≤ A := sum_le_sum fun i hi =>
    mul_le_of_le_one_right (hb i (mem_filter.mp hi).1) (hh1 i)
  have hfar : ∀ i ∈ s, ¬ x i ≤ R → h i ≤ ε / H := fun i hi hiR => by
    refine (min_le_right _ _).trans ?_
    rw [div_le_div_iff₀ (hx i hi) hH0, ← sq, ← hεR]
    exact mul_le_mul_of_nonneg_left (not_le.mp hiR).le hε0.le
  have hl1 : ∑ j ∈ s, l j ≤ 1 := by linarith [hδ.trans_le hδη]
  -- (4.20)
  have hFle : hF ≤ ε / H := by
    calc hF ≤ ∑ i ∈ s with ¬ x i ≤ R, b i * (ε / H) := sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (hfar i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
            (hb i (mem_filter.mp hi).1)
      _ = (∑ i ∈ s with ¬ x i ≤ R, b i) * (ε / H) := (sum_mul _ _ _).symm
      _ ≤ 1 * (ε / H) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => hb i hi).trans
            (by linarith)
      _ = _ := one_mul _
  have hWh : δ + (hN + hF) ≤ W := by
    have : ∑ i ∈ s, b i * h i - ∑ i ∈ s, h i * l i ≤ ∑ i ∈ s, b i - ∑ i ∈ s, l i := by
      rw [← sum_sub_distrib, ← sum_sub_distrib]
      refine sum_le_sum fun i hi => ?_
      nlinarith [hlb i hi, hh1 i]
    linarith
  have hWP : η / 12 ≤ W := by linarith
  -- (4.21)
  have key : Y ≤ (hN + hF) * W + (hN + hF) * (A - hN) + ε * (A + 1 / H) := by
    have h1 : Y ≤ ∑ i ∈ s, (b i * h i * W +
        ∑ j ∈ s, b i * h i * ((min 1 (H * (x i / x j)) - h j) * l j)) := by
      refine sum_le_sum fun i hi => ?_
      have h2 := mul_le_mul_of_nonneg_left (hside i hi) (hh0 i hi)
      refine h2.trans_eq ?_
      have h3 : ∑ j ∈ s, (1 - min 1 (H * (x i / x j))) * l j = ∑ j ∈ s, l j - Y -
          ∑ j ∈ s, (min 1 (H * (x i / x j)) - h j) * l j := by
        rw [hY, ← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by ring
      rw [← mul_sum, h3, hW]
      ring
    have h2 : ∀ i ∈ s, ∀ j ∈ s, b i * h i * ((min 1 (H * (x i / x j)) - h j) * l j) ≤
        b i * h i * (if x j ≤ R then b j - b j * h j else 0) +
        (if x i ≤ R then b i * (ε * l j) else 0) + b i * (ε / H * l j) := by
      intro i hi j hj
      have hbi := hb i hi
      have hhi := hh0 i hi
      have hlj := hl j hj
      have hm : min 1 (H * (x i / x j)) ≤ 1 := min_le_left _ _
      have e1 : 0 ≤ b i * (ε * l j) := by positivity
      have e2 : 0 ≤ b i * (ε / H * l j) := by positivity
      by_cases hjR : x j ≤ R
      · have h3 : (min 1 (H * (x i / x j)) - h j) * l j ≤ b j - b j * h j := by
          calc _ ≤ (1 - h j) * l j := by gcongr
            _ ≤ (1 - h j) * b j := mul_le_mul_of_nonneg_left (hlb j hj) (sub_nonneg.mpr (hh1 j))
            _ = _ := by ring
        have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hbi hhi)
        rw [ite_eq_left hjR]
        split_ifs <;> linarith
      · rw [ite_eq_right hjR, mul_zero, zero_add]
        have h3 : (min 1 (H * (x i / x j)) - h j) * l j ≤ min 1 (H * (x i / x j)) * l j :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (hh0 j hj)) hlj
        by_cases hiR : x i ≤ R
        · rw [ite_eq_left hiR]
          have h4 : h i * min 1 (H * (x i / x j)) ≤ ε := by
            have hxi := hx i hi
            have hxj := hx j hj
            calc h i * min 1 (H * (x i / x j)) ≤ H / x i * (H * (x i / x j)) :=
                  mul_le_mul (min_le_right _ _) (min_le_right _ _)
                    (le_min zero_le_one (by positivity)) (by positivity)
              _ = H ^ 2 / x j := by field_simp
              _ ≤ ε := by
                  rw [div_le_iff₀ hxj, ← hεR]
                  exact mul_le_mul_of_nonneg_left (not_le.mp hjR).le hε0.le
          have h5 : b i * h i * ((min 1 (H * (x i / x j)) - h j) * l j) ≤ b i * (ε * l j) := by
            calc _ ≤ b i * h i * (min 1 (H * (x i / x j)) * l j) :=
                  mul_le_mul_of_nonneg_left h3 (mul_nonneg hbi hhi)
              _ = b i * (h i * min 1 (H * (x i / x j)) * l j) := by ring
              _ ≤ _ := by gcongr
          linarith
        · rw [ite_eq_right hiR, zero_add]
          calc _ ≤ b i * h i * (min 1 (H * (x i / x j)) * l j) :=
                mul_le_mul_of_nonneg_left h3 (mul_nonneg hbi hhi)
            _ ≤ b i * (ε / H) * (1 * l j) := by
                have := hfar i hi hiR
                have : 0 ≤ min 1 (H * (x i / x j)) * l j := mul_nonneg
                  (le_min zero_le_one (mul_nonneg hH0.le (div_pos (hx i hi) (hx j hj)).le)) hlj
                gcongr
            _ = _ := by ring
    have h3 : ∑ i ∈ s, ∑ j ∈ s, (b i * h i * (if x j ≤ R then b j - b j * h j else 0) +
        (if x i ≤ R then b i * (ε * l j) else 0) + b i * (ε / H * l j)) =
        (hN + hF) * (A - hN) + A * (ε * ∑ j ∈ s, l j) +
          (∑ i ∈ s, b i) * (ε / H * ∑ j ∈ s, l j) := by
      simp_rw [sum_add_distrib, ← mul_sum]
      rw [← sum_mul, ← sum_mul, hsum, ← sum_filter, sum_sub_distrib]
      congr 2
      rw [hA, sum_mul, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      split_ifs
      · rw [← mul_sum, ← mul_sum]
      · simp
    have h4 := h1.trans (sum_le_sum fun i hi => add_le_add_right
      (sum_le_sum fun j hj => h2 i hi j hj) _)
    rw [sum_add_distrib, h3, ← sum_mul, hsum] at h4
    have h5 : A * (ε * ∑ j ∈ s, l j) ≤ A * (ε * 1) := by gcongr
    have h6 : (∑ i ∈ s, b i) * (ε / H * ∑ j ∈ s, l j) ≤ 1 * (ε / H * 1) := by
      have h7 : 0 ≤ ∑ j ∈ s, l j := sum_nonneg hl
      have h8 : ∑ i ∈ s, b i ≤ 1 := by linarith
      gcongr
    have h7 : ε * (A + 1 / H) = A * (ε * 1) + 1 * (ε / H * 1) := by ring
    rw [h7]
    linarith
  exact side_Y_arith hδ hδ' hδη hη hH hF0 hNA hA1 hFle hWh hWP key

end Side

end Paper3
