module

public import Paper3RiffordArrival.Hits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lemma 4.10: the logarithmic length of the returns of one runner

The logarithmic length of a set `E` is `∫_E ds / s`. In a window `[a, B a]` with
`B ≤ (2 - δ) / (1 - δ)` the returns of one runner have logarithmic length at most
`log ((1 + δ) / (1 - δ))`, whatever its speed.

As in the manuscript the window is moved to the start `(j - δ) / y` of a visit. It then contains the
visits `j, …, 2 j - 1` and the gaps after them, and the claim becomes
`∏_{i=j}^{2j-1} (i + δ) / (i + 1 - δ) ≤ (1 + δ) / (2 - δ)`. The manuscript contracts the gaps and uses
convexity; here the product is shown to decrease with `j`, because of the identity
`(2j+1-δ)(2j+2-δ)(j+δ) - (2j+δ)(2j+1+δ)(j+1-δ) = δ(1-δ)(1-2δ)`.
-/

@[expose] public section
noncomputable section

namespace Paper3

open MeasureTheory Set

/-- The density `ds / s` on the returns of a runner of speed `y`. -/
def logHits (δ y : ℝ) : ℝ → ℝ := (hits δ y).indicator fun s => s⁻¹

theorem logHits_nonneg {δ y s : ℝ} (hs : 0 ≤ s) : 0 ≤ logHits δ y s :=
  indicator_apply_nonneg fun _ => inv_nonneg.mpr hs

theorem logHits_le {δ y s : ℝ} (hs : 0 ≤ s) : logHits δ y s ≤ s⁻¹ :=
  indicator_apply_le' (fun _ => le_rfl) fun _ => inv_nonneg.mpr hs

theorem intervalIntegrable_inv' {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun s : ℝ => s⁻¹) volume a b :=
  intervalIntegral.intervalIntegrable_inv (fun _ hx => ((lt_min ha hb).trans_le hx.1).ne')
    continuousOn_id

theorem intervalIntegrable_logHits {δ y a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (logHits δ y) volume a b := by
  have h := intervalIntegrable_inv' ha hb
  rw [intervalIntegrable_iff] at h ⊢
  exact h.indicator (measurableSet_hits δ y)

theorem integral_logHits_nonneg {δ y a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    0 ≤ ∫ s in a..b, logHits δ y s :=
  intervalIntegral.integral_nonneg hab fun _ hs => logHits_nonneg (ha.le.trans hs.1)

theorem integral_logHits_le {δ y a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ s in a..b, logHits δ y s ≤ Real.log (b / a) := by
  have hb := ha.trans_le hab
  rw [← integral_inv_of_pos ha hb]
  exact intervalIntegral.integral_mono_on hab (intervalIntegrable_logHits ha hb)
    (intervalIntegrable_inv' ha hb) fun s hs => logHits_le (ha.le.trans hs.1)

/-- Inside one visit the logarithmic length is the full one. -/
theorem integral_logHits_eq {δ y a b : ℝ} {j : ℕ} (hy : 0 < y) (ha : 0 < a) (hab : a ≤ b)
    (hj : 1 ≤ j) (h : j - δ ≤ y * a) (h' : y * b ≤ j + δ) :
    ∫ s in a..b, logHits δ y s = Real.log (b / a) := by
  rw [← integral_inv_of_pos ha (ha.trans_le hab)]
  refine intervalIntegral.integral_congr_Ioo_of_le hab fun s hs => ?_
  refine indicator_of_mem (show s ∈ hits δ y from ⟨j, by exact_mod_cast hj, ?_⟩) _
  have h1 := mul_lt_mul_of_pos_left hs.1 hy
  have h2 := mul_lt_mul_of_pos_left hs.2 hy
  push_cast
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Before visit `j` and after visit `j - 1` there are no returns. -/
theorem integral_logHits_gap {δ y a b : ℝ} {j : ℕ} (hy : 0 < y) (hab : a ≤ b)
    (h : j ≤ 1 ∨ j - 1 + δ ≤ y * a) (h' : y * b ≤ j - δ) : ∫ s in a..b, logHits δ y s = 0 := by
  have : ∫ s in a..b, logHits δ y s = ∫ _s in a..b, (0 : ℝ) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hab fun s hs => indicator_of_notMem ?_ _
    rintro ⟨n, hn, hns⟩
    have h1 := mul_lt_mul_of_pos_left hs.1 hy
    have h2 := mul_lt_mul_of_pos_left hs.2 hy
    obtain ⟨h3, h4⟩ := abs_lt.mp hns
    have h5 : (n : ℝ) < (j : ℤ) := by push_cast; linarith
    have h5 : n < j := by exact_mod_cast h5
    rcases h with h | h
    · omega
    · have h6 : ((j - 1 : ℤ) : ℝ) < n := by push_cast; linarith
      have h6 : (j - 1 : ℤ) < n := by exact_mod_cast h6
      omega
  rw [this, intervalIntegral.integral_zero]

/-- The product over the visits `j, …, 2 j - 1`. -/
theorem prod_visits_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 2) {j : ℕ} (hj : 1 ≤ j) :
    (∏ i ∈ Finset.Ico j (2 * j), ((i : ℝ) + δ) / (i - δ)) * ((j - δ) / (2 * j - δ)) ≤
      (1 + δ) / (2 - δ) := by
  induction j, hj using Nat.le_induction with
  | base =>
    rw [show 2 * 1 = 1 + 1 by rfl, Finset.prod_Ico_succ_top le_rfl, Finset.Ico_self,
      Finset.prod_empty]
    have : 0 < 1 - δ := by linarith
    refine le_of_eq ?_
    push_cast
    field_simp
  | succ j hj ih =>
    refine le_trans ?_ ih
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), Finset.prod_eq_prod_Ico_succ_bot (by omega : j < 2 * j)]
    have hP : 0 ≤ ∏ i ∈ Finset.Ico (j + 1) (2 * j), ((i : ℝ) + δ) / (i - δ) := by
      refine Finset.prod_nonneg fun i hi => ?_
      have : ((j + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
      push_cast at this
      exact div_nonneg (by linarith) (by linarith)
    generalize ∏ i ∈ Finset.Ico (j + 1) (2 * j), ((i : ℝ) + δ) / (i - δ) = P at hP
    push_cast
    generalize (j : ℝ) = x at hj1
    have h1 : 0 < 2 * x - δ := by linarith
    have h2 : 0 < 2 * x + 1 - δ := by linarith
    have h3 : 0 < 2 * (x + 1) - δ := by linarith
    have h4 : 0 < x - δ := by linarith
    have h5 : (2 * x + δ) / (2 * x - δ) * ((2 * x + 1 + δ) / (2 * x + 1 - δ)) *
        ((x + 1 - δ) / (2 * (x + 1) - δ)) ≤ (x + δ) / (2 * x - δ) := by
      rw [div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) h1]
      have h6 : 0 ≤ δ * (1 - δ) * (1 - 2 * δ) :=
        mul_nonneg (mul_nonneg hδ (by linarith)) (by linarith)
      nlinarith [mul_nonneg h6 h1.le]
    calc P * ((2 * x + δ) / (2 * x - δ)) * ((2 * x + 1 + δ) / (2 * x + 1 - δ)) *
          ((x + 1 - δ) / (2 * (x + 1) - δ))
        = P * ((2 * x + δ) / (2 * x - δ) * ((2 * x + 1 + δ) / (2 * x + 1 - δ)) *
          ((x + 1 - δ) / (2 * (x + 1) - δ))) := by ring
      _ ≤ P * ((x + δ) / (2 * x - δ)) := mul_le_mul_of_nonneg_left h5 hP
      _ = (x + δ) / (x - δ) * P * ((x - δ) / (2 * x - δ)) := by field_simp

/-- The windows that start with a visit. -/
theorem integral_logHits_visit {δ y : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hy : 0 < y) {j : ℕ}
    (hj : 1 ≤ j) :
    ∫ s in ((j - δ) / y)..((2 - δ) / (1 - δ) * ((j - δ) / y)), logHits δ y s ≤
      Real.log ((1 + δ) / (1 - δ)) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1δ : 0 < 1 - δ := by linarith
  have hpos : ∀ n : ℕ, 0 < (((j + n : ℕ) : ℝ) - δ) / y := fun n => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    exact div_pos (by linarith) hy
  have key : ∀ n : ℕ, ∫ s in ((j - δ) / y)..((((j + n : ℕ) : ℝ) - δ) / y), logHits δ y s ≤
      Real.log (∏ i ∈ Finset.Ico j (j + n), ((i : ℝ) + δ) / (i - δ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      have hn1 : (1 : ℝ) ≤ ((j + n : ℕ) : ℝ) := by push_cast; linarith
      have hP : 0 < ∏ i ∈ Finset.Ico j (j + n), ((i : ℝ) + δ) / (i - δ) := by
        refine Finset.prod_pos fun i hi => ?_
        have : (j : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
        exact div_pos (by linarith) (by linarith)
      have h0 := hpos 0
      have h1 := hpos n
      have h2 := hpos (n + 1)
      rw [Nat.add_zero] at h0
      have h3 : 0 < (((j + n : ℕ) : ℝ) + δ) / y := div_pos (by linarith) hy
      rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_logHits h0 h1)
        (intervalIntegrable_logHits h1 h2),
        ← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_logHits h1 h3)
        (intervalIntegrable_logHits h3 h2), ← add_assoc j n 1, Finset.prod_Ico_succ_top (by omega),
        Real.log_mul hP.ne' (div_pos (by linarith) (by linarith)).ne']
      have h4 : ∫ s in ((((j + n : ℕ) : ℝ) + δ) / y)..((((j + n + 1 : ℕ) : ℝ) - δ) / y),
          logHits δ y s = 0 := by
        refine integral_logHits_gap (j := j + n + 1) hy ?_ (Or.inr (le_of_eq ?_)) (le_of_eq ?_)
        · gcongr
          push_cast
          linarith
        · push_cast; field_simp; ring
        · field_simp
      have h5 := integral_logHits_le (δ := δ) (y := y) h1
        (show (((j + n : ℕ) : ℝ) - δ) / y ≤ (((j + n : ℕ) : ℝ) + δ) / y by gcongr; linarith)
      rw [div_div_div_cancel_right₀ hy.ne'] at h5
      linarith
  have h1 := key j
  have hP : 0 < ∏ i ∈ Finset.Ico j (2 * j), ((i : ℝ) + δ) / (i - δ) := by
    refine Finset.prod_pos fun i hi => ?_
    have : (j : ℝ) ≤ i := by exact_mod_cast (Finset.mem_Ico.mp hi).1
    exact div_pos (by linarith) (by linarith)
  rw [← two_mul] at h1
  have h0 := hpos 0
  have h2 := hpos j
  rw [Nat.add_zero] at h0
  rw [← two_mul] at h2
  have hL : ((2 * j : ℕ) - δ) / y ≤ (2 - δ) / (1 - δ) * ((j - δ) / y) := by
    rw [← mul_div_assoc]
    gcongr
    rw [div_mul_eq_mul_div, le_div_iff₀ h1δ]
    push_cast
    nlinarith
  have h3 := integral_logHits_le (δ := δ) (y := y) h2 hL
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_logHits h0 h2)
    (intervalIntegrable_logHits h2 (h2.trans_le hL))]
  refine (add_le_add h1 h3).trans ?_
  have h4 : (2 - δ) / (1 - δ) * ((j - δ) / y) / (((2 * j : ℕ) - δ) / y) =
      (2 - δ) / (1 - δ) * ((j - δ) / (2 * j - δ)) := by
    push_cast
    field_simp
  have h5 : 0 < ((j : ℝ) - δ) / (2 * j - δ) := div_pos (by linarith) (by linarith)
  have h6 : 0 < (2 - δ) / (1 - δ) := div_pos (by linarith) h1δ
  rw [h4, ← Real.log_mul hP.ne' (mul_pos h6 h5).ne']
  refine Real.log_le_log (by positivity) ?_
  calc _ = (2 - δ) / (1 - δ) * ((∏ i ∈ Finset.Ico j (2 * j), ((i : ℝ) + δ) / (i - δ)) *
        ((j - δ) / (2 * j - δ))) := by ring
    _ ≤ (2 - δ) / (1 - δ) * ((1 + δ) / (2 - δ)) :=
        mul_le_mul_of_nonneg_left (prod_visits_le hδ.le hδ' hj) h6.le
    _ = _ := by
        have : 2 - δ ≠ 0 := by linarith
        field_simp

/-- **Lemma 4.10.** In a window `[a, B a]` with `B ≤ (2 - δ) / (1 - δ)`, the returns of a runner of any
speed `y > 0` have logarithmic length at most `log ((1 + δ) / (1 - δ))`. -/
theorem log_length_le {δ y a B : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hy : 0 < y) (ha : 0 < a)
    (hB : 1 ≤ B) (hB' : B ≤ (2 - δ) / (1 - δ)) :
    ∫ s in a..B * a, logHits δ y s ≤ Real.log ((1 + δ) / (1 - δ)) := by
  classical
  set L := (2 - δ) / (1 - δ) with hL
  have hL1 : 1 ≤ L := hB.trans hB'
  have hBa : 0 < B * a := by positivity
  have hLa : 0 < L * a := by positivity
  have h1 : ∫ s in a..B * a, logHits δ y s ≤ ∫ s in a..L * a, logHits δ y s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_logHits ha hBa)
      (intervalIntegrable_logHits hBa hLa)]
    linarith [integral_logHits_nonneg (δ := δ) (y := y) hBa (mul_le_mul_of_nonneg_right hB' ha.le)]
  refine h1.trans ?_
  -- the first visit that ends after `a`
  have hex : ∃ j : ℕ, 1 ≤ j ∧ y * a < j + δ := by
    obtain ⟨n, hn⟩ := exists_nat_ge (y * a)
    exact ⟨n + 1, by omega, by push_cast; linarith⟩
  obtain ⟨hj, hja⟩ := Nat.find_spec hex
  have hmin : Nat.find hex ≤ 1 ∨ (Nat.find hex : ℝ) - 1 + δ ≤ y * a := by
    by_contra! h
    have h2 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    refine h2 ⟨by omega, ?_⟩
    rw [Nat.cast_sub hj]
    push_cast
    exact h.2
  generalize Nat.find hex = j at hj hja hmin
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hp : 0 < (j - δ) / y := div_pos (by linarith) hy
  have hLp : 0 < L * ((j - δ) / y) := by positivity
  have hv := integral_logHits_visit hδ hδ' hy hj
  rw [← hL] at hv
  have hii : ∀ {c d : ℝ}, 0 < c → 0 < d → IntervalIntegrable (logHits δ y) volume c d :=
    fun hc hd => intervalIntegrable_logHits hc hd
  have e1 := intervalIntegral.integral_add_adjacent_intervals (hii ha hp) (hii hp hLp)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (hii ha hLp) (hii hLp hLa)
  rcases le_total a ((j - δ) / y) with h | h
  · -- the window moves to the right
    have h2 := integral_logHits_gap hy h hmin (by field_simp; exact le_rfl)
    have h3 := integral_logHits_nonneg (δ := δ) (y := y) hLa
      (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ L))
    rw [intervalIntegral.integral_symm] at h3
    linarith
  · -- the window moves to the left
    have h2 := integral_logHits_eq hy hp h hj (by field_simp; exact le_rfl) hja.le
    rw [intervalIntegral.integral_symm] at h2
    have h3 := integral_logHits_le (δ := δ) (y := y) hLp
      (mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ L))
    rw [mul_div_mul_left _ _ (by linarith : L ≠ 0)] at h3
    linarith

end Paper3
