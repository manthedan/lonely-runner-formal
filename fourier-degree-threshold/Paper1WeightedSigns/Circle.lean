module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Two facts on the circle (Lemmas 3.1 and 3.2)

`dν = dθ / 2π` on `[-π, π]` is written out as `(2π)⁻¹ ∫ θ in -π..π`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real MeasureTheory intervalIntegral Filter Topology
open scoped Interval Polynomial

/-! ### The Fejér quotient `(1 - cos nθ) / (1 - cos θ)` -/

theorem abs_sin_nat_mul_le (n : ℕ) (x : ℝ) : |sin (n * x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : ((n + 1 : ℕ) : ℝ) * x = n * x + x := by push_cast; ring
    rw [this, sin_add]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    push_cast
    nlinarith [abs_cos_le_one x, abs_cos_le_one (n * x), abs_nonneg (sin x),
      abs_nonneg (sin (n * x))]

theorem one_sub_cos_nonneg (θ : ℝ) : 0 ≤ 1 - cos θ := sub_nonneg.mpr (cos_le_one θ)

theorem one_sub_cos_nat_mul_le (n : ℕ) (θ : ℝ) :
    1 - cos (n * θ) ≤ (n : ℝ) ^ 2 * (1 - cos θ) := by
  have h (y : ℝ) : 1 - cos y = 2 * |sin (y / 2)| ^ 2 := by
    rw [sq_abs, sin_sq, cos_sq]; ring_nf
  have h1 := abs_sin_nat_mul_le n (θ / 2)
  rw [h, h, show (n : ℝ) * θ / 2 = n * (θ / 2) by ring]
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [mul_pow] at h2
  linarith

theorem fejer_abs_le (n : ℕ) (θ : ℝ) : |(1 - cos (n * θ)) / (1 - cos θ)| ≤ (n : ℝ) ^ 2 := by
  rw [abs_of_nonneg (div_nonneg (one_sub_cos_nonneg _) (one_sub_cos_nonneg _))]
  exact div_le_of_le_mul₀ (one_sub_cos_nonneg _) (by positivity) (one_sub_cos_nat_mul_le n θ)

theorem ae_cos_ne_one : ∀ᵐ θ : ℝ, cos θ ≠ 1 := by
  have h : {θ : ℝ | cos θ = 1} ⊆ Set.range fun k : ℤ => (k : ℝ) * (2 * π) := fun θ hθ =>
    (cos_eq_one_iff θ).mp hθ
  have := ((Set.countable_range _).mono h).measure_zero volume
  rw [ae_iff]
  simpa using this

theorem ae_cos_mul_ne_zero {j : ℕ} (hj : j ≠ 0) : ∀ᵐ θ : ℝ, cos (j * θ) ≠ 0 := by
  have h : {θ : ℝ | cos (j * θ) = 0} ⊆
      Set.range fun k : ℤ => (2 * (k : ℝ) + 1) * π / 2 / j := fun θ hθ => by
    obtain ⟨k, hk⟩ := (cos_eq_zero_iff).mp hθ
    refine ⟨k, ?_⟩
    have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    simp only
    rw [← hk]; field_simp
  have := ((Set.countable_range _).mono h).measure_zero volume
  rw [ae_iff]
  simpa using this

theorem fejer_intervalIntegrable (n : ℕ) :
    IntervalIntegrable (fun θ : ℝ => (1 - cos (n * θ)) / (1 - cos θ)) volume (-π) π := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp) (by fun_prop : Measurable _).aestronglyMeasurable
    ((n : ℝ) ^ 2) (ae_of_all _ fun θ => ?_)
  exact fejer_abs_le n θ

theorem integral_cos_nat {n : ℕ} (hn : n ≠ 0) : ∫ θ in (-π)..π, cos (n * θ) = 0 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [intervalIntegral.integral_comp_mul_left _ h, integral_cos, mul_neg, sin_neg, sin_nat_mul_pi]
  simp

/-- The mean of the Fejér quotient: `∫ (1 - cos nθ) / (1 - cos θ) dν = n`. -/
theorem integral_fejer (n : ℕ) :
    ∫ θ in (-π)..π, (1 - cos (n * θ)) / (1 - cos θ) = 2 * π * n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have : ∫ θ in (-π)..π, (1 - cos ((1 : ℕ) * θ)) / (1 - cos θ) = ∫ θ in (-π)..π, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_cos_ne_one] with θ hθ _
      rw [Nat.cast_one, one_mul, div_self (sub_ne_zero.mpr (Ne.symm hθ))]
    rw [this]; simp; ring
  | more n h0 h1 =>
    have h : ∫ θ in (-π)..π, (1 - cos ((n + 2 : ℕ) * θ)) / (1 - cos θ) =
        ∫ θ in (-π)..π, (2 * ((1 - cos ((n + 1 : ℕ) * θ)) / (1 - cos θ)) -
          (1 - cos (n * θ)) / (1 - cos θ) + 2 * cos ((n + 1 : ℕ) * θ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_cos_ne_one] with θ hθ _
      have hne : 1 - cos θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
      have e1 : ((n + 2 : ℕ) : ℝ) * θ = (n + 1 : ℕ) * θ + θ := by push_cast; ring
      have e2 : (n : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by push_cast; ring
      rw [e1, e2, cos_add, cos_sub]
      field_simp
      ring
    have i1 := (fejer_intervalIntegrable (n + 1)).const_mul 2
    have i0 := fejer_intervalIntegrable n
    have i2 : IntervalIntegrable (fun θ : ℝ => 2 * cos ((n + 1 : ℕ) * θ)) volume (-π) π :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [h, intervalIntegral.integral_add (i1.sub i0) i2, intervalIntegral.integral_sub i1 i0,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0, h1,
      integral_cos_nat (Nat.succ_ne_zero n)]
    push_cast; ring

/-! ### One root -/

/-- `log |(1 - w e^{iφ})(1 - w e^{-iφ})|`. -/
def rootLog (w : ℂ) (φ : ℝ) : ℝ := Real.log ‖1 - 2 * w * (cos φ : ℂ) + w ^ 2‖

theorem root_factor (w : ℂ) (φ : ℝ) : 1 - 2 * w * (cos φ : ℂ) + w ^ 2 =
    (1 - w * Complex.exp (φ * Complex.I)) * (1 - w * Complex.exp (-(φ * Complex.I))) := by
  have h : Complex.exp (φ * Complex.I) * Complex.exp (-(φ * Complex.I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hc : (cos φ : ℂ) = (Complex.exp (φ * Complex.I) + Complex.exp (-(φ * Complex.I))) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul]
  rw [hc]
  linear_combination (-w ^ 2) * h

theorem norm_mul_exp_lt {w : ℂ} (hw : ‖w‖ < 1) (φ : ℝ) :
    ‖w * Complex.exp (φ * Complex.I)‖ < 1 := by
  rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

theorem hasSum_rootLog {w : ℂ} (hw : ‖w‖ < 1) (φ : ℝ) :
    HasSum (fun n : ℕ => -(2 * (w ^ n).re / n * cos (n * φ))) (rootLog w φ) := by
  have h1 := norm_mul_exp_lt hw φ
  have h2 : ‖w * Complex.exp (-(φ * Complex.I))‖ < 1 := by
    simpa using norm_mul_exp_lt hw (-φ)
  have hne {z : ℂ} (hz : ‖z‖ < 1) : ‖1 - z‖ ≠ 0 := by
    rw [norm_ne_zero_iff, sub_ne_zero]
    rintro rfl
    simp at hz
  have hs := Complex.hasSum_re
    ((Complex.hasSum_taylorSeries_neg_log h1).add (Complex.hasSum_taylorSeries_neg_log h2)).neg
  rw [rootLog, root_factor, norm_mul, Real.log_mul (hne h1) (hne h2)]
  convert hs using 1
  · ext n
    have hc : Complex.exp (n * (φ * Complex.I)) + Complex.exp (n * -(φ * Complex.I)) =
        2 * ((cos (n * φ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
    have : (w * Complex.exp (φ * Complex.I)) ^ n / n +
        (w * Complex.exp (-(φ * Complex.I))) ^ n / n =
        ((2 / n * cos (n * φ) : ℝ) : ℂ) * w ^ n := by
      rw [mul_pow, mul_pow, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← add_div, ← mul_add, hc]
      push_cast; ring
    rw [this, Complex.neg_re, Complex.re_ofReal_mul]
    ring
  · rw [Complex.neg_re, Complex.add_re, Complex.neg_re, Complex.neg_re, Complex.log_re,
      Complex.log_re]
    ring

theorem hasSum_rootLog_sub {w : ℂ} (hw : ‖w‖ < 1) (φ : ℝ) :
    HasSum (fun n : ℕ => -(2 * (w ^ n).re / n * (1 - cos (n * φ))))
      (rootLog w 0 - rootLog w φ) := by
  convert (hasSum_rootLog hw 0).sub (hasSum_rootLog hw φ) using 1
  ext n
  rw [mul_zero, cos_zero]; ring

/-- The `n`th term of the divided logarithm of a root factor. -/
def rootTerm (w : ℂ) (m n : ℕ) (θ : ℝ) : ℝ :=
  -(2 * (w ^ n).re / n) * ((1 - cos ((n * m : ℕ) * θ)) / (1 - cos θ))

theorem hasSum_rootTerm {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) (θ : ℝ) :
    HasSum (fun n => rootTerm w m n θ) ((rootLog w 0 - rootLog w (m * θ)) / (1 - cos θ)) := by
  convert (hasSum_rootLog_sub hw (m * θ)).div_const (1 - cos θ) using 1
  ext n
  rw [rootTerm, Nat.cast_mul, mul_assoc (n : ℝ)]; ring

theorem abs_rootTerm_le (w : ℂ) (m n : ℕ) (θ : ℝ) :
    ‖rootTerm w m n θ‖ ≤ 2 * (m : ℝ) ^ 2 * ((n : ℝ) ^ 1 * ‖w‖ ^ n) := by
  have hre : |(w ^ n).re| ≤ ‖w‖ ^ n := (Complex.abs_re_le_norm _).trans_eq (norm_pow _ _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [rootTerm]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [rootTerm, Real.norm_eq_abs, abs_mul, abs_neg, abs_div, abs_mul, abs_two, abs_of_pos hn']
  calc 2 * |(w ^ n).re| / n * |(1 - cos ((n * m : ℕ) * θ)) / (1 - cos θ)|
      ≤ 2 * ‖w‖ ^ n / n * ((n * m : ℕ) : ℝ) ^ 2 := by
        gcongr
        exact fejer_abs_le _ _
    _ = _ := by push_cast; field_simp

theorem summable_rootTerm_bound {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    Summable fun n : ℕ => 2 * (m : ℝ) ^ 2 * ((n : ℝ) ^ 1 * ‖w‖ ^ n) := by
  have h : ‖‖w‖‖ < 1 := by rwa [norm_norm]
  exact (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left (2 * (m : ℝ) ^ 2)

theorem measurable_rootTerm (w : ℂ) (m n : ℕ) : Measurable (rootTerm w m n) := by
  unfold rootTerm; fun_prop

theorem integral_rootTerm (w : ℂ) (m n : ℕ) :
    ∫ θ in (-π)..π, rootTerm w m n θ =
      -(4 * π * m * ((w ^ n).re - if n = 0 then 1 else 0)) := by
  unfold rootTerm
  rw [intervalIntegral.integral_const_mul, integral_fejer]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (n : ℝ) ≠ 0 := by positivity
    rw [ite_eq_right hn.ne']
    push_cast; field_simp; ring

theorem intervalIntegrable_rootLog {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    IntervalIntegrable (fun θ : ℝ => (rootLog w 0 - rootLog w (m * θ)) / (1 - cos θ))
      volume (-π) π := by
  have he : (fun θ : ℝ => (rootLog w 0 - rootLog w (m * θ)) / (1 - cos θ)) =
      fun θ => ∑' n, rootTerm w m n θ := funext fun θ => (hasSum_rootTerm hw m θ).tsum_eq.symm
  rw [he, intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp)
    (Measurable.tsum (measurable_rootTerm w m)).aestronglyMeasurable
    (∑' n : ℕ, 2 * (m : ℝ) ^ 2 * ((n : ℝ) ^ 1 * ‖w‖ ^ n)) (ae_of_all _ fun θ => ?_)
  exact tsum_of_norm_bounded (summable_rootTerm_bound hw m).hasSum fun n => abs_rootTerm_le w m n θ

/-- The divided logarithm of a root factor, integrated term by term. -/
theorem integral_rootLog {w : ℂ} (hw : ‖w‖ < 1) (m : ℕ) :
    ∫ θ in (-π)..π, (rootLog w 0 - rootLog w (m * θ)) / (1 - cos θ) =
      -(4 * π * m * ((1 - w)⁻¹.re - 1)) := by
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence (a := -π) (b := π)
    (F := rootTerm w m) (μ := volume)
    (fun n _ => 2 * (m : ℝ) ^ 2 * ((n : ℝ) ^ 1 * ‖w‖ ^ n))
    (fun n => (measurable_rootTerm w m n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun θ _ => abs_rootTerm_le w m n θ)
    (ae_of_all _ fun _ _ => summable_rootTerm_bound hw m) (by simp)
    (ae_of_all _ fun θ _ => hasSum_rootTerm hw m θ)
  simp only [integral_rootTerm] at h
  exact h.unique (((Complex.hasSum_re (hasSum_geometric_of_norm_lt_one hw)).sub
    (hasSum_ite_eq (0 : ℕ) (1 : ℝ))).mul_left (4 * π * m)).neg

/-- `Re (1 / (1 - w)) ≥ 1/2` in the unit disc. -/
theorem half_le_re_inv {w : ℂ} (hw : ‖w‖ < 1) : 1 / 2 ≤ ((1 - w)⁻¹).re := by
  have h1 : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have h2 : 0 < Complex.normSq (1 - w) := by
    rw [Complex.normSq_pos, sub_ne_zero]
    rintro rfl
    simp at hw
  rw [Complex.inv_re, le_div_iff₀ h2, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  nlinarith

/-- One root `a ∉ [-1, 1]` of a polynomial in `cos θ` contributes at most one. -/
theorem integral_root_le {a : ℂ} (ha : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (t : ℂ) ≠ a) :
    IntervalIntegrable (fun θ : ℝ =>
        (Real.log ‖((1 : ℝ) : ℂ) - a‖ - Real.log ‖((cos θ : ℝ) : ℂ) - a‖) / (1 - cos θ))
        volume (-π) π ∧
      ∫ θ in (-π)..π, (Real.log ‖((1 : ℝ) : ℂ) - a‖ - Real.log ‖((cos θ : ℝ) : ℂ) - a‖) /
        (1 - cos θ) ≤ 2 * π := by
  -- the Joukowski parameter: `2 a w = 1 + w²` with `|w| < 1`
  obtain ⟨w, hw, hwa⟩ : ∃ w : ℂ, ‖w‖ < 1 ∧ 2 * a * w = 1 + w ^ 2 := by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ 2 - 1) (n := 2) (by norm_num)
    have hp : (a - s) * (a + s) = 1 := by linear_combination -hs
    have hn : ‖a - s‖ * ‖a + s‖ = 1 := by rw [← norm_mul, hp, norm_one]
    rcases lt_trichotomy ‖a - s‖ 1 with h | h | h
    · exact ⟨a - s, h, by linear_combination -hs⟩
    · exfalso
      have h2 : (a - s) * (starRingEnd ℂ) (a - s) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h]; simp
      have h0 : a - s ≠ 0 := by intro h0; rw [h0] at h; simp at h
      have h3 : a + s = (starRingEnd ℂ) (a - s) := mul_left_cancel₀ h0 (hp.trans h2.symm)
      have h4 : (((a - s).re : ℝ) : ℂ) = a := by
        rw [Complex.re_eq_add_conj, ← h3]; ring
      refine ha (a - s).re (abs_le.mp ?_) h4
      exact (Complex.abs_re_le_norm _).trans h.le
    · refine ⟨a + s, ?_, by linear_combination -hs⟩
      have : 0 ≤ ‖a + s‖ := norm_nonneg _
      nlinarith
  have hw0 : w ≠ 0 := by rintro rfl; simp at hwa
  have h2w : (2 * w) ≠ 0 := mul_ne_zero two_ne_zero hw0
  have hlog (φ : ℝ) :
      Real.log ‖((cos φ : ℝ) : ℂ) - a‖ = rootLog w φ - Real.log ‖2 * w‖ := by
    have h1 : ((cos φ : ℝ) : ℂ) - a ≠ 0 :=
      sub_ne_zero.mpr (ha _ ⟨neg_one_le_cos φ, cos_le_one φ⟩)
    have h2 : 1 - 2 * w * (cos φ : ℂ) + w ^ 2 = -(2 * w) * ((cos φ : ℂ) - a) := by
      linear_combination -hwa
    rw [rootLog, h2, norm_mul, norm_neg,
      Real.log_mul (norm_ne_zero_iff.mpr h2w) (norm_ne_zero_iff.mpr h1)]
    ring
  have h0 := hlog 0
  rw [cos_zero] at h0
  have he : (fun θ : ℝ => (Real.log ‖((1 : ℝ) : ℂ) - a‖ - Real.log ‖((cos θ : ℝ) : ℂ) - a‖) /
      (1 - cos θ)) = fun θ => (rootLog w 0 - rootLog w ((1 : ℕ) * θ)) / (1 - cos θ) := by
    ext θ
    rw [h0, hlog, Nat.cast_one, one_mul]; ring
  rw [he]
  refine ⟨intervalIntegrable_rootLog hw 1, (integral_rootLog hw 1).trans_le ?_⟩
  have := half_le_re_inv hw
  push_cast
  nlinarith [pi_pos]

/-! ### Lemma 3.1 -/

theorem log_drop_multiset (s : Multiset ℂ) (hs : ∀ a ∈ s, ∀ t ∈ Set.Icc (-1 : ℝ) 1, (t : ℂ) ≠ a) :
    IntervalIntegrable (fun θ : ℝ => (Real.log ‖(s.map fun a => ((1 : ℝ) : ℂ) - a).prod‖ -
        Real.log ‖(s.map fun a => ((cos θ : ℝ) : ℂ) - a).prod‖) / (1 - cos θ)) volume (-π) π ∧
      ∫ θ in (-π)..π, (Real.log ‖(s.map fun a => ((1 : ℝ) : ℂ) - a).prod‖ -
        Real.log ‖(s.map fun a => ((cos θ : ℝ) : ℂ) - a).prod‖) / (1 - cos θ) ≤
          2 * π * Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    obtain ⟨i1, i2⟩ := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have ha := hs a (Multiset.mem_cons_self a s)
    obtain ⟨j1, j2⟩ := integral_root_le ha
    have hsplit (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
        Real.log ‖((a ::ₘ s).map fun a => (t : ℂ) - a).prod‖ = Real.log ‖(t : ℂ) - a‖ +
          Real.log ‖(s.map fun a => (t : ℂ) - a).prod‖ := by
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Real.log_mul]
      · exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ha t ht))
      · refine norm_ne_zero_iff.mpr (Multiset.prod_ne_zero fun h => ?_)
        obtain ⟨b, hb, hb'⟩ := Multiset.mem_map.mp h
        exact hs b (Multiset.mem_cons_of_mem hb) t ht (sub_eq_zero.mp hb')
    have he : (fun θ : ℝ => (Real.log ‖((a ::ₘ s).map fun a => ((1 : ℝ) : ℂ) - a).prod‖ -
        Real.log ‖((a ::ₘ s).map fun a => ((cos θ : ℝ) : ℂ) - a).prod‖) / (1 - cos θ)) =
        fun θ => (Real.log ‖((1 : ℝ) : ℂ) - a‖ - Real.log ‖((cos θ : ℝ) : ℂ) - a‖) / (1 - cos θ) +
          (Real.log ‖(s.map fun a => ((1 : ℝ) : ℂ) - a).prod‖ -
            Real.log ‖(s.map fun a => ((cos θ : ℝ) : ℂ) - a).prod‖) / (1 - cos θ) := by
      ext θ
      rw [hsplit 1 ⟨by norm_num, le_rfl⟩, hsplit _ ⟨neg_one_le_cos θ, cos_le_one θ⟩]
      ring
    rw [he]
    refine ⟨j1.add i1, ?_⟩
    rw [intervalIntegral.integral_add j1 i1, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one, add_comm (2 * π * _)]
    exact add_le_add j2 i2

/-- **Lemma 3.1** for a polynomial in `cos θ`: if `P > 0` on `[-1, 1]`, then
`∫ (log P(1) - log P(cos θ)) / (1 - cos θ) dν ≤ deg P`. The integral converges absolutely. -/
theorem log_drop_polynomial (P : ℝ[X]) (hP : ∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 < P.eval t) :
    IntervalIntegrable (fun θ : ℝ =>
        (Real.log (P.eval 1) - Real.log (P.eval (cos θ))) / (1 - cos θ)) volume (-π) π ∧
      (2 * π)⁻¹ * ∫ θ in (-π)..π, (Real.log (P.eval 1) - Real.log (P.eval (cos θ))) /
        (1 - cos θ) ≤ P.natDegree := by
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ) with hQ
  have hP0 : P ≠ 0 := by
    rintro rfl
    simpa using hP 1 ⟨by norm_num, le_rfl⟩
  have hQ0 : Q ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).mpr hP0
  have hev (t : ℝ) : Q.eval (t : ℂ) = ((P.eval t : ℝ) : ℂ) := by
    rw [hQ, ← Complex.coe_algebraMap, Polynomial.eval_map_algebraMap, Polynomial.aeval_algebraMap_apply]
    simp
  have hsp := IsAlgClosed.splits Q
  have hfac (t : ℝ) : Q.eval (t : ℂ) = Q.leadingCoeff * (Q.roots.map fun a => (t : ℂ) - a).prod := by
    conv_lhs => rw [hsp.eq_prod_roots]
    simp [Polynomial.eval_multiset_prod, Multiset.map_map]
  have hroots : ∀ a ∈ Q.roots, ∀ t ∈ Set.Icc (-1 : ℝ) 1, (t : ℂ) ≠ a := by
    rintro a ha t ht rfl
    have h1 := (Polynomial.mem_roots hQ0).mp ha
    rw [Polynomial.IsRoot, hev, Complex.ofReal_eq_zero] at h1
    exact (hP t ht).ne' h1
  have hlog (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1) : Real.log (P.eval t) =
      Real.log ‖Q.leadingCoeff‖ + Real.log ‖(Q.roots.map fun a => (t : ℂ) - a).prod‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ0)),
      ← norm_mul, ← hfac, hev, Complex.norm_real, Real.norm_of_nonneg (hP t ht).le]
    refine norm_ne_zero_iff.mpr (Multiset.prod_ne_zero fun h => ?_)
    obtain ⟨b, hb, hb'⟩ := Multiset.mem_map.mp h
    exact hroots b hb t ht (sub_eq_zero.mp hb')
  obtain ⟨i1, i2⟩ := log_drop_multiset Q.roots hroots
  have he : (fun θ : ℝ => (Real.log (P.eval 1) - Real.log (P.eval (cos θ))) / (1 - cos θ)) =
      fun θ => (Real.log ‖(Q.roots.map fun a => ((1 : ℝ) : ℂ) - a).prod‖ -
        Real.log ‖(Q.roots.map fun a => ((cos θ : ℝ) : ℂ) - a).prod‖) / (1 - cos θ) := by
    ext θ
    rw [hlog 1 ⟨by norm_num, le_rfl⟩, hlog _ ⟨neg_one_le_cos θ, cos_le_one θ⟩]
    ring
  rw [he]
  refine ⟨i1, ?_⟩
  have hcard : Multiset.card Q.roots = P.natDegree := by
    rw [← hsp.natDegree_eq_card_roots, hQ, Polynomial.natDegree_map]
  rw [hcard] at i2
  rw [inv_mul_le_iff₀ (by positivity)]
  exact i2

/-- An even real trigonometric polynomial of degree at most `D` is a polynomial of degree at most
`D` in `cos θ`. -/
theorem exists_polynomial_cos {D : ℕ} {c : ℤ → ℂ} {ρ : ℝ → ℝ}
    (hρ : ∀ θ : ℝ, (ρ θ : ℂ) =
      ∑ l ∈ Finset.Icc (-(D : ℤ)) D, c l * Complex.exp (l * θ * Complex.I))
    (heven : ∀ θ, ρ (-θ) = ρ θ) :
    ∃ P : ℝ[X], P.natDegree ≤ D ∧ ∀ θ, ρ θ = P.eval (cos θ) := by
  refine ⟨∑ l ∈ Finset.Icc (-(D : ℤ)) D,
    Polynomial.C (c l).re * Polynomial.Chebyshev.T ℝ l, ?_, fun θ => ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l hl => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]
    have := Finset.mem_Icc.mp hl
    omega
  · have h1 : ((ρ θ : ℝ) : ℂ) = ∑ l ∈ Finset.Icc (-(D : ℤ)) D, c l * ((cos (l * θ) : ℝ) : ℂ) := by
      have h2 : ((ρ θ : ℝ) : ℂ) = ((ρ θ : ℂ) + (ρ (-θ) : ℂ)) / 2 := by rw [heven]; ring
      rw [h2, hρ, hρ, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Complex.ofReal_cos, Complex.cos]
      push_cast; ring_nf
    have h3 := congrArg Complex.re h1
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    rw [h3, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Polynomial.eval_C_mul, Polynomial.Chebyshev.T_real_cos, Complex.re_mul_ofReal]

/-- **Lemma 3.1 (logarithmic drop).** Let `ρ(θ) = ∑_{|l| ≤ D} c_l e^{ilθ}` be even and strictly
positive. Then `∫ (log ρ(0) - log ρ(θ)) / (1 - cos θ) dν ≤ D`, with absolute convergence. -/
theorem log_drop {D : ℕ} {c : ℤ → ℂ} {ρ : ℝ → ℝ}
    (hρ : ∀ θ : ℝ, (ρ θ : ℂ) =
      ∑ l ∈ Finset.Icc (-(D : ℤ)) D, c l * Complex.exp (l * θ * Complex.I))
    (heven : ∀ θ, ρ (-θ) = ρ θ) (hpos : ∀ θ, 0 < ρ θ) :
    IntervalIntegrable (fun θ : ℝ => (Real.log (ρ 0) - Real.log (ρ θ)) / (1 - cos θ))
        volume (-π) π ∧
      (2 * π)⁻¹ * ∫ θ in (-π)..π, (Real.log (ρ 0) - Real.log (ρ θ)) / (1 - cos θ) ≤ D := by
  obtain ⟨P, hD, hP⟩ := exists_polynomial_cos hρ heven
  have h := log_drop_polynomial P fun t ht => by
    rw [← cos_arccos ht.1 ht.2, ← hP]; exact hpos _
  have h0 := hP 0
  rw [cos_zero] at h0
  simp only [← hP, ← h0] at h
  exact ⟨h.1, h.2.trans (by exact_mod_cast hD)⟩

/-- The limit used in the manuscript's proof of Lemma 3.1: the divided Poisson kernel
`P_y(θ) / (1 - y) = (1 + y) / (1 - 2y cos θ + y²)` may be replaced by its limit `1 / (1 - cos θ)`
under the integral sign, for every `f` such that `f(θ) / (1 - cos θ)` is integrable. -/
theorem tendsto_divided_poisson {f : ℝ → ℝ} (hf : Measurable f)
    (hint : IntervalIntegrable (fun θ : ℝ => f θ / (1 - cos θ)) volume (-π) π) :
    Tendsto (fun y : ℝ => ∫ θ in (-π)..π, f θ * ((1 + y) / (1 - 2 * y * cos θ + y ^ 2)))
      (𝓝[<] 1) (𝓝 (∫ θ in (-π)..π, f θ / (1 - cos θ))) := by
  have hy : ∀ᶠ y : ℝ in 𝓝[<] 1, 1 / 3 ≤ y ∧ y < 1 := by
    filter_upwards [Ico_mem_nhdsLT (show (1 / 3 : ℝ) < 1 by norm_num)] with y hy using hy
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun θ => 2 * ‖f θ / (1 - cos θ)‖) ?_ ?_ (hint.norm.const_mul 2) ?_
  · exact Eventually.of_forall fun y => (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [hy] with y hy
    filter_upwards [ae_cos_ne_one] with θ hθ _
    have h1 : 0 < 1 - cos θ := (one_sub_cos_nonneg θ).lt_of_ne' (sub_ne_zero.mpr (Ne.symm hθ))
    have h2 : 2 * y * (1 - cos θ) ≤ 1 - 2 * y * cos θ + y ^ 2 := by nlinarith [sq_nonneg (1 - y)]
    have h3 : 0 < 2 * y * (1 - cos θ) := by have := hy.1; positivity
    have h4 : ‖(1 + y) / (1 - 2 * y * cos θ + y ^ 2)‖ ≤ 2 / (1 - cos θ) := by
      rw [Real.norm_of_nonneg (div_nonneg (by linarith [hy.1]) (h3.le.trans h2)),
        div_le_div_iff₀ (h3.trans_le h2) h1]
      nlinarith [hy.1]
    calc ‖f θ * ((1 + y) / (1 - 2 * y * cos θ + y ^ 2))‖
        = ‖f θ‖ * ‖(1 + y) / (1 - 2 * y * cos θ + y ^ 2)‖ := norm_mul _ _
      _ ≤ ‖f θ‖ * (2 / (1 - cos θ)) := mul_le_mul_of_nonneg_left h4 (norm_nonneg _)
      _ = 2 * ‖f θ / (1 - cos θ)‖ := by rw [norm_div, Real.norm_of_nonneg h1.le]; ring
  · filter_upwards [ae_cos_ne_one] with θ hθ _
    have h1 : 1 - cos θ ≠ 0 := sub_ne_zero.mpr (Ne.symm hθ)
    have h2 : f θ / (1 - cos θ) = f θ * ((1 + 1) / (1 - 2 * 1 * cos θ + 1 ^ 2)) := by
      rw [show (1 - 2 * 1 * cos θ + 1 ^ 2 : ℝ) = 2 * (1 - cos θ) by ring]
      field_simp; ring
    rw [h2]
    refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
    refine continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    rw [show (1 - 2 * 1 * cos θ + 1 ^ 2 : ℝ) = 2 * (1 - cos θ) by ring]
    exact mul_ne_zero two_ne_zero h1

/-! ### Lemma 3.2 -/

theorem sin_sq_eq_fejer (j : ℕ) (θ : ℝ) : sin (j * θ) ^ 2 / (1 - cos θ) =
    1 / 2 * ((1 - cos ((2 * j : ℕ) * θ)) / (1 - cos θ)) := by
  rw [show ((2 * j : ℕ) : ℝ) * θ = 2 * (j * θ) by push_cast; ring, cos_two_mul, sin_sq]
  ring

theorem intervalIntegrable_sin_sq (j : ℕ) :
    IntervalIntegrable (fun θ : ℝ => sin (j * θ) ^ 2 / (1 - cos θ)) volume (-π) π := by
  simp only [sin_sq_eq_fejer]
  exact (fejer_intervalIntegrable _).const_mul _

/-- **Lemma 3.2, first identity**: `∫ sin²(jθ) / (1 - cos θ) dν = j`. -/
theorem integral_sin_sq_div (j : ℕ) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, sin (j * θ) ^ 2 / (1 - cos θ) = j := by
  simp only [sin_sq_eq_fejer]
  rw [intervalIntegral.integral_const_mul, integral_fejer]
  push_cast; field_simp

theorem lintegral_log_cos {j : ℕ} (hj : j ≠ 0) :
    ∫⁻ θ in Set.Ioc (-π) π, ENNReal.ofReal (-Real.log |cos (j * θ)| / (1 - cos θ)) =
      ENNReal.ofReal (2 * π * j) := by
  -- `a_n ↑ 1` and `Π_a(z) = (1 + a z^{2j}) / (1 + a)`
  set a : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2) with ha
  have ha0 (n : ℕ) : 0 < a n := by
    simp only [ha]; rw [sub_pos, div_lt_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ha1 (n : ℕ) : a n < 1 := by simp only [ha]; rw [sub_lt_self_iff]; positivity
  have hmono : Monotone a := fun n m h => by
    simp only [ha]
    have : (n : ℝ) ≤ m := by exact_mod_cast h
    gcongr
  have hlim : Tendsto a atTop (𝓝 1) := by
    have : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  have hw (n : ℕ) : ‖((-a n : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (ha0 n).le]; exact ha1 n
  -- the approximants
  set g : ℝ → ℝ → ℝ := fun t θ => -Real.log (1 - t * sin (j * θ) ^ 2) / 2 / (1 - cos θ) with hg
  set t : ℕ → ℝ := fun n => 4 * a n / (1 + a n) ^ 2 with ht
  have ht0 (n : ℕ) : 0 ≤ t n := by have := ha0 n; simp only [ht]; positivity
  have ht1 (n : ℕ) : t n < 1 := by
    have h0 := ha0 n
    have h1 := ha1 n
    simp only [ht]
    rw [div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (sub_pos.mpr h1)]
  have htm : Monotone t := fun n m h => by
    have h0 := ha0 n
    have h1 := ha1 n
    have h2 := ha0 m
    have h3 := ha1 m
    have h4 := hmono h
    simp only [ht]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (a m - a n) * (1 - a n * a m) :=
      mul_nonneg (sub_nonneg.mpr h4) (by nlinarith)
    nlinarith
  have htl : Tendsto t atTop (𝓝 1) := by
    have : (1 : ℝ) = 4 * 1 / (1 + 1) ^ 2 := by norm_num
    rw [this]
    exact (hlim.const_mul 4).div ((hlim.const_add 1).pow 2) (by norm_num)
  have hpos (n : ℕ) (θ : ℝ) : 0 < 1 - t n * sin (j * θ) ^ 2 := by
    nlinarith [ht0 n, ht1 n, sin_sq_le_one (j * θ), sq_nonneg (sin (j * θ))]
  have hroot (n : ℕ) (θ : ℝ) : g (t n) θ =
      1 / 2 * ((rootLog ((-a n : ℝ) : ℂ) 0 - rootLog ((-a n : ℝ) : ℂ) ((2 * j : ℕ) * θ)) /
        (1 - cos θ)) := by
    have h0 := ha0 n
    have h1 (φ : ℝ) : rootLog ((-a n : ℝ) : ℂ) φ = Real.log (1 + 2 * a n * cos φ + a n ^ 2) := by
      have h2 : (1 - 2 * ((-a n : ℝ) : ℂ) * (cos φ : ℂ) + ((-a n : ℝ) : ℂ) ^ 2) =
          ((1 + 2 * a n * cos φ + a n ^ 2 : ℝ) : ℂ) := by push_cast; ring
      rw [rootLog, h2, Complex.norm_real, Real.norm_of_nonneg]
      nlinarith [neg_one_le_cos φ, sq_nonneg (1 - a n)]
    have h3 : 1 + 2 * a n * cos ((2 * j : ℕ) * θ) + a n ^ 2 =
        (1 + a n) ^ 2 * (1 - t n * sin (j * θ) ^ 2) := by
      rw [show ((2 * j : ℕ) : ℝ) * θ = 2 * (j * θ) by push_cast; ring, cos_two_mul, cos_sq']
      simp only [ht]; field_simp; ring
    simp only [hg]
    rw [h1, h1, h3, cos_zero, show 1 + 2 * a n * 1 + a n ^ 2 = (1 + a n) ^ 2 by ring,
      Real.log_mul (by positivity) (hpos n θ).ne']
    ring
  have hI (n : ℕ) : ∫⁻ θ in Set.Ioc (-π) π, ENNReal.ofReal (g (t n) θ) =
      ENNReal.ofReal (4 * π * j * (1 - (1 + a n)⁻¹)) := by
    have h0 := ha0 n
    have hi : IntervalIntegrable (g (t n)) volume (-π) π := by
      rw [show g (t n) = _ from funext (hroot n)]
      exact (intervalIntegrable_rootLog (hw n) (2 * j)).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le (by linarith [pi_pos])]
    · congr 1
      simp only [hroot]
      rw [intervalIntegral.integral_const_mul, integral_rootLog (hw n)]
      have : ((1 - ((-a n : ℝ) : ℂ))⁻¹).re = (1 + a n)⁻¹ := by
        rw [show (1 - ((-a n : ℝ) : ℂ))⁻¹ = (((1 + a n)⁻¹ : ℝ) : ℂ) by push_cast; ring,
          Complex.ofReal_re]
      rw [this]; push_cast; ring
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])).mp hi
    · refine ae_of_all _ fun θ => ?_
      simp only [hg]
      refine div_nonneg (div_nonneg (neg_nonneg.mpr (Real.log_nonpos (hpos n θ).le ?_)) zero_le_two)
        (one_sub_cos_nonneg θ)
      nlinarith [ht0 n, sq_nonneg (sin (j * θ))]
  have hL := lintegral_tendsto_of_tendsto_of_monotone (μ := volume.restrict (Set.Ioc (-π) π))
    (f := fun n θ => ENNReal.ofReal (g (t n) θ))
    (F := fun θ => ENNReal.ofReal (-Real.log |cos (j * θ)| / (1 - cos θ)))
    (fun n => (by simp only [hg]; fun_prop : Measurable _).aemeasurable)
    (ae_of_all _ fun θ n m h => by
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [hg]
      have h1 := htm h
      have h2 := hpos m θ
      have h3 := one_sub_cos_nonneg θ
      have h4 := sq_nonneg (sin (j * θ))
      gcongr)
    (ae_restrict_of_ae (by
      filter_upwards [ae_cos_mul_ne_zero hj] with θ hθ
      refine ENNReal.tendsto_ofReal ?_
      have h1 : -Real.log |cos (j * θ)| / (1 - cos θ) = g 1 θ := by
        simp only [hg]
        rw [one_mul, ← cos_sq', ← sq_abs, Real.log_pow]
        push_cast; ring
      rw [h1]
      simp only [hg]
      refine ((Tendsto.log ?_ ?_).neg.div_const 2).div_const _
      · exact tendsto_const_nhds.sub (htl.mul_const _)
      · rw [one_mul, ← cos_sq']; exact pow_ne_zero 2 hθ))
  refine tendsto_nhds_unique hL ?_
  simp only [hI]
  refine ENNReal.tendsto_ofReal ?_
  have : 2 * π * j = 4 * π * j * (1 - (1 + 1 : ℝ)⁻¹) := by norm_num; ring
  rw [this]
  exact tendsto_const_nhds.mul (tendsto_const_nhds.sub ((hlim.const_add 1).inv₀ (by norm_num)))

theorem neg_log_cos_div_nonneg (j : ℕ) (θ : ℝ) :
    0 ≤ -Real.log |cos (j * θ)| / (1 - cos θ) :=
  div_nonneg (neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) (abs_cos_le_one _)))
    (one_sub_cos_nonneg θ)

theorem intervalIntegrable_log_cos {j : ℕ} (hj : j ≠ 0) :
    IntervalIntegrable (fun θ : ℝ => -Real.log |cos (j * θ)| / (1 - cos θ)) volume (-π) π := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [pi_pos])]
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (neg_log_cos_div_nonneg j)), lintegral_log_cos hj]
  exact ENNReal.ofReal_lt_top

/-- **Lemma 3.2, second identity**: `∫ -log |cos(jθ)| / (1 - cos θ) dν = j` for `j ≥ 1`, with
absolute convergence (`intervalIntegrable_log_cos`). -/
theorem integral_log_cos_div {j : ℕ} (hj : j ≠ 0) :
    (2 * π)⁻¹ * ∫ θ in (-π)..π, -Real.log |cos (j * θ)| / (1 - cos θ) = j := by
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (neg_log_cos_div_nonneg j))
      (by fun_prop : Measurable _).aestronglyMeasurable, lintegral_log_cos hj,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

end Paper1Signs
