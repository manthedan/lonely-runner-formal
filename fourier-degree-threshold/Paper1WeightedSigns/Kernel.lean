module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# The continuous binomial weight `b_N` (Lemma 3.4)

`b_N(x) = ∫_{-1/2}^{1/2} cos^{2N}(πu) e(-ux) du` is defined here with `cos(2πux)` in place of
`e(-ux)`; `b_eq_fourier` shows that the two agree.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real MeasureTheory intervalIntegral Filter Topology
open scoped Interval

/-- Equation (3.7): the continuous binomial weight
`b_N(x) = ∫_{-1/2}^{1/2} cos^{2N}(πu) e(-ux) du`. -/
def b (N : ℕ) (x : ℝ) : ℝ :=
  ∫ u in (-(1 / 2) : ℝ)..(1 / 2), cos (π * u) ^ (2 * N) * cos (2 * π * u * x)

theorem b_neg (N : ℕ) (x : ℝ) : b N (-x) = b N x := by simp [b]

theorem b_integrand_continuous (N : ℕ) (x : ℝ) :
    Continuous fun u : ℝ => cos (π * u) ^ (2 * N) * cos (2 * π * u * x) := by fun_prop

/-- `b_N(x)` is the integral with the complex exponential `e(-ux) = exp(-2πiux)`. -/
theorem b_eq_fourier (N : ℕ) (x : ℝ) :
    (b N x : ℂ) = ∫ u in (-(1 / 2) : ℝ)..(1 / 2),
      ((cos (π * u) ^ (2 * N) : ℝ) : ℂ) * Complex.exp (-(2 * π * u * x * Complex.I)) := by
  have hs : ∫ u in (-(1 / 2) : ℝ)..(1 / 2), cos (π * u) ^ (2 * N) * sin (2 * π * u * x) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -(1 / 2 : ℝ)) (b := 1 / 2)
      fun u : ℝ => cos (π * u) ^ (2 * N) * sin (2 * π * u * x)
    simp only [mul_neg, neg_mul, cos_neg, sin_neg, neg_neg, intervalIntegral.integral_neg] at h
    linarith
  have hc : Continuous fun u : ℝ => cos (π * u) ^ (2 * N) * sin (2 * π * u * x) := by fun_prop
  have he (u : ℝ) : ((cos (π * u) ^ (2 * N) : ℝ) : ℂ) * Complex.exp (-(2 * π * u * x * Complex.I)) =
      ((cos (π * u) ^ (2 * N) * cos (2 * π * u * x) : ℝ) : ℂ) -
        ((cos (π * u) ^ (2 * N) * sin (2 * π * u * x) : ℝ) : ℂ) * Complex.I := by
    have : (-(2 * π * u * x * Complex.I) : ℂ) = ((-(2 * π * u * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
    push_cast; ring
  simp only [he]
  rw [intervalIntegral.integral_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hs, b]
  · simp
  · exact (Complex.continuous_ofReal.comp (b_integrand_continuous N x)).intervalIntegrable _ _
  · exact ((Complex.continuous_ofReal.comp hc).mul continuous_const).intervalIntegrable _ _

theorem b_zero (x : ℝ) : b 0 x = sinc (π * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [b]; norm_num
  · have h : ∀ u ∈ Set.uIcc (-(1 / 2) : ℝ) (1 / 2),
        HasDerivAt (fun u => sin (2 * π * u * x) / (2 * π * x)) (cos (2 * π * u * x)) u := by
      intro u _
      have h1 : HasDerivAt (fun u : ℝ => 2 * π * u * x) (2 * π * x) u := by
        simpa using ((hasDerivAt_id u).const_mul (2 * π)).mul_const x
      have h2 := h1.sin.div_const (2 * π * x)
      have h3 : 2 * π * x ≠ 0 := by positivity
      rwa [mul_div_cancel_right₀ _ h3] at h2
    have := integral_eq_sub_of_hasDerivAt h (Continuous.intervalIntegrable (by fun_prop) _ _)
    simp only [b, mul_zero, pow_zero, one_mul]
    rw [this, sinc_of_ne_zero (by positivity)]
    rw [show 2 * π * (1 / 2) * x = π * x by ring, show 2 * π * -(1 / 2) * x = -(π * x) by ring,
      sin_neg]
    field_simp
    ring

/-- **The recursion of Lemma 3.4** (two integrations by parts):
`(l² - x²) b_l(x) = ½ l (2l - 1) b_{l-1}(x)`, written with `l = N + 1`. It holds for every real `x`,
including `x = ±l`. -/
theorem b_recursion (N : ℕ) (x : ℝ) :
    (((N + 1 : ℕ) : ℝ) ^ 2 - x ^ 2) * b (N + 1) x =
      1 / 2 * ((N + 1 : ℕ) : ℝ) * (2 * ((N + 1 : ℕ) : ℝ) - 1) * b N x := by
  set l : ℝ := ((N + 1 : ℕ) : ℝ) with hl
  -- `H = φ' cos(2πux) + φ · 2πx sin(2πux)` with `φ = cos^{2l}(πu)`
  let H : ℝ → ℝ := fun u =>
    -(2 * l * π) * cos (π * u) ^ (2 * N + 1) * sin (π * u) * cos (2 * π * u * x)
    + cos (π * u) ^ (2 * N + 2) * (2 * π * x) * sin (2 * π * u * x)
  have hH : ∀ u ∈ Set.uIcc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt H
      (-(4 * π ^ 2) * (l ^ 2 - x ^ 2) * (cos (π * u) ^ (2 * (N + 1)) * cos (2 * π * u * x)) +
        2 * π ^ 2 * l * (2 * l - 1) * (cos (π * u) ^ (2 * N) * cos (2 * π * u * x))) u := by
    intro u _
    have h1 : HasDerivAt (fun u : ℝ => π * u) π u := by simpa using (hasDerivAt_id u).const_mul π
    have h2 : HasDerivAt (fun u : ℝ => 2 * π * u * x) (2 * π * x) u := by
      simpa using ((hasDerivAt_id u).const_mul (2 * π)).mul_const x
    have h3 := (((h1.cos.pow (2 * N + 1)).const_mul (-(2 * l * π))).mul h1.sin).mul h2.cos
    have h4 := ((h1.cos.pow (2 * N + 2)).mul_const (2 * π * x)).mul h2.sin
    refine (h3.add h4).congr_deriv ?_
    have hs : sin (π * u) ^ 2 = 1 - cos (π * u) ^ 2 := by rw [sin_sq]
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel, hl]
    rw [show 2 * N + 2 - 1 = 2 * N + 1 by omega]
    push_cast
    generalize cos (2 * π * u * x) = C
    generalize sin (2 * π * u * x) = D
    generalize cos (π * u) = c at hs ⊢
    generalize sin (π * u) = s at hs ⊢
    linear_combination (2 * ((N : ℝ) + 1) * (2 * N + 1) * π ^ 2 * c ^ (2 * N) * C) * hs
  have h := integral_eq_sub_of_hasDerivAt hH (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hc1 : cos (π * (1 / 2)) = 0 := by rw [mul_one_div, cos_pi_div_two]
  have hc2 : cos (π * -(1 / 2)) = 0 := by rw [mul_neg, cos_neg, hc1]
  have hH1 : H (1 / 2) = 0 := by simp only [H, hc1]; simp
  have hH2 : H (-(1 / 2)) = 0 := by simp only [H, hc2]; simp
  rw [intervalIntegral.integral_add
    (((b_integrand_continuous (N + 1) x).const_mul _).intervalIntegrable _ _)
    (((b_integrand_continuous N x).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hH1, hH2] at h
  change -(4 * π ^ 2) * (l ^ 2 - x ^ 2) * b (N + 1) x + 2 * π ^ 2 * l * (2 * l - 1) * b N x
    = 0 - 0 at h
  have hpi : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hpi
  linear_combination -h

theorem b_zero_pos (N : ℕ) : 0 < b N 0 := by
  refine intervalIntegral_pos_of_pos_on ((b_integrand_continuous N 0).intervalIntegrable _ _)
    (fun u hu => ?_) (by norm_num)
  rw [mul_zero, cos_zero, mul_one]
  refine pow_pos (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) _ <;> nlinarith [hu.1, hu.2, pi_pos]

/-- `b_N(0) = C(2N, N) / 4^N`. -/
theorem b_at_zero (N : ℕ) : b N 0 = N.centralBinom / 4 ^ N := by
  induction N with
  | zero => simp [b_zero]
  | succ N ih =>
    have h := b_recursion N 0
    have hc : ((N : ℝ) + 1) * (N + 1).centralBinom = 2 * (2 * N + 1) * N.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ N
    rw [ih] at h
    push_cast at h
    have hN : (0 : ℝ) < N + 1 := by positivity
    have h4 : (0 : ℝ) < 4 ^ N := by positivity
    have h' : ((N : ℝ) + 1) * b (N + 1) 0 = (2 * N + 1) / 2 * (N.centralBinom / 4 ^ N) := by
      apply mul_left_cancel₀ hN.ne'
      linear_combination h
    apply mul_left_cancel₀ hN.ne'
    rw [h', ← mul_div_assoc ((N : ℝ) + 1), hc, pow_succ]
    field_simp
    ring

/-- The normalized weight `b_N(x) / b_N(0)`. -/
def bbar (N : ℕ) (x : ℝ) : ℝ := b N x / b N 0

theorem bbar_step (N : ℕ) (x : ℝ) :
    bbar N x = (1 - x ^ 2 / ((N + 1 : ℕ) : ℝ) ^ 2) * bbar (N + 1) x := by
  have h1 := b_recursion N x
  have h2 := b_recursion N 0
  have hl : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
  have p1 := b_zero_pos N
  have p2 := b_zero_pos (N + 1)
  set l : ℝ := ((N + 1 : ℕ) : ℝ)
  have hl1 : 0 < 2 * l - 1 := by
    have : (1 : ℝ) ≤ l := by simp only [l]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    linarith
  have hk : 1 / 2 * l * (2 * l - 1) ≠ 0 := by positivity
  rw [bbar, bbar, div_eq_iff p1.ne']
  apply mul_left_cancel₀ hk
  rw [← h1]
  have : 1 / 2 * l * (2 * l - 1) * ((1 - x ^ 2 / l ^ 2) * (b (N + 1) x / b (N + 1) 0) * b N 0) =
      (1 - x ^ 2 / l ^ 2) * (b (N + 1) x / b (N + 1) 0) * ((l ^ 2 - 0 ^ 2) * b (N + 1) 0) := by
    rw [h2]; ring
  rw [this]
  field_simp
  ring

theorem bbar_prod (N M : ℕ) (x : ℝ) :
    bbar N x =
      (∏ k ∈ Finset.range M, (1 - x ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2)) * bbar (N + M) x := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [ih, Finset.prod_range_succ, bbar_step (N + M) x, mul_assoc]
    congr 3
    push_cast; ring

/-- A quantitative form of the weak convergence used in the proof of Lemma 3.4. -/
theorem one_sub_bbar_le (N : ℕ) (x : ℝ) : 1 - bbar N x ≤ π ^ 2 * x ^ 2 / (4 * (N + 1)) := by
  have p1 := b_zero_pos N
  have h2 := b_recursion N 0
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hb : b (N + 1) 0 = (2 * N + 1) / (2 * (N + 1)) * b N 0 := by
    have : ((N : ℝ) + 1) * b (N + 1) 0 = (2 * N + 1) / 2 * b N 0 := by
      apply mul_left_cancel₀ hN.ne'
      linear_combination h2
    apply mul_left_cancel₀ hN.ne'
    rw [this]; field_simp
  have key : b N 0 - b N x ≤ π ^ 2 * x ^ 2 / 2 * (b N 0 - b (N + 1) 0) := by
    simp only [b]
    rw [← intervalIntegral.integral_sub ((b_integrand_continuous N 0).intervalIntegrable _ _)
      ((b_integrand_continuous N x).intervalIntegrable _ _),
      ← intervalIntegral.integral_sub ((b_integrand_continuous N 0).intervalIntegrable _ _)
      ((b_integrand_continuous (N + 1) 0).intervalIntegrable _ _),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by norm_num)
      (((b_integrand_continuous N 0).sub (b_integrand_continuous N x)).intervalIntegrable _ _)
      ((((b_integrand_continuous N 0).sub (b_integrand_continuous (N + 1) 0)).const_mul
        _).intervalIntegrable _ _) fun u hu => ?_
    have hu' : |π * u| ≤ π / 2 := by
      rw [abs_mul, abs_of_pos pi_pos]
      have : |u| ≤ 1 / 2 := abs_le.mpr ⟨hu.1, hu.2⟩
      nlinarith [pi_pos]
    have h3 := mul_abs_le_abs_sin hu'
    have h4 : (2 * u) ^ 2 ≤ sin (π * u) ^ 2 := by
      rw [← sq_abs (sin (π * u)), ← sq_abs (2 * u)]
      refine pow_le_pow_left₀ (abs_nonneg _) (le_trans (le_of_eq ?_) h3) 2
      rw [abs_mul, abs_mul, abs_of_pos pi_pos, abs_of_pos (zero_lt_two' ℝ)]
      field_simp
    have h5 := one_sub_sq_div_two_le_cos (x := 2 * π * u * x)
    have h6 : 0 ≤ cos (π * u) ^ (2 * N) := by rw [pow_mul]; positivity
    have h7 : 1 - cos (2 * π * u * x) ≤ π ^ 2 * x ^ 2 / 2 * sin (π * u) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ π ^ 2 * x ^ 2 / 2)
      nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 h6
    simp only [mul_zero, cos_zero, mul_one]
    calc cos (π * u) ^ (2 * N) - cos (π * u) ^ (2 * N) * cos (2 * π * u * x)
        = cos (π * u) ^ (2 * N) * (1 - cos (2 * π * u * x)) := by ring
      _ ≤ _ := h8
      _ = _ := by rw [sin_sq, mul_add, pow_add]; ring
  have hd : b N 0 - b (N + 1) 0 = b N 0 / (2 * (N + 1)) := by rw [hb]; field_simp; ring
  rw [hd] at key
  have : 1 - bbar N x = (b N 0 - b N x) / b N 0 := by rw [bbar]; field_simp
  rw [this, div_le_iff₀ p1]
  refine key.trans_eq ?_
  field_simp
  ring

theorem b_le_b_zero (N : ℕ) (x : ℝ) : |b N x| ≤ b N 0 := by
  rw [b, b, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (by norm_num) (ae_of_all _ fun u _ => ?_)
    ((b_integrand_continuous N 0).intervalIntegrable _ _)
  have h6 : 0 ≤ cos (π * u) ^ (2 * N) := by rw [pow_mul]; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h6, mul_zero, cos_zero]
  exact mul_le_mul_of_nonneg_left (abs_cos_le_one _) h6

theorem bbar_le_one (N : ℕ) (x : ℝ) : bbar N x ≤ 1 := by
  rw [bbar, div_le_one (b_zero_pos N)]
  exact (le_abs_self _).trans (b_le_b_zero N x)

theorem tendsto_bbar (N : ℕ) (x : ℝ) : Tendsto (fun M : ℕ => bbar (N + M) x) atTop (𝓝 1) := by
  have h : Tendsto (fun M : ℕ => 1 - π ^ 2 * x ^ 2 / (4 * (((N + M : ℕ) : ℝ) + 1)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun M : ℕ => 4 * (((N + M : ℕ) : ℝ) + 1)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by norm_num) (tendsto_atTop_add_const_right _ _ ?_)
      exact tendsto_natCast_atTop_atTop.comp
        (tendsto_add_atTop_nat N |>.congr fun M => add_comm M N)
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (h1.const_div_atTop (π ^ 2 * x ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun M => ?_)
    fun M => bbar_le_one _ x
  have := one_sub_bbar_le (N + M) x
  simp only
  linarith

theorem summable_shifted (N : ℕ) (x : ℝ) :
    Summable fun k : ℕ => -(x ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2) := by
  have h := (summable_nat_add_iff (N + 1)).mpr
    (Real.summable_one_div_nat_pow (p := 2).mpr (by norm_num))
  refine ((h.mul_left (x ^ 2)).neg).congr fun k => ?_
  rw [add_comm k (N + 1), mul_one_div]

/-- **Lemma 3.4, product formula**: `b_N(x) / b_N(0) = ∏_{l > N} (1 - x² / l²)`. -/
theorem hasProd_bbar (N : ℕ) (x : ℝ) :
    HasProd (fun k : ℕ => 1 - x ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2) (b N x / b N 0) := by
  have hm : Multipliable fun k : ℕ => 1 - x ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2 := by
    simpa only [← sub_eq_add_neg] using Real.multipliable_one_add_of_summable (summable_shifted N x)
  have h1 := hm.hasProd.tendsto_prod_nat
  have h2 := h1.mul (tendsto_bbar N x)
  simp only [← bbar_prod, mul_one] at h2
  have := tendsto_nhds_unique tendsto_const_nhds h2
  rw [bbar] at this
  rw [this]
  exact hm.hasProd

/-- Lemma 3.4: `b_N > 0` on `(-N-1, N+1)`, and in particular on `[-N/2, N/2]`. -/
theorem b_pos {N : ℕ} {x : ℝ} (hx : |x| < N + 1) : 0 < b N x := by
  obtain ⟨M, hM⟩ := ((tendsto_bbar N x).eventually (lt_mem_nhds (zero_lt_one' ℝ))).exists
  have h : 0 < bbar N x := by
    rw [bbar_prod N M x]
    refine mul_pos (Finset.prod_pos fun k _ => ?_) hM
    have hl : (N : ℝ) + 1 ≤ ((N + 1 + k : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hl0 : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := by positivity
    rw [sub_pos, div_lt_one (by positivity), ← sq_abs x]
    exact pow_lt_pow_left₀ (hx.trans_le hl) (abs_nonneg _) two_ne_zero
  rw [bbar] at h
  exact (div_pos_iff_of_pos_right (b_zero_pos N)).mp h

theorem sum_inv_sq_ge (N M : ℕ) :
    1 / ((N : ℝ) + 1) - 1 / ((N + M : ℕ) + 1 : ℝ) ≤
      ∑ k ∈ Finset.range M, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have : 1 / ((N + M : ℕ) + 1 : ℝ) - 1 / ((N + (M + 1) : ℕ) + 1 : ℝ) ≤
        1 / ((N + 1 + M : ℕ) : ℝ) ^ 2 := by
      push_cast
      have h : (0 : ℝ) < N + M + 1 := by positivity
      rw [show (N : ℝ) + 1 + M = N + M + 1 by ring,
        show (N : ℝ) + (M + 1) + 1 = N + M + 1 + 1 by ring,
        div_sub_div _ _ h.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- **Lemma 3.4, logarithmic drop** (3.4): for `|x| ≤ N/2` and `|y| ≤ 1`,
`log b_N(yx) - log b_N(x) ≥ (1 - y²) x² / (N + 1)`, and `N + 1 ≤ 2N`. -/
theorem b_log_drop {N : ℕ} {x y : ℝ} (hx : |x| ≤ N / 2) (hy : |y| ≤ 1) :
    (1 - y ^ 2) * x ^ 2 / (N + 1) ≤ log (b N (y * x)) - log (b N x) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hx1 : |x| < N + 1 := by linarith
  have hyx : |y * x| < N + 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
  have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
  have posb (t : ℝ) (ht : |t| < N + 1) (M : ℕ) : 0 < bbar (N + M) t :=
    div_pos (b_pos (ht.trans_le (by push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])))
      (b_zero_pos _)
  have posf (t : ℝ) (ht : |t| < N + 1) (k : ℕ) : 0 < 1 - t ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2 := by
    have hl : (N : ℝ) + 1 ≤ ((N + 1 + k : ℕ) : ℝ) := by
      push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hl0 : (0 : ℝ) < ((N + 1 + k : ℕ) : ℝ) := by positivity
    rw [sub_pos, div_lt_one (by positivity), ← sq_abs t]
    exact pow_lt_pow_left₀ (ht.trans_le hl) (abs_nonneg _) two_ne_zero
  have hlog (t : ℝ) (ht : |t| < N + 1) (M : ℕ) : log (b N t) = log (b N 0) +
      ∑ k ∈ Finset.range M, log (1 - t ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2) + log (bbar (N + M) t) := by
    have : b N t = b N 0 * bbar N t := by rw [bbar]; field_simp [(b_zero_pos N).ne']
    rw [this, bbar_prod N M t, log_mul (b_zero_pos N).ne'
      (mul_pos (Finset.prod_pos fun k _ => posf t ht k) (posb t ht M)).ne',
      log_mul (Finset.prod_pos fun k _ => posf t ht k).ne' (posb t ht M).ne',
      log_prod fun k _ => (posf t ht k).ne', add_assoc]
  -- the inequality with the tail of the product after `M` factors
  have hfin (M : ℕ) : (1 - y ^ 2) * x ^ 2 * (1 / ((N : ℝ) + 1) - 1 / ((N + M : ℕ) + 1 : ℝ)) +
      (log (bbar (N + M) (y * x)) - log (bbar (N + M) x)) ≤ log (b N (y * x)) - log (b N x) := by
    rw [hlog _ hyx M, hlog _ hx1 M]
    have h1 : (1 - y ^ 2) * x ^ 2 * ∑ k ∈ Finset.range M, 1 / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
        ∑ k ∈ Finset.range M, log (1 - (y * x) ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2) -
          ∑ k ∈ Finset.range M, log (1 - x ^ 2 / ((N + 1 + k : ℕ) : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have p := posf x hx1 k
      have q := posf (y * x) hyx k
      set L : ℝ := ((N + 1 + k : ℕ) : ℝ) ^ 2
      have hL : 0 < L := by positivity
      -- `-log(1 - s)` has slope at least one on `[0, 1)`
      have h2 := one_sub_inv_le_log_of_pos (div_pos q p)
      rw [log_div q.ne' p.ne', inv_div] at h2
      refine le_trans ?_ h2
      have h3 : 1 - (1 - x ^ 2 / L) / (1 - (y * x) ^ 2 / L) =
          (1 - y ^ 2) * x ^ 2 * (1 / L) / (1 - (y * x) ^ 2 / L) := by
        rw [eq_div_iff q.ne', sub_mul, div_mul_cancel₀ _ q.ne']; ring
      rw [h3, le_div_iff₀ q]
      have h4 : 0 ≤ (1 - y ^ 2) * x ^ 2 * (1 / L) :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hy2) (sq_nonneg _)) (by positivity)
      refine mul_le_of_le_one_right h4 ?_
      have : 0 ≤ (y * x) ^ 2 / L := by positivity
      linarith
    have h5 := mul_le_mul_of_nonneg_left (sum_inv_sq_ge N M)
      (mul_nonneg (sub_nonneg.mpr hy2) (sq_nonneg x))
    linarith
  have hlim : Tendsto (fun M : ℕ => (1 - y ^ 2) * x ^ 2 *
      (1 / ((N : ℝ) + 1) - 1 / ((N + M : ℕ) + 1 : ℝ)) +
      (log (bbar (N + M) (y * x)) - log (bbar (N + M) x))) atTop
      (𝓝 ((1 - y ^ 2) * x ^ 2 * (1 / ((N : ℝ) + 1) - 0) + (log 1 - log 1))) := by
    refine Tendsto.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub ?_))
      (((tendsto_bbar N _).log one_ne_zero).sub ((tendsto_bbar N _).log one_ne_zero))
    refine Tendsto.const_div_atTop (tendsto_atTop_add_const_right _ _ ?_) _
    exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N |>.congr fun M => add_comm M N)
  have := le_of_tendsto' hlim hfin
  rw [sub_self, add_zero, sub_zero, mul_one_div] at this
  exact this

/-- Hypothesis (3.4) of Proposition 3.3 for `β = b_N` and `N ≥ 1`, in the form used there. -/
theorem b_log_drop' {N : ℕ} (hN : 1 ≤ N) {x y : ℝ} (hx : |x| ≤ N / 2) (hy : |y| ≤ 1) :
    (1 - y ^ 2) * x ^ 2 / (2 * N) ≤ log (b N (y * x)) - log (b N x) := by
  refine le_trans ?_ (b_log_drop hx hy)
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hy2 : y ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hy
  exact div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hy2) (sq_nonneg _)) (by positivity)
    (by linarith)

end Paper1Signs
