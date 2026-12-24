module

public import Paper1WeightedSigns.Moments
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-!
# The decay bound (3.8) of Lemma 3.5

`|b_N(x)| ≤ E X_N^s / |x|^s ≤ (√(N s) / |x|)^s` for even `s`, `2 ≤ s ≤ 2N`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real MeasureTheory intervalIntegral Filter Topology
open scoped BigOperators ContDiff

/-- The `a`th derivative of `cos^{2N}(πu) = E e(-u X_N)`. -/
def cosDeriv (N a : ℕ) (u : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (2 * N + 1), (((2 * N).choose k : ℝ) / 4 ^ N : ℝ) *
    (-(2 * π * Complex.I) * ((k : ℝ) - N : ℝ)) ^ a *
      Complex.exp (-(2 * π * Complex.I) * ((k : ℝ) - N : ℝ) * u)

theorem cosDeriv_zero (N : ℕ) (u : ℝ) : cosDeriv N 0 u = ((cos (π * u) ^ (2 * N) : ℝ) : ℂ) := by
  rw [cos_pow_expansion, cosDeriv]
  simp only [pow_zero, mul_one]

theorem hasDerivAt_cosDeriv (N a : ℕ) (u : ℝ) :
    HasDerivAt (cosDeriv N a) (cosDeriv N (a + 1) u) u := by
  unfold cosDeriv
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h1 : HasDerivAt (fun u : ℝ => -(2 * π * Complex.I) * ((k : ℝ) - N : ℝ) * (u : ℂ))
      (-(2 * π * Complex.I) * ((k : ℝ) - N : ℝ)) u := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul
      (-(2 * π * Complex.I) * ((k : ℝ) - N : ℝ))
  refine (h1.cexp.const_mul _).congr_deriv ?_
  ring

theorem continuous_cosDeriv (N a : ℕ) : Continuous (cosDeriv N a) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_cosDeriv N a u).continuousAt

/-- `cos^{2N}(πu)` vanishes to order `2N` at the zeros of the cosine. -/
theorem cosDeriv_factor (N a M : ℕ) (h : a + M = 2 * N) : ∃ q : ℝ → ℂ, ContDiff ℝ ∞ q ∧
    ∀ u, cosDeriv N a u = ((cos (π * u) : ℝ) : ℂ) ^ M * q u := by
  induction a generalizing M with
  | zero =>
    refine ⟨fun _ => 1, contDiff_const, fun u => ?_⟩
    rw [cosDeriv_zero, mul_one, Complex.ofReal_pow]
    congr 1; omega
  | succ a ih =>
    obtain ⟨q, hq, he⟩ := ih (M + 1) (by omega)
    refine ⟨fun u => (M + 1) * ((-(sin (π * u) * π) : ℝ) : ℂ) * q u +
      ((cos (π * u) : ℝ) : ℂ) * deriv q u, ?_, fun u => ?_⟩
    · have hs : ContDiff ℝ ∞ fun u : ℝ => ((-(sin (π * u) * π) : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp
          ((contDiff_sin.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).neg
      have hc : ContDiff ℝ ∞ fun u : ℝ => ((cos (π * u) : ℝ) : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_cos.comp (contDiff_const.mul contDiff_id))
      have hd : ContDiff ℝ ∞ (deriv q) := (contDiff_infty_iff_deriv.mp hq).2
      exact ((contDiff_const.mul hs).mul hq).add (hc.mul hd)
    · have h1 := hasDerivAt_cosDeriv N a u
      rw [show cosDeriv N a = _ from funext he] at h1
      have h2 : HasDerivAt (fun u : ℝ => ((cos (π * u) : ℝ) : ℂ)) ((-(sin (π * u) * π) : ℝ) : ℂ) u := by
        have : HasDerivAt (fun u : ℝ => π * u) π u := by simpa using (hasDerivAt_id u).const_mul π
        simpa using (this.cos).ofReal_comp
      have h3 := (h2.pow (M + 1)).mul (hq.differentiable (by simp) u).hasDerivAt
      rw [h1.unique h3]
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      push_cast; ring

theorem cosDeriv_endpoint {N a : ℕ} (h : a < 2 * N) {u : ℝ} (hu : cos (π * u) = 0) :
    cosDeriv N a u = 0 := by
  obtain ⟨q, -, he⟩ := cosDeriv_factor N a (2 * N - a) (by omega)
  rw [he, hu, Complex.ofReal_zero, zero_pow (by omega), zero_mul]

/-- `s` integrations by parts in the definition of `b_N`. -/
theorem integral_cosDeriv {N s : ℕ} (hs : s ≤ 2 * N) (x : ℝ) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2), cosDeriv N s u * Complex.exp (-(2 * π * u * x * Complex.I)) =
      (2 * π * x * Complex.I) ^ s * b N x := by
  induction s with
  | zero => rw [b_eq_fourier]; simp only [cosDeriv_zero, pow_zero, one_mul]
  | succ s ih =>
    have hc1 : cos (π * (1 / 2)) = 0 := by rw [mul_one_div, cos_pi_div_two]
    have hc2 : cos (π * -(1 / 2)) = 0 := by rw [mul_neg, cos_neg, hc1]
    have hexp (u : ℝ) : HasDerivAt (fun u : ℝ => Complex.exp (-(2 * π * u * x * Complex.I)))
        (-(2 * π * x * Complex.I) * Complex.exp (-(2 * π * u * x * Complex.I))) u := by
      have h1 : HasDerivAt (fun u : ℝ => -(2 * π * (u : ℂ) * x * Complex.I))
          (-(2 * π * x * Complex.I)) u := by
        have := (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-(2 * π * x * Complex.I))
        simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at this
        refine this.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
        simp only; ring
      refine h1.cexp.congr_deriv ?_
      ring
    have hce : Continuous fun u : ℝ => Complex.exp (-(2 * π * u * x * Complex.I)) := by fun_prop
    have hd (u : ℝ) := (hasDerivAt_cosDeriv N s u).mul (hexp u)
    have h := integral_eq_sub_of_hasDerivAt (a := -(1 / 2 : ℝ)) (b := 1 / 2) (fun u _ => hd u)
      (Continuous.intervalIntegrable (((continuous_cosDeriv N (s + 1)).mul hce).add
        ((continuous_cosDeriv N s).mul (continuous_const.mul hce))) _ _)
    have i1 : IntervalIntegrable (fun u : ℝ => cosDeriv N (s + 1) u *
        Complex.exp (-(2 * π * u * x * Complex.I))) volume (-(1 / 2) : ℝ) (1 / 2) :=
      ((continuous_cosDeriv N (s + 1)).mul hce).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun u : ℝ => cosDeriv N s u * (-(2 * π * x * Complex.I) *
        Complex.exp (-(2 * π * u * x * Complex.I)))) volume (-(1 / 2) : ℝ) (1 / 2) :=
      ((continuous_cosDeriv N s).mul (continuous_const.mul hce)).intervalIntegrable _ _
    simp only [Pi.mul_apply] at h
    rw [cosDeriv_endpoint (by omega) hc1, cosDeriv_endpoint (by omega) hc2,
      intervalIntegral.integral_add i1 i2] at h
    have h2 : ∫ u in (-(1 / 2) : ℝ)..(1 / 2), cosDeriv N s u *
        (-(2 * π * x * Complex.I) * Complex.exp (-(2 * π * u * x * Complex.I))) =
        -(2 * π * x * Complex.I) * ((2 * π * x * Complex.I) ^ s * b N x) := by
      rw [← ih (by omega), ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun u _ => by ring
    rw [h2] at h
    rw [pow_succ]
    linear_combination h

theorem norm_cosDeriv_le (N s : ℕ) (u : ℝ) :
    ‖cosDeriv N s u‖ ≤ (2 * π) ^ s * binomialExpect N fun y => |y| ^ s := by
  rw [cosDeriv, binomialExpect, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  have h1 : -(2 * π * Complex.I) * ((k : ℝ) - N : ℝ) * u =
      ((-(2 * π * ((k : ℝ) - N) * u) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_mul, Complex.norm_real, norm_pow,
    norm_mul, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul,
    Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg pi_pos.le, mul_pow, Real.norm_eq_abs]
  ring

/-- **First inequality of (3.8)**, for every `s ≤ 2N`: `|b_N(x)| |x|^s ≤ E |X_N|^s`. -/
theorem abs_b_mul_pow_le {N s : ℕ} (hs : s ≤ 2 * N) (x : ℝ) :
    |b N x| * |x| ^ s ≤ binomialExpect N fun y => |y| ^ s := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -(1 / 2 : ℝ)) (b := 1 / 2)
    (f := fun u => cosDeriv N s u * Complex.exp (-(2 * π * u * x * Complex.I)))
    (C := (2 * π) ^ s * binomialExpect N fun y => |y| ^ s) fun u _ => by
      have h1 : -(2 * π * u * x * Complex.I) = ((-(2 * π * u * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_cosDeriv_le N s u
  rw [integral_cosDeriv hs, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Complex.norm_ofNat, mul_one,
    Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow] at h
  norm_num at h
  have hp : 0 < (2 * π) ^ s := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  calc (2 * π) ^ s * (|b N x| * |x| ^ s) = (2 * π) ^ s * |x| ^ s * |b N x| := by ring
    _ ≤ _ := h

theorem binomialExpect_mono {N : ℕ} {f g : ℝ → ℝ} (h : ∀ y, f y ≤ g y) :
    binomialExpect N f ≤ binomialExpect N g :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h _) (by positivity)

/-- `E e^{z X_N} = cosh^{2N}(z / 2)`. -/
theorem binomialExpect_exp (N : ℕ) (z : ℝ) :
    binomialExpect N (fun y => exp (z * y)) = cosh (z / 2) ^ (2 * N) := by
  have h4 : (2 : ℝ) ^ (2 * N) = 4 ^ N := by rw [pow_mul]; norm_num
  rw [cosh_eq, div_pow, h4, add_pow, Finset.sum_div, binomialExpect]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, Nat.cast_sub hk', div_mul_eq_mul_div,
    mul_comm]
  congr 3
  push_cast; ring

/-- `E X_N^{2a} ≤ (2a N)^a`. -/
theorem binomialExpect_pow_le {N a : ℕ} (hN : 1 ≤ N) (ha : 1 ≤ a) :
    binomialExpect N (fun y => y ^ (2 * a)) ≤ (N * (2 * a : ℕ) : ℝ) ^ a := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  set z : ℝ := √(4 * a / N) with hz
  have hz2 : z ^ 2 = 4 * a / N := Real.sq_sqrt (by positivity)
  have hz0 : 0 < z := Real.sqrt_pos.mpr (by positivity)
  have hf : (0 : ℝ) < ((2 * a).factorial : ℝ) := by positivity
  have h1 (y : ℝ) : y ^ (2 * a) ≤
      (2 * a).factorial / z ^ (2 * a) * ((exp (z * y) + exp (-z * y)) / 2) := by
    have h2 : (z * y) ^ (2 * a) / (2 * a).factorial ≤ cosh (z * y) :=
      le_hasSum (hasSum_cosh (z * y)) a fun n _ => by
        have : 0 ≤ (z * y) ^ (2 * n) := by rw [pow_mul]; positivity
        positivity
    rw [cosh_eq, div_le_iff₀ hf, mul_pow] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), neg_mul]
    linarith
  have h3 : binomialExpect N (fun y => (2 * a).factorial / z ^ (2 * a) *
      ((exp (z * y) + exp (-z * y)) / 2)) =
      (2 * a).factorial / z ^ (2 * a) * cosh (z / 2) ^ (2 * N) := by
    have h4 := binomialExpect_exp N z
    have h5 := binomialExpect_exp N (-z)
    rw [neg_div, cosh_neg] at h5
    rw [show cosh (z / 2) ^ (2 * N) = (cosh (z / 2) ^ (2 * N) + cosh (z / 2) ^ (2 * N)) / 2 by ring]
    nth_rw 1 [← h4]
    rw [← h5]
    simp only [binomialExpect]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h6 : cosh (z / 2) ^ (2 * N) ≤ exp a := by
    refine (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _).trans_eq ?_
    rw [← Real.exp_natCast_mul]
    congr 1
    rw [div_pow, hz2]; push_cast; field_simp; ring
  have h7 : ((2 * a).factorial : ℝ) ≤ (2 * a) ^ a * a ^ a := by
    have : (2 * a).factorial ≤ (2 * a) ^ a * a ^ a :=
      (Nat.factorial_two_mul_le a).trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow a))
    exact_mod_cast this
  have h8 : exp (a : ℝ) ≤ 4 ^ a := by
    rw [show (a : ℝ) = a * 1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  refine (binomialExpect_mono h1).trans ?_
  rw [h3]
  calc (2 * a).factorial / z ^ (2 * a) * cosh (z / 2) ^ (2 * N)
      ≤ (2 * a) ^ a * a ^ a / z ^ (2 * a) * 4 ^ a := by
        gcongr
        exact h6.trans h8
    _ = (N * (2 * a : ℕ) : ℝ) ^ a := by
        rw [pow_mul, hz2, ← mul_pow, ← div_pow, ← mul_pow]
        congr 1
        push_cast; field_simp

/-- **The decay bound (3.8)** of Lemma 3.5: for `x ≠ 0` and every even `s = 2a` with `2 ≤ s ≤ 2N`,
`|b_N(x)| ≤ E X_N^s / |x|^s ≤ (√(N s) / |x|)^s`. -/
theorem abs_b_le_moment {N a : ℕ} (ha : 1 ≤ a) (haN : 2 * a ≤ 2 * N) {x : ℝ} (hx : x ≠ 0) :
    |b N x| ≤ binomialExpect N (fun y => y ^ (2 * a)) / |x| ^ (2 * a) ∧
      binomialExpect N (fun y => y ^ (2 * a)) / |x| ^ (2 * a) ≤
        (√(N * (2 * a : ℕ)) / |x|) ^ (2 * a) := by
  have hx' : 0 < |x| ^ (2 * a) := pow_pos (abs_pos.mpr hx) _
  constructor
  · rw [le_div_iff₀ hx']
    refine (abs_b_mul_pow_le haN x).trans_eq ?_
    congr 1; ext y
    rw [pow_mul, pow_mul, sq_abs]
  · rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ hx'.le
    rw [pow_mul (√_), Real.sq_sqrt (by positivity)]
    exact binomialExpect_pow_le (by omega) ha

end Paper1Signs
