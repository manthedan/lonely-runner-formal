module

public import Paper1WeightedSigns.Kernel
public import Paper1WeightedSigns.Cube
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp

/-!
# Moment matching (Lemma 3.5)

`X_N` is half the sum of `2N` independent fair signs. For every polynomial `q` of degree less than
`2N`, `b_N q` is integrable on `ℝ` and `∫ b_N q = E q(X_N)`. The manuscript states this for degree
at most `2N - 2`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real MeasureTheory intervalIntegral Filter Topology FourierTransform
open scoped BigOperators

/-! ### The binomial law -/

/-- `E g(X_N) = ∑ₖ C(2N, k) 4^{-N} g(k - N)`, where `X_N` is half the sum of `2N` fair signs. -/
def binomialExpect (N : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2 * N + 1), ((2 * N).choose k : ℝ) / 4 ^ N * g (k - N)

/-- `binomialExpect` is the average of `g` over the half-sums of all sign vectors of length `2N`. -/
theorem binomialExpect_eq_signs (N : ℕ) (g : ℝ → ℝ) :
    binomialExpect N g = 𝔼 σ : Fin (2 * N) → ℤˣ, g ((∑ i, sgn i σ) / 2) := by
  classical
  let e : Finset (Fin (2 * N)) ≃ (Fin (2 * N) → ℤˣ) :=
    { toFun := fun s i => if i ∈ s then 1 else -1
      invFun := fun σ => Finset.univ.filter fun i => σ i = 1
      left_inv := fun s => by ext i; by_cases h : i ∈ s <;> simp [h]
      right_inv := fun σ => by
        ext i
        rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h] }
  have he (s : Finset (Fin (2 * N))) : (∑ i, sgn i (e s)) / 2 = (s.card : ℝ) - N := by
    have h1 (i : Fin (2 * N)) : sgn i (e s) = 2 * (if i ∈ s then (1 : ℝ) else 0) - 1 := by
      change (((if i ∈ s then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) = _
      split_ifs <;> norm_num
    simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
    push_cast; ring
  have hcard : (Fintype.card (Fin (2 * N) → ℤˣ) : ℝ) = 4 ^ N := by
    rw [Fintype.card_fun, Fintype.card_units_int, Fintype.card_fin, pow_mul]
    norm_num
  rw [Fintype.expect_eq_sum_div_card, hcard,
    ← Equiv.sum_comp e fun σ => g ((∑ i, sgn i σ) / 2)]
  simp only [he]
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (fun m => g ((m : ℝ) - N)),
    Finset.card_univ, Fintype.card_fin, Finset.sum_div, binomialExpect]
  exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]; ring

/-- `cos^{2N}(πu) = E e(-u X_N)`. -/
theorem cos_pow_expansion (N : ℕ) (u : ℝ) : ((cos (π * u) ^ (2 * N) : ℝ) : ℂ) =
    ∑ k ∈ Finset.range (2 * N + 1), (((2 * N).choose k : ℝ) / 4 ^ N : ℝ) *
      Complex.exp (-(2 * π * Complex.I) * ((k : ℝ) - N : ℝ) * u) := by
  have hc : ((cos (π * u) : ℝ) : ℂ) =
      (Complex.exp (-(π * u * Complex.I)) + Complex.exp (π * u * Complex.I)) / 2 := by
    rw [Complex.ofReal_cos, Complex.cos]; push_cast; ring_nf
  rw [Complex.ofReal_pow, hc, div_pow, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h4 : (2 : ℂ) ^ (2 * N) = 4 ^ N := by rw [pow_mul]; norm_num
  rw [← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, ← Complex.exp_add, h4, Nat.cast_sub hk']
  push_cast
  rw [mul_div_assoc, mul_comm]
  congr 2
  ring

theorem integral_exp_int (n : ℤ) :
    ∫ u in (-(1 / 2) : ℝ)..(1 / 2), Complex.exp (-(2 * π * Complex.I) * n * u) =
      if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp; norm_num
  · have hc : -(2 * π * Complex.I) * n ≠ 0 := by
      simp [pi_ne_zero, h]
    rw [integral_exp_mul_complex hc, div_eq_zero_iff]
    left
    rw [sub_eq_zero, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-n, by push_cast; ring⟩

/-- `b_N(m) = P(X_N = m)` for every integer `m`. -/
theorem b_int (N : ℕ) (m : ℤ) :
    b N m = binomialExpect N fun y => if y = m then 1 else 0 := by
  rw [← b_neg]
  apply Complex.ofReal_injective
  rw [b_eq_fourier]
  have h (u : ℝ) : ((cos (π * u) ^ (2 * N) : ℝ) : ℂ) *
      Complex.exp (-(2 * π * u * ((-(m : ℝ) : ℝ) : ℂ) * Complex.I)) =
      ∑ k ∈ Finset.range (2 * N + 1), (((2 * N).choose k : ℝ) / 4 ^ N : ℝ) *
        Complex.exp (-(2 * π * Complex.I) * (((k : ℤ) - N - m : ℤ) : ℂ) * u) := by
    rw [cos_pow_expansion, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  simp only [h]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    Continuous.intervalIntegrable (by fun_prop) _ _, binomialExpect, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_int, Complex.ofReal_mul]
  congr 1
  have : ((k : ℤ) - N - m = 0) ↔ ((k : ℝ) - N = m) := by
    rw [sub_eq_zero]; exact_mod_cast Iff.rfl
  simp only [this]
  split_ifs <;> simp

/-! ### Decay from the recursion -/

theorem b_decay (N : ℕ) : ∃ C R : ℝ, 0 ≤ C ∧ 1 ≤ R ∧
    ∀ x : ℝ, R ≤ |x| → |b N x| * |x| ^ (2 * N + 1) ≤ C := by
  induction N with
  | zero =>
    refine ⟨1, 1, zero_le_one, le_rfl, fun x hx => ?_⟩
    have h0 : x ≠ 0 := by rintro rfl; norm_num at hx
    have h1 : |x| ≠ 0 := abs_ne_zero.mpr h0
    rw [b_zero, sinc_of_ne_zero (by positivity), abs_div, abs_mul, abs_of_pos pi_pos, mul_zero,
      zero_add, pow_one, div_mul_eq_mul_div, mul_div_mul_right _ _ h1, div_le_one pi_pos]
    exact (abs_sin_le_one _).trans (by linarith [two_le_pi])
  | succ N ih =>
    obtain ⟨C, R, hC, hR, h⟩ := ih
    set l : ℝ := ((N + 1 : ℕ) : ℝ) with hl
    have hl1 : 1 ≤ l := by rw [hl]; push_cast; linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    have hk : 0 ≤ 1 / 2 * l * (2 * l - 1) :=
      mul_nonneg (by positivity) (by linarith)
    refine ⟨4 / 3 * (1 / 2 * l * (2 * l - 1) * C), max R (2 * l), by positivity,
      hR.trans (le_max_left _ _), fun x hx => ?_⟩
    have h1 := h x ((le_max_left _ _).trans hx)
    have h2 : 2 * l ≤ |x| := (le_max_right _ _).trans hx
    have h3 : 3 / 4 * |x| ^ 2 ≤ |l ^ 2 - x ^ 2| := by
      rw [abs_sub_comm, ← sq_abs x]
      refine le_trans ?_ (le_abs_self _)
      nlinarith
    have h4 : |l ^ 2 - x ^ 2| * |b (N + 1) x| = 1 / 2 * l * (2 * l - 1) * |b N x| := by
      rw [← abs_mul, b_recursion, abs_mul, abs_of_nonneg hk]
    have h5 : 3 / 4 * |x| ^ 2 * |b (N + 1) x| ≤ 1 / 2 * l * (2 * l - 1) * |b N x| :=
      (mul_le_mul_of_nonneg_right h3 (abs_nonneg _)).trans_eq h4
    calc |b (N + 1) x| * |x| ^ (2 * (N + 1) + 1)
        = 4 / 3 * (3 / 4 * |x| ^ 2 * |b (N + 1) x| * |x| ^ (2 * N + 1)) := by ring
      _ ≤ 4 / 3 * (1 / 2 * l * (2 * l - 1) * |b N x| * |x| ^ (2 * N + 1)) := by gcongr
      _ = 4 / 3 * (1 / 2 * l * (2 * l - 1) * (|b N x| * |x| ^ (2 * N + 1))) := by ring
      _ ≤ _ := by gcongr

theorem b_continuous (N : ℕ) : Continuous (b N) := by
  unfold b
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _

/-- `x ^ a b_N(x)` is integrable on `ℝ` for `a ≤ 2N - 1`. -/
theorem integrable_pow_mul_b {N a : ℕ} (ha : a < 2 * N) :
    Integrable fun x : ℝ => x ^ a * b N x := by
  obtain ⟨C, R, hC, hR, h⟩ := b_decay N
  have hb1 (x : ℝ) : |b N x| ≤ 1 := by
    refine (b_le_b_zero N x).trans ?_
    rw [b_at_zero, div_le_one (by positivity)]
    exact_mod_cast
      (Nat.centralBinom_eq_two_mul_choose N ▸ (Nat.choose_le_two_pow (2 * N) N)).trans_eq
      (by rw [pow_mul]; norm_num)
  refine (integrable_inv_one_add_sq.const_mul (max (2 * C) ((1 + R ^ 2) * R ^ a))).mono'
    ((continuous_pow a).mul (b_continuous N)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  rcases le_total R |x| with hx | hx
  · refine le_trans ?_ (le_max_left _ _)
    have h1 : 1 ≤ |x| := hR.trans hx
    calc |x| ^ a * |b N x| * (1 + x ^ 2) ≤ |x| ^ a * |b N x| * (2 * |x| ^ 2) := by
          gcongr
          rw [← sq_abs x]
          nlinarith
      _ = 2 * (|b N x| * |x| ^ (a + 2)) := by ring
      _ ≤ 2 * (|b N x| * |x| ^ (2 * N + 1)) := by
          have : a + 2 ≤ 2 * N + 1 := by omega
          gcongr
      _ ≤ _ := by have := h x hx; linarith
  · refine le_trans ?_ (le_max_right _ _)
    calc |x| ^ a * |b N x| * (1 + x ^ 2) ≤ R ^ a * 1 * (1 + R ^ 2) := by
          rw [← sq_abs x]
          gcongr
          exact hb1 x
      _ = _ := by ring

/-! ### Fourier inversion -/

/-- The function `cos^{2N}(πu)` on `[-1/2, 1/2]`, extended by zero. -/
def bump (N : ℕ) (u : ℝ) : ℂ := if |u| ≤ 1 / 2 then ((cos (π * u) ^ (2 * N) : ℝ) : ℂ) else 0

theorem bump_continuous {N : ℕ} (hN : 0 < N) : Continuous (bump N) := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_abs continuous_const
    fun u hu => ?_
  have : cos (π * u) = 0 := by
    rw [← cos_abs, abs_mul, abs_of_pos pi_pos, hu, mul_one_div, cos_pi_div_two]
  rw [this, zero_pow (by omega), Complex.ofReal_zero]

theorem bump_integrable {N : ℕ} (hN : 0 < N) : Integrable (bump N) := by
  refine (bump_continuous hN).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)) fun u hu => ?_)
  rw [bump, ite_eq_right fun h => hu (abs_le.mp h)]

theorem fourier_bump (N : ℕ) (x : ℝ) : 𝓕 (bump N) x = (b N x : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, b_eq_fourier,
    intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [bump, Set.indicator_apply, Set.mem_Icc, ← abs_le, smul_eq_mul, mul_ite, mul_zero]
  refine if_congr Iff.rfl ?_ rfl
  rw [mul_comm]
  congr 2
  push_cast; ring

theorem fourier_b {N : ℕ} (hN : 0 < N) : 𝓕 (fun x => (b N x : ℂ)) = bump N := by
  have h1 : 𝓕 (bump N) = fun x => (b N x : ℂ) := funext (fourier_bump N)
  have hint : Integrable (𝓕 (bump N)) := by
    rw [h1]
    simpa using (integrable_pow_mul_b (N := N) (a := 0) (by omega)).ofReal (𝕜 := ℂ)
  have h2 := (bump_continuous hN).fourierInv_fourier_eq (bump_integrable hN) hint
  rw [h1] at h2
  ext u
  have h3 := congrFun h2 (-u)
  rw [Real.fourierInv_eq_fourier_neg, neg_neg] at h3
  rw [h3, bump, bump, abs_neg, mul_neg, cos_neg]

theorem iteratedDeriv_exp_sum (s : Finset ℕ) (A c : ℕ → ℂ) (a : ℕ) :
    iteratedDeriv a (fun u : ℝ => ∑ k ∈ s, A k * Complex.exp (c k * u)) =
      fun u : ℝ => ∑ k ∈ s, A k * c k ^ a * Complex.exp (c k * u) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [iteratedDeriv_succ, ih]
    ext u
    refine HasDerivAt.deriv (HasDerivAt.fun_sum fun k _ => ?_)
    have h1 : HasDerivAt (fun u : ℝ => c k * (u : ℂ)) (c k) u := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (c k)
    refine (h1.cexp.const_mul (A k * c k ^ a)).congr_deriv ?_
    ring

/-- Moment matching for monomials: `∫ x ^ a b_N(x) dx = E X_N ^ a` for `a ≤ 2N - 1`. -/
theorem integral_pow_mul_b {N a : ℕ} (ha : a < 2 * N) :
    ∫ x : ℝ, x ^ a * b N x = binomialExpect N fun y => y ^ a := by
  have hN : 0 < N := by omega
  have hi : ∀ n : ℕ, (n : ℕ∞) ≤ (a : ℕ∞) → Integrable fun x : ℝ => x ^ n • (b N x : ℂ) := by
    intro n hn
    have hn' : n < 2 * N := (Nat.cast_le.mp hn).trans_lt ha
    refine ((integrable_pow_mul_b hn').ofReal (𝕜 := ℂ)).congr (ae_of_all _ fun x => ?_)
    simp [Complex.real_smul]
  have h1 := congrFun (Real.iteratedDeriv_fourier hi le_rfl) 0
  have hloc : bump N =ᶠ[𝓝 0] fun u : ℝ => ∑ k ∈ Finset.range (2 * N + 1),
      (((2 * N).choose k : ℝ) / 4 ^ N : ℝ) *
        Complex.exp (-(2 * π * Complex.I) * ((k : ℝ) - N : ℝ) * u) := by
    have : ∀ᶠ u : ℝ in 𝓝 0, |u| < 1 / 2 :=
      continuous_abs.continuousAt.eventually_lt continuousAt_const (by norm_num)
    filter_upwards [this] with u hu
    rw [bump, ite_eq_left hu.le, cos_pow_expansion]
  rw [fourier_b hN, hloc.iteratedDeriv_eq, iteratedDeriv_exp_sum,
    Real.fourier_real_eq_integral_exp_smul] at h1
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, zero_mul,
    smul_eq_mul, mul_pow] at h1
  have hc : (-(2 * π * Complex.I)) ^ a ≠ 0 := by simp [pi_ne_zero]
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ hc
  rw [← integral_complex_ofReal, ← MeasureTheory.integral_const_mul, binomialExpect,
    Complex.ofReal_sum, Finset.mul_sum]
  refine Eq.trans ?_ (h1.symm.trans ?_)
  · refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only
    push_cast; ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring

/-- **Lemma 3.5 (moment matching)**, one degree further than in the manuscript: if `deg q ≤ 2N - 1`,
then `b_N q` is integrable on `ℝ` and `∫ b_N q = E q(X_N)`. -/
theorem moment_matching {N : ℕ} {q : Polynomial ℝ} (hq : q.natDegree < 2 * N) :
    Integrable (fun x : ℝ => b N x * q.eval x) ∧
      ∫ x : ℝ, b N x * q.eval x = binomialExpect N fun y => q.eval y := by
  have he (x : ℝ) : b N x * q.eval x =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * (x ^ i * b N x) := by
    rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hi : ∀ i ∈ Finset.range (q.natDegree + 1),
      Integrable fun x : ℝ => q.coeff i * (x ^ i * b N x) := fun i hi =>
    (integrable_pow_mul_b ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hq)).const_mul _
  simp only [he]
  refine ⟨integrable_finsetSum _ hi, ?_⟩
  rw [integral_finsetSum _ hi]
  have h2 : ∀ i ∈ Finset.range (q.natDegree + 1), ∫ x : ℝ, q.coeff i * (x ^ i * b N x) =
      q.coeff i * binomialExpect N fun y => y ^ i := fun i hi => by
    rw [MeasureTheory.integral_const_mul,
      integral_pow_mul_b ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hq)]
  rw [Finset.sum_congr rfl h2]
  simp only [binomialExpect, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Lemma 3.5** as stated in the manuscript: `N ≥ 1` and `deg q ≤ 2N - 2`, with `E q(X_N)` written
as the average over all sign vectors. -/
theorem moment_matching_signs {N : ℕ} (hN : 1 ≤ N) {q : Polynomial ℝ}
    (hq : q.natDegree ≤ 2 * N - 2) :
    Integrable (fun x : ℝ => b N x * q.eval x) ∧
      ∫ x : ℝ, b N x * q.eval x =
        𝔼 σ : Fin (2 * N) → ℤˣ, q.eval ((∑ i, sgn i σ) / 2) := by
  rw [← binomialExpect_eq_signs N fun y => q.eval y]
  exact moment_matching (by omega)

end Paper1Signs
