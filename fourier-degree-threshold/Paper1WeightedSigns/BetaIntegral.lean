module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Beta moments and the three integral regions (Lemma 2.1 and Section 4.4)

`integral_beta` is the Beta integral `∫₀^∞ t^s (1+t)^{-m-1} dt = 1 / (m binom(m-1, s))`.
`two_fifths_le` is the one-dimensional part of the proof of Proposition 4.7: a polynomial `Q` of
degree `d ≤ m / 256` that satisfies the bounds of Lemma 4.6 has
`m ∫₀^∞ Q(t) (1+t)^{-m-1} dt ≥ (2/5) Q(0)`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory Set Filter Topology
open scoped Polynomial

/-! ### Beta moments -/

theorem integrableOn_beta {s k : ℕ} (h : s < k) :
    IntegrableOn (fun t : ℝ => t ^ s * ((1 + t) ^ (k + 1))⁻¹) (Ioi 0) := by
  refine Integrable.mono' integrable_inv_one_add_sq.integrableOn
    (by fun_prop : Measurable fun t : ℝ => t ^ s * ((1 + t) ^ (k + 1))⁻¹).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : 0 < t) => ?_))
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc t ^ s * (1 + t ^ 2) ≤ (1 + t) ^ s * (1 + t) ^ 2 := by
        gcongr
        · linarith
        · nlinarith
    _ = (1 + t) ^ (s + 2) := by ring
    _ ≤ (1 + t) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)

theorem integrableOn_tail {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun t : ℝ => ((1 + t) ^ (k + 1))⁻¹) (Ioi c) := by
  simpa using (integrableOn_beta (s := 0) hk).mono_set (Ioi_subset_Ioi hc)

theorem tendsto_beta {s k : ℕ} (h : s < k) :
    Tendsto (fun t : ℝ => t ^ s * ((1 + t) ^ k)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => (1 + t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht using by positivity
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    calc t ^ s * (1 + t) ≤ (1 + t) ^ s * (1 + t) := by gcongr; linarith
      _ = (1 + t) ^ (s + 1) := by ring
      _ ≤ (1 + t) ^ k := pow_le_pow_right₀ (by linarith) h

theorem integral_tail {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Ioi c, ((1 + t) ^ (k + 1))⁻¹ = ((1 + c) ^ k)⁻¹ / k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hd (t : ℝ) (ht : t ∈ Ici c) :
      HasDerivAt (fun t : ℝ => -(((1 + t) ^ k)⁻¹ / k)) ((1 + t) ^ (k + 1))⁻¹ t := by
    have ht0 : (1 + t) ≠ 0 := by have : c ≤ t := ht
                                 linarith
    have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ k) (k * (1 + t) ^ (k - 1) * 1) t :=
      ((hasDerivAt_id t).const_add 1).pow k
    refine ((h1.inv (pow_ne_zero _ ht0)).div_const (k : ℝ)).neg.congr_deriv ?_
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    field_simp
    ring
  have ht : Tendsto (fun t : ℝ => -(((1 + t) ^ k)⁻¹ / k)) atTop (𝓝 0) := by
    simpa using ((tendsto_beta (s := 0) hk).div_const (k : ℝ)).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd (integrableOn_tail hk hc) ht]
  ring

/-- **Lemma 2.1**: the Beta integral. -/
theorem integral_beta (s : ℕ) : ∀ {m : ℕ}, s < m →
    ∫ t in Ioi (0 : ℝ), t ^ s * ((1 + t) ^ (m + 1))⁻¹ = 1 / (m * (m - 1).choose s) := by
  induction s with
  | zero =>
    intro m hm
    have := integral_tail hm le_rfl
    simp only [pow_zero, one_mul, this]
    simp
  | succ s ih =>
    intro m hm
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    have hd (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
        HasDerivAt (fun t : ℝ => t ^ (s + 1) * ((1 + t) ^ (j + 2))⁻¹)
          ((s + 1 : ℕ) * (t ^ s * ((1 + t) ^ (j + 1 + 1))⁻¹) -
            (j + 2 : ℕ) * (t ^ (s + 1) * ((1 + t) ^ (j + 2 + 1))⁻¹)) t := by
      have ht0 : (1 + t) ≠ 0 := by have : 0 ≤ t := ht
                                   linarith
      have h1 : HasDerivAt (fun t : ℝ => (1 + t) ^ (j + 2))
          ((j + 2 : ℕ) * (1 + t) ^ (j + 2 - 1) * 1) t :=
        ((hasDerivAt_id t).const_add 1).pow _
      refine ((hasDerivAt_pow (s + 1) t).mul (h1.inv (pow_ne_zero _ ht0))).congr_deriv ?_
      rw [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega, Pi.inv_apply]
      field_simp
      ring
    have i1 := (integrableOn_beta (s := s) (k := j + 1) (by omega)).const_mul ((s + 1 : ℕ) : ℝ)
    have i2 := (integrableOn_beta (s := s + 1) (k := j + 2) hm).const_mul ((j + 2 : ℕ) : ℝ)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' hd (i1.sub i2) (tendsto_beta hm)
    rw [integral_sub i1 i2, integral_const_mul, integral_const_mul, ih (by omega)] at h
    have hc : ((j + 1 : ℕ) : ℝ) * j.choose s = (j + 1).choose (s + 1) * (s + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq j s
    have h0 : (0 : ℝ) < j.choose s := by exact_mod_cast Nat.choose_pos (by omega)
    have h1 : (0 : ℝ) < (j + 1).choose (s + 1) := by exact_mod_cast Nat.choose_pos (by omega)
    simp only [Nat.add_sub_cancel, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_mul, sub_zero] at h
    rw [hc, sub_eq_zero] at h
    rw [show j + 2 - 1 = j + 1 by omega, eq_div_iff (by positivity)]
    rw [show ∀ I C : ℝ, I * ((j + 2 : ℕ) * C) = (j + 2 : ℕ) * I * C by intros; ring, ← h]
    field_simp

/-! ### The three regions -/

theorem split_Ioi {F : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hF : IntegrableOn F (Ioi a)) :
    ∫ t in Ioi a, F t = (∫ t in Ioc a b, F t) + ∫ t in Ioi b, F t := by
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi h)), Ioc_union_Ioi_eq_Ioi h]

theorem exp_half_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.exp (t / 2) ≤ 1 + t := by
  have h2 := Real.one_sub_le_exp_neg (t / 2)
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (t / 2)
  have h5 : Real.exp (t / 2) * (1 - t / 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 h4.le).trans h3.le
  have h6 : 1 ≤ (1 + t) * (1 - t / 2) := by nlinarith
  by_contra h
  have h7 : 0 < 1 - t / 2 := by linarith
  nlinarith

/-- The tail beyond `t = 1` is negligible. -/
theorem far_region {d m : ℕ} (hd : 1 ≤ d) (hm : 256 * d ≤ m) :
    Real.exp (m / 8) * 4 ^ d * ((2 : ℝ) ^ (m - d))⁻¹ ≤ 1 / 129 := by
  have hdm : (256 : ℝ) * d ≤ m := by exact_mod_cast hm
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hl := Real.log_two_gt_d9
  have e1 : (4 : ℝ) ^ d = Real.exp (2 * d * Real.log 2) := by
    rw [show 2 * (d : ℝ) * Real.log 2 = ((2 * d : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_natCast_mul, Real.exp_log two_pos, pow_mul]
    norm_num
  have e2 : ((2 : ℝ) ^ (m - d))⁻¹ = Real.exp (-((m - d : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, ← Nat.cast_sub (by omega), Real.exp_natCast_mul, Real.exp_log two_pos]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add]
  have h1 : (m / 8 + 2 * d * Real.log 2 + -((m - d : ℝ) * Real.log 2)) ≤ -128 := by
    have h2 : (256 * d : ℝ) * Real.log 2 ≤ m * Real.log 2 := by gcongr
    have h3 : (m : ℝ) * 0.69 ≤ m * Real.log 2 := by gcongr; linarith
    linarith
  refine (Real.exp_le_exp.mpr h1).trans ?_
  rw [Real.exp_neg, inv_eq_one_div]
  have := Real.add_one_le_exp (128 : ℝ)
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Section 4.4: the integral `m ∫₀^∞ Q(t) (1+t)^{-m-1} dt` is at least `(2/5) Q(0)`. -/
theorem two_fifths_le {Q : ℝ[X]} {d m : ℕ} (hQ : Q.natDegree ≤ d) (hd : 1 ≤ d) (hm : 256 * d ≤ m)
    (hup : ∀ t : ℝ, 0 ≤ t → |Q.eval t| ≤ Q.eval 0 * Real.exp (m * t / 8))
    (hlow : ∀ t : ℝ, 0 ≤ t → t ≤ 32 / m → Q.eval 0 * Real.exp (-(m * t / 8)) ≤ Q.eval t)
    (hbig : ∀ t : ℝ, 1 ≤ t → |Q.eval t| ≤ (4 * t) ^ d * (Q.eval 0 * Real.exp (m / 8))) :
    2 / 5 * Q.eval 0 ≤ m * ∫ t in Ioi (0 : ℝ), Q.eval t * ((1 + t) ^ (m + 1))⁻¹ := by
  have hm256 : 256 ≤ m := by omega
  have hmr : (256 : ℝ) ≤ m := by exact_mod_cast hm256
  have hm0 : (0 : ℝ) < m := by linarith
  have h0 : 0 ≤ Q.eval 0 := by simpa using (abs_nonneg _).trans (hup 0 le_rfl)
  set M := Q.eval 0
  have hF : IntegrableOn (fun t : ℝ => Q.eval t * ((1 + t) ^ (m + 1))⁻¹) (Ioi 0) := by
    have h1 : (fun t : ℝ => Q.eval t * ((1 + t) ^ (m + 1))⁻¹) = fun t =>
        ∑ s ∈ Finset.range (Q.natDegree + 1), Q.coeff s * (t ^ s * ((1 + t) ^ (m + 1))⁻¹) := by
      funext t
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [h1]
    refine integrable_finsetSum _ fun s hs => (integrableOn_beta ?_).const_mul _
    have := Finset.mem_range.mp hs
    omega
  have hx1 : (0 : ℝ) ≤ 1 / m := by positivity
  have hx2 : (1 : ℝ) / m ≤ 32 / m := by gcongr; norm_num
  have hx3 : (32 : ℝ) / m ≤ 1 := by rw [div_le_one hm0]; linarith
  rw [split_Ioi hx1 hF, split_Ioi hx2 (hF.mono_set (Ioi_subset_Ioi hx1)),
    split_Ioi hx3 (hF.mono_set (Ioi_subset_Ioi (hx1.trans hx2)))]
  -- the region `[0, 1/m]`
  have p1 : M * (7 / 8) * (1 / 2 / m) ≤
      ∫ t in Ioc 0 (1 / m : ℝ), Q.eval t * ((1 + t) ^ (m + 1))⁻¹ := by
    have hw := integrableOn_tail (k := m) (by omega) le_rfl
    have h1 : 1 / 2 / (m : ℝ) ≤ ∫ t in Ioc 0 (1 / m : ℝ), ((1 + t) ^ (m + 1))⁻¹ := by
      have h2 := split_Ioi hx1 hw
      rw [integral_tail (by omega) le_rfl, integral_tail (by omega) hx1] at h2
      have h3 : (2 : ℝ) ≤ (1 + 1 / m) ^ m := by
        have := one_add_mul_le_pow (a := 1 / (m : ℝ)) (by linarith) m
        rw [mul_one_div_cancel hm0.ne'] at this
        linarith
      have h4 : ((1 + 1 / (m : ℝ)) ^ m)⁻¹ / m ≤ 1 / 2 / m := by
        gcongr
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le two_pos h3
      have h5 : ((1 + (0 : ℝ)) ^ m)⁻¹ / m = 1 / 2 / m + 1 / 2 / m := by
        rw [add_zero, one_pow]; ring
      linarith
    calc M * (7 / 8) * (1 / 2 / m)
        ≤ M * (7 / 8) * ∫ t in Ioc 0 (1 / m : ℝ), ((1 + t) ^ (m + 1))⁻¹ := by gcongr
      _ = ∫ t in Ioc 0 (1 / m : ℝ), M * (7 / 8) * ((1 + t) ^ (m + 1))⁻¹ :=
          (integral_const_mul _ _).symm
      _ ≤ _ := by
          refine setIntegral_mono_on ((hw.mono_set Ioc_subset_Ioi_self).const_mul _)
            (hF.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
          have ht0 : 0 < t := ht.1
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine le_trans ?_ (hlow t ht0.le (ht.2.trans hx2))
          refine mul_le_mul_of_nonneg_left ?_ h0
          have h2 : (m : ℝ) * t ≤ 1 := by
            calc (m : ℝ) * t ≤ m * (1 / m) := mul_le_mul_of_nonneg_left ht.2 hm0.le
              _ = 1 := mul_one_div_cancel hm0.ne'
          have := Real.one_sub_le_exp_neg (m * t / 8)
          linarith
  -- the region `[1/m, 32/m]`
  have p2 : 0 ≤ ∫ t in Ioc (1 / m : ℝ) (32 / m), Q.eval t * ((1 + t) ^ (m + 1))⁻¹ := by
    refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 ≤ t := hx1.trans ht.1.le
    exact mul_nonneg (le_trans (by positivity) (hlow t ht0 ht.2)) (by positivity)
  -- the region `[32/m, 1]`
  have p3 : -(M * (1 / 1000 / m)) ≤
      ∫ t in Ioc (32 / m : ℝ) 1, Q.eval t * ((1 + t) ^ (m + 1))⁻¹ := by
    have ha : -(3 * m / 8 : ℝ) < 0 := by linarith
    have hE := integrableOn_exp_mul_Ioi ha (32 / m)
    have hEi := integral_exp_mul_Ioi ha (32 / m)
    have h1 : ∫ t in Ioi (32 / m : ℝ), Real.exp (-(3 * m / 8) * t) ≤ 1 / 1000 / m := by
      have h2 : Real.exp (-(3 * m / 8) * (32 / m)) ≤ 1 / 4096 := by
        rw [show -(3 * m / 8 : ℝ) * (32 / m) = -12 by field_simp; norm_num, Real.exp_neg,
          inv_eq_one_div]
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have h3 := Real.add_one_le_exp (1 : ℝ)
        calc (4096 : ℝ) = 2 ^ 12 := by norm_num
          _ ≤ Real.exp 1 ^ 12 := by gcongr; linarith
          _ = Real.exp 12 := by rw [← Real.exp_natCast_mul]; norm_num
      rw [hEi, neg_div_neg_eq, div_le_div_iff₀ (by positivity) hm0]
      nlinarith
    have h2 : ∫ t in Ioc (32 / m : ℝ) 1, Real.exp (-(3 * m / 8) * t) ≤ 1 / 1000 / m :=
      (setIntegral_mono_set hE (Eventually.of_forall fun t => (Real.exp_pos _).le)
        (Eventually.of_forall fun _ ht => Ioc_subset_Ioi_self ht)).trans h1
    calc -(M * (1 / 1000 / m))
        ≤ -(M * ∫ t in Ioc (32 / m : ℝ) 1, Real.exp (-(3 * m / 8) * t)) := by gcongr
      _ = ∫ t in Ioc (32 / m : ℝ) 1, -(M * Real.exp (-(3 * m / 8) * t)) := by
          rw [integral_neg, integral_const_mul]
      _ ≤ _ := by
          refine setIntegral_mono_on ((hE.mono_set Ioc_subset_Ioi_self).const_mul _).neg
            ((hF.mono_set (Ioi_subset_Ioi (hx1.trans hx2))).mono_set Ioc_subset_Ioi_self)
            measurableSet_Ioc fun t ht => ?_
          have ht0 : 0 ≤ t := (hx1.trans hx2).trans ht.1.le
          refine neg_le_of_abs_le ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((1 + t) ^ (m + 1))⁻¹),
            ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_assoc]
          refine (hup t ht0).trans (mul_le_mul_of_nonneg_left ?_ h0)
          have h3 : Real.exp (m * t / 2) ≤ (1 + t) ^ (m + 1) := by
            calc Real.exp (m * t / 2) = Real.exp (t / 2) ^ m := by
                  rw [← Real.exp_natCast_mul]; congr 1; ring
              _ ≤ (1 + t) ^ m := by gcongr; exact exp_half_le ht0 ht.2
              _ ≤ (1 + t) ^ (m + 1) := pow_le_pow_right₀ (by linarith) (Nat.le_succ _)
          calc Real.exp (m * t / 8) = Real.exp (-(3 * m / 8) * t) * Real.exp (m * t / 2) := by
                rw [← Real.exp_add]; congr 1; ring
            _ ≤ _ := by gcongr
  -- the region `[1, ∞)`
  have p4 : -(M * (2 / 129 / m)) ≤ ∫ t in Ioi (1 : ℝ), Q.eval t * ((1 + t) ^ (m + 1))⁻¹ := by
    have hw := integrableOn_tail (k := m - d) (by omega) zero_le_one
    have hwi := integral_tail (k := m - d) (by omega) zero_le_one
    have hmd : (m : ℝ) / 2 ≤ ((m - d : ℕ) : ℝ) := by
      have hdm : (256 : ℝ) * d ≤ m := by exact_mod_cast hm
      rw [Nat.cast_sub (by omega)]; linarith
    have h1 : Real.exp (m / 8) * 4 ^ d * ∫ t in Ioi (1 : ℝ), ((1 + t) ^ (m - d + 1))⁻¹ ≤
        2 / 129 / m := by
      rw [hwi, one_add_one_eq_two, ← mul_div_assoc]
      calc _ ≤ 1 / 129 / (m / 2 : ℝ) := by
            gcongr
            exact far_region hd hm
        _ = _ := by field_simp
    calc -(M * (2 / 129 / m))
        ≤ -(M * (Real.exp (m / 8) * 4 ^ d *
            ∫ t in Ioi (1 : ℝ), ((1 + t) ^ (m - d + 1))⁻¹)) := by gcongr
      _ = ∫ t in Ioi (1 : ℝ), -(M * (Real.exp (m / 8) * 4 ^ d) * ((1 + t) ^ (m - d + 1))⁻¹) := by
          rw [integral_neg, integral_const_mul]; ring
      _ ≤ _ := by
          refine setIntegral_mono_on (hw.const_mul _).neg (hF.mono_set (Ioi_subset_Ioi zero_le_one))
            measurableSet_Ioi fun t (ht : 1 < t) => ?_
          have ht0 : 0 < t := by linarith
          refine neg_le_of_abs_le ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((1 + t) ^ (m + 1))⁻¹),
            ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          refine (hbig t ht.le).trans ?_
          have h2 : (1 + t) ^ (m + 1) = (1 + t) ^ (m - d + 1) * (1 + t) ^ d := by
            rw [← pow_add]; congr 1; omega
          rw [h2, mul_assoc _ ((1 + t) ^ (m - d + 1))⁻¹, inv_mul_cancel_left₀ (by positivity)]
          calc (4 * t) ^ d * (M * Real.exp (m / 8)) = M * (Real.exp (m / 8) * 4 ^ d) * t ^ d := by
                rw [mul_pow]; ring
            _ ≤ _ := by gcongr; linarith
  have h1 : M * (7 / 8) * (1 / 2 / m) + -(M * (1 / 1000 / m)) + -(M * (2 / 129 / m)) =
      (7 / 16 - 1 / 1000 - 2 / 129) * M / m := by ring
  have h2 : (7 / 16 - 1 / 1000 - 2 / 129) * M / m ≤
      (∫ t in Ioc 0 (1 / m : ℝ), Q.eval t * ((1 + t) ^ (m + 1))⁻¹) +
      ((∫ t in Ioc (1 / m : ℝ) (32 / m), Q.eval t * ((1 + t) ^ (m + 1))⁻¹) +
      ((∫ t in Ioc (32 / m : ℝ) 1, Q.eval t * ((1 + t) ^ (m + 1))⁻¹) +
        ∫ t in Ioi (1 : ℝ), Q.eval t * ((1 + t) ^ (m + 1))⁻¹)) := by linarith
  rw [div_le_iff₀' hm0] at h2
  linarith

end Paper1Signs
