module

public import Paper3RiffordArrival.Hits
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorem 1.7: the barrier for individual runners

`J δ g y` is (1.7): if the time is sampled on `[0, 1]` with density `g`, then `2 δ J δ g y` is the
probability that a runner of speed `y` is within `δ` of its start on a return visit. The density `φ`
satisfies `J ≤ 1` for every speed. Conversely, integrating `1 - J ≥ 0` against `y² ψ(y / Y)` bounds
the horizon of every density with this property from below.
-/

@[expose] public section
noncomputable section

namespace Paper3

open MeasureTheory Set

/-- Equation (1.7). -/
def J (δ : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ := 1 / (2 * δ) * ∫ u in Icc 0 1 ∩ hits δ y, g u

/-! ### Part (i) -/

/-- Under the density `φ` every runner spends at most `2 δ` of the time on return visits. -/
theorem setIntegral_hits_phi_le {δ y : ℝ} (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 8) (hy : 0 < y) :
    ∫ u in hits δ y, phi u ≤ 2 * δ := by
  have hN : ∀ u, ((⌈y⌉₊ : ℕ) + 1 - δ) / y ≤ u → phi u = 0 := fun u hu => by
    refine phi_of_one_le (le_trans ((one_le_div hy).mpr ?_) hu)
    linarith [Nat.le_ceil y]
  rw [setIntegral_hits_eq hδ (by linarith) hy continuous_phi integrable_phi hN, one_div, inv_mul_le_iff₀ hy]
  have h := intervalIntegral.integral_mono_on hδ
    (intervalIntegrable_hits_sum hδ hy continuous_phi hN)
    (intervalIntegrable_const (c := 2 * y)) fun e he => ?_
  · rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  · linarith [quadrature_upper he.1 (he.2.trans hδ') hy]

theorem integral_phi_le {x : ℝ} (hx : 0 ≤ x) : ∫ u in (0 : ℝ)..x, phi u ≤ 20 * x ^ 3 := by
  have h := intervalIntegral.integral_mono_on hx (continuous_phi.intervalIntegrable 0 x)
    (Continuous.intervalIntegrable (μ := volume) (u := fun u : ℝ => 60 * u ^ 2) (by fun_prop) 0 x) fun u hu => ?_
  · rw [intervalIntegral.integral_const_mul, integral_pow] at h
    norm_num at h
    linarith
  · unfold phi
    split_ifs with h
    · have : (1 - u) ^ 3 ≤ 1 := pow_le_one₀ (by linarith [h.2]) (by linarith [h.1])
      nlinarith [sq_nonneg u]
    · positivity

/-- **Theorem 1.7(i).** The density `φ` keeps every runner within its budget at every speed, and the
initial departure costs at most `2 δ` at the horizon `Θ = (10 δ²)^(1/3)`. -/
theorem barrier_attained {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) :
    (∀ y, 0 < y → J δ phi y ≤ 1) ∧
      ∫ u in (0 : ℝ)..δ / (10 * δ ^ 2) ^ (1 / 3 : ℝ), phi u ≤ 2 * δ := by
  constructor
  · intro y hy
    rw [J, one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    exact (setIntegral_mono_set integrable_phi.integrableOn (ae_of_all _ phi_nonneg)
      inter_subset_right.eventuallySubset).trans (setIntegral_hits_phi_le hδ.le hδ' hy)
  · have h3 : ((10 * δ ^ 2) ^ (1 / 3 : ℝ)) ^ 3 = 10 * δ ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    refine (integral_phi_le (by positivity)).trans_eq ?_
    rw [div_pow, h3]
    field_simp
    norm_num

/-! ### Part (ii) -/

/-- The weight `y² ψ(y / Y)`. -/
def weight (Y y : ℝ) : ℝ := y ^ 2 * psi (y / Y)

theorem weight_eq {Y : ℝ} (hY : 0 < Y) (y : ℝ) : weight Y y = Y ^ 2 * ((y / Y) ^ 2 * psi (y / Y)) := by
  unfold weight
  field_simp

theorem weight_nonneg (Y y : ℝ) : 0 ≤ weight Y y := mul_nonneg (sq_nonneg _) (psi_nonneg _)

theorem weight_of_le {Y y : ℝ} (hY : 0 < Y) (h : Y ≤ y) : weight Y y = 0 := by
  rw [weight, psi_of_one_le ((one_le_div hY).mpr h), mul_zero]

theorem weight_of_nonpos {Y y : ℝ} (hY : 0 < Y) (h : y ≤ 0) : weight Y y = 0 := by
  rcases h.eq_or_lt with rfl | h
  · simp [weight]
  · rw [weight, psi, ite_eq_right fun h' => absurd h'.1 (not_le.mpr (div_neg_of_neg_of_pos h hY)),
      mul_zero]

theorem continuous_weight {Y : ℝ} (hY : 0 < Y) : Continuous (weight Y) := by
  rw [funext (weight_eq hY)]
  exact (continuous_sq_mul_psi.comp (continuous_id.div_const Y)).const_mul _

theorem integrable_weight {Y : ℝ} (hY : 0 < Y) : Integrable (weight Y) := by
  refine (continuous_weight hY).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := Y)) fun u hu => ?_)
  rw [mem_Icc, not_and_or, not_le, not_le] at hu
  exact hu.elim (fun h => weight_of_nonpos hY h.le) fun h => weight_of_le hY h.le

theorem integral_weight {Y : ℝ} (hY : 0 < Y) : ∫ y, weight Y y = 4 / 105 * Y ^ 3 := by
  have h : ∫ y, weight Y y = ∫ y in (0 : ℝ)..Y, weight Y y := by
    rw [intervalIntegral.integral_of_le hY.le]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_).symm
    rw [mem_Ioc, not_and_or, not_lt, not_le] at hy
    exact hy.elim (weight_of_nonpos hY) fun h => weight_of_le hY h.le
  rw [h]
  simp_rw [weight_eq hY]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun u => u ^ 2 * psi u) hY.ne', zero_div, div_self hY.ne',
    integral_sq_psi, smul_eq_mul]
  ring

/-- The part of the weight below `7 / 8`, where no runner has returned. -/
theorem lt_integral_weight {Y : ℝ} (hY : 16 ≤ Y) : 1 / 8 < ∫ y in Ioc 0 (7 / 8), weight Y y := by
  rw [← intervalIntegral.integral_of_le (by norm_num)]
  have h := intervalIntegral.integral_mono_on (a := 0) (b := 7 / 8) (by norm_num)
    (Continuous.intervalIntegrable (μ := volume) (u := fun y : ℝ => (15 / 16) ^ 4 * y ^ 2) (by fun_prop) _ _)
    ((continuous_weight (by linarith : 0 < Y)).intervalIntegrable _ _) fun y hy => ?_
  · refine lt_of_lt_of_le ?_ h
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
  · have h0 : 0 ≤ y / Y := div_nonneg hy.1 (by linarith)
    have h1 : y / Y ≤ 1 / 16 := by
      rw [div_le_iff₀ (by linarith)]
      linarith [hy.2]
    rw [weight, psi_eq h0 (by linarith), mul_comm]
    gcongr
    calc ((15 : ℝ) / 16) ^ 4 ≤ (1 - y / Y) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) 4
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)

/-- The inner integral in (4.7), bounded with (4.3). -/
theorem le_setIntegral_hits_weight {δ z Y u : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hz : 0 < z)
    (hY : z * Y = 8) (hu : z ≤ u) :
    2 * δ * (4 / 105 * Y ^ 3 - δ ^ 2 / z ^ 3) ≤ ∫ y in hits δ u, weight Y y := by
  have hY0 : 0 < Y := pos_of_mul_pos_right (by rw [hY]; norm_num) hz.le
  have hu0 : 0 < u := hz.trans_le hu
  have hN : ∀ y, ((⌈u * Y⌉₊ : ℕ) + 1 - δ) / u ≤ y → weight Y y = 0 := fun y hy => by
    refine weight_of_le hY0 (le_trans ((le_div_iff₀ hu0).mpr ?_) hy)
    linarith [Nat.le_ceil (u * Y)]
  have hw : ∀ s : ℝ, weight Y (s / u) = 1 / u ^ 2 * (s ^ 2 * psi (s / (u * Y))) := fun s => by
    rw [weight, div_div]
    ring
  rw [setIntegral_hits_eq hδ.le (by linarith) hu0 (continuous_weight hY0) (integrable_weight hY0) hN, one_div,
    le_inv_mul_iff₀ hu0]
  have h := intervalIntegral.integral_mono_on hδ.le
    (intervalIntegrable_const (c := 1 / u ^ 2 * (2 * (4 / 105 * (u * Y) ^ 3 - δ ^ 2))))
    (intervalIntegrable_hits_sum hδ.le hu0 (continuous_weight hY0) hN) fun e he => ?_
  · refine le_trans ?_ h
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have h1 : δ ^ 2 / u ^ 3 ≤ δ ^ 2 / z ^ 3 := by gcongr
    calc u * (2 * δ * (4 / 105 * Y ^ 3 - δ ^ 2 / z ^ 3))
        ≤ u * (2 * δ * (4 / 105 * Y ^ 3 - δ ^ 2 / u ^ 3)) := by gcongr
      _ = _ := by field_simp
  · simp_rw [hw, tsum_mul_left, ← mul_add]
    have h1 := quadrature_lower he.1 (he.2.trans hδ') (y := u * Y)
      (by rw [← hY]; gcongr)
    have h2 : e ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ he.1 he.2 2
    gcongr
    linarith

/-- Equation (4.8): if every runner stays within its budget, the mass of `[0, z]` is bounded below,
for every `z ≤ 1 / 2`. -/
theorem barrier_zbound {δ z : ℝ} {g : ℝ → ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 8) (hz : 0 < z)
    (hz' : z ≤ 1 / 2) (hg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u) (hgi : IntegrableOn g (Icc 0 1))
    (hg1 : ∫ u in Icc 0 1, g u = 1) (hJ : ∀ y, 0 < y → J δ g y ≤ 1) :
    z ^ 3 < 8 * (512 * (4 / 105) * (∫ u in Icc 0 z, g u) + δ ^ 2) := by
  classical
  obtain ⟨Y, hY⟩ : ∃ Y, z * Y = 8 := ⟨8 / z, by field_simp⟩
  have hY0 : 0 < Y := pos_of_mul_pos_right (by rw [hY]; norm_num) hz.le
  have hY16 : 16 ≤ Y := by nlinarith
  have hJ' : ∀ y, 0 < y → ∫ u in Icc 0 1 ∩ hits δ y, g u ≤ 2 * δ := fun y hy => by
    have := hJ y hy
    rwa [J, one_div, inv_mul_le_iff₀ (by positivity), mul_one] at this
  have hzs : Icc 0 z ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith)
  -- Fubini
  set F : ℝ → ℝ → ℝ := fun u y => (hits δ y).indicator g u * weight Y y with hF
  have hFi : Integrable (Function.uncurry F) ((volume.restrict (Icc 0 1)).prod volume) := by
    have h := (Integrable.mul_prod hgi (integrable_weight hY0)).indicator
      (isOpen_hits_prod δ).measurableSet
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only [indicator_apply, mem_ofPred_eq, Function.uncurry, hF]
    split_ifs <;> simp
  have hswap := integral_integral_swap hFi
  have hL : ∀ u, ∫ y, F u y = g u * ∫ y in hits δ u, weight Y y := fun u => by
    rw [← integral_const_mul, ← integral_indicator (measurableSet_hits δ u)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hF, indicator_apply, hits_comm (u := u)]
    split_ifs <;> simp
  have hR : ∀ y, ∫ u in Icc 0 1, F u y = (∫ u in Icc 0 1 ∩ hits δ y, g u) * weight Y y :=
    fun y => by
      rw [integral_mul_const, setIntegral_indicator (measurableSet_hits δ y)]
  simp_rw [hL, hR] at hswap
  -- the upper bound
  have hU : ∫ y, (∫ u in Icc 0 1 ∩ hits δ y, g u) * weight Y y ≤
      2 * δ * (4 / 105 * Y ^ 3 - ∫ y in Ioc 0 (7 / 8), weight Y y) := by
    rw [← integral_weight hY0, ← integral_indicator measurableSet_Ioc,
      ← integral_sub (integrable_weight hY0) ((integrable_weight hY0).indicator measurableSet_Ioc),
      ← integral_const_mul]
    refine integral_mono ?_ (((integrable_weight hY0).sub
      ((integrable_weight hY0).indicator measurableSet_Ioc)).const_mul _) fun y => ?_
    · simpa only [Function.uncurry_apply_pair, hR] using hFi.integral_prod_right
    · simp only [indicator_apply]
      split_ifs with hy
      · have : Icc 0 1 ∩ hits δ y = ∅ := by
          refine eq_empty_of_forall_notMem ?_
          rintro u ⟨hu, j, hj, h⟩
          have h1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
          have h2 := (abs_lt.mp h).1
          nlinarith [hy.1, hy.2, hu.1, hu.2]
        simp [this]
      · rcases le_or_gt y 0 with h0 | h0
        · simp [weight_of_nonpos hY0 h0]
        · rw [sub_zero]
          exact mul_le_mul_of_nonneg_right (hJ' y h0) (weight_nonneg _ _)
  -- the lower bound
  have hLo : 2 * δ * (4 / 105 * Y ^ 3 - δ ^ 2 / z ^ 3) -
      2 * δ * (4 / 105 * Y ^ 3) * (∫ u in Icc 0 z, g u) ≤
      ∫ u in Icc 0 1, g u * ∫ y in hits δ u, weight Y y := by
    have h1 : ∫ u in Icc 0 1, (2 * δ * (4 / 105 * Y ^ 3 - δ ^ 2 / z ^ 3) * g u -
        2 * δ * (4 / 105 * Y ^ 3) * (Icc 0 z).indicator g u) =
        2 * δ * (4 / 105 * Y ^ 3 - δ ^ 2 / z ^ 3) -
        2 * δ * (4 / 105 * Y ^ 3) * (∫ u in Icc 0 z, g u) := by
      rw [integral_sub (hgi.const_mul _) ((hgi.indicator measurableSet_Icc).const_mul _),
        integral_const_mul, integral_const_mul, hg1, mul_one, setIntegral_indicator
          measurableSet_Icc, inter_eq_right.mpr hzs]
    rw [← h1]
    refine setIntegral_mono_on ((hgi.const_mul _).sub ((hgi.indicator measurableSet_Icc).const_mul _))
      ?_ measurableSet_Icc fun u hu => ?_
    · simpa only [IntegrableOn, Function.uncurry_apply_pair, hL] using hFi.integral_prod_left
    · have hgu := hg u hu
      by_cases hzu : u ∈ Icc 0 z
      · rw [indicator_of_mem hzu]
        have h2 : 0 ≤ ∫ y in hits δ u, weight Y y := integral_nonneg fun y => weight_nonneg _ _
        have h3 : 0 ≤ δ ^ 2 / z ^ 3 := by positivity
        nlinarith [mul_nonneg hgu h2, mul_nonneg (mul_nonneg hδ.le h3) hgu]
      · rw [indicator_of_notMem hzu, mul_zero, sub_zero, mul_comm]
        have : z ≤ u := by
          by_contra! h
          exact hzu ⟨hu.1, h.le⟩
        exact mul_le_mul_of_nonneg_left (le_setIntegral_hits_weight hδ hδ' hz hY this) hgu
  have h8 := lt_integral_weight hY16
  rw [hswap] at hLo
  have h := hLo.trans hU
  have h' : 1 / 8 < δ ^ 2 / z ^ 3 + 4 / 105 * Y ^ 3 * ∫ u in Icc 0 z, g u := by
    have h2 : 0 < 2 * δ := by positivity
    have : 2 * δ * (4 / 105 * Y ^ 3 - δ ^ 2 / z ^ 3 - 4 / 105 * Y ^ 3 * ∫ u in Icc 0 z, g u) ≤
      2 * δ * (4 / 105 * Y ^ 3 - ∫ y in Ioc 0 (7 / 8), weight Y y) := by linarith
    linarith [le_of_mul_le_mul_left this h2]
  have hzY : z ^ 3 * Y ^ 3 = 512 := by rw [← mul_pow, hY]; norm_num
  have h3 := mul_lt_mul_of_pos_left h' (show 0 < 8 * z ^ 3 by positivity)
  have h4 : 8 * z ^ 3 * (δ ^ 2 / z ^ 3 + 4 / 105 * Y ^ 3 * ∫ u in Icc 0 z, g u) =
      8 * (512 * (4 / 105) * (∫ u in Icc 0 z, g u) + δ ^ 2) := by
    rw [← hzY]
    field_simp
    ring
  linarith

/-- **Theorem 1.7(ii).** No density, even one depending on `δ` and `Θ`, stays within the budget `2 δ`
for every single runner and for the initial departure at a horizon `Θ ≤ (δ² / 320)^(1/3)`. -/
theorem barrier_converse {δ Θ : ℝ} {g : ℝ → ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2560) (hΘ : 0 < Θ)
    (hg : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u) (hgi : IntegrableOn g (Icc 0 1))
    (hg1 : ∫ u in (0 : ℝ)..1, g u = 1) (hJ : ∀ y, 0 < y → J δ g y ≤ 1)
    (hinit : ∫ u in (0 : ℝ)..min 1 (δ / Θ), g u ≤ 2 * δ) :
    (δ ^ 2 / 320) ^ (1 / 3 : ℝ) < Θ := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc] at hg1
  have hm : 0 < min 1 (δ / Θ) := lt_min one_pos (by positivity)
  rw [intervalIntegral.integral_of_le hm.le, ← integral_Icc_eq_integral_Ioc] at hinit
  have hz : 0 < min (1 / 2) (δ / Θ) := lt_min (by norm_num) (by positivity)
  have h := barrier_zbound hδ (by linarith) hz (min_le_left _ _) hg hgi hg1 hJ
  have h1 : ∫ u in Icc 0 (min (1 / 2) (δ / Θ)), g u ≤ 2 * δ := by
    refine (setIntegral_mono_set (hgi.mono_set (Icc_subset_Icc_right (min_le_left _ _))) ?_
      (Icc_subset_Icc_right (min_le_min_right _ (by norm_num))).eventuallySubset).trans hinit
    exact (ae_restrict_mem measurableSet_Icc).mono fun u hu =>
      hg u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩
  have h2 : min (1 / 2) (δ / Θ) ^ 3 < 320 * δ := by nlinarith
  have h3 : min (1 / 2) (δ / Θ) = δ / Θ := by
    refine min_eq_right (le_of_lt ?_)
    by_contra! h4
    rw [min_eq_left h4] at h2
    norm_num at h2
    linarith
  rw [h3, div_pow, div_lt_iff₀ (by positivity)] at h2
  have h4 : δ ^ 2 / 320 < Θ ^ 3 := by
    have : δ * δ ^ 2 < δ * (320 * Θ ^ 3) := by linarith
    linarith [lt_of_mul_lt_mul_left this hδ.le]
  calc (δ ^ 2 / 320) ^ (1 / 3 : ℝ) < (Θ ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_lt_rpow (by positivity) h4 (by norm_num)
    _ = Θ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hΘ.le]
        norm_num

/-- Some probability density on `[0, 1]` stays within the budget `2 δ` for every single runner and for
the initial departure at the horizon `Θ`. -/
def Feasible (δ Θ : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, (∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ g u) ∧ IntegrableOn g (Icc 0 1) ∧
    ∫ u in (0 : ℝ)..1, g u = 1 ∧ (∀ y, 0 < y → J δ g y ≤ 1) ∧
    ∫ u in (0 : ℝ)..min 1 (δ / Θ), g u ≤ 2 * δ

/-- **Theorem 1.7, both parts.** The horizon `(10 δ²)^(1/3)` is feasible, and every feasible horizon
is larger than `(δ² / 320)^(1/3)`. So the smallest feasible horizon has order `δ^(2/3)`. -/
theorem barrier {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2560) :
    Feasible δ ((10 * δ ^ 2) ^ (1 / 3 : ℝ)) ∧
      ∀ Θ, 0 < Θ → Feasible δ Θ → (δ ^ 2 / 320) ^ (1 / 3 : ℝ) < Θ := by
  constructor
  · obtain ⟨h1, h2⟩ := barrier_attained hδ (by linarith : δ ≤ 1 / 8)
    refine ⟨phi, fun u _ => phi_nonneg u, integrable_phi.integrableOn, integral_phi, h1, ?_⟩
    refine le_trans ?_ h2
    have h3 : 0 ≤ min 1 (δ / (10 * δ ^ 2) ^ (1 / 3 : ℝ)) := by positivity
    exact intervalIntegral.integral_mono_interval le_rfl h3 (min_le_right _ _)
      (Filter.Eventually.of_forall phi_nonneg) integrable_phi.intervalIntegrable
  · rintro Θ hΘ ⟨g, hg, hgi, hg1, hJ, hinit⟩
    exact barrier_converse hδ hδ' hΘ hg hgi hg1 hJ hinit

end Paper3
