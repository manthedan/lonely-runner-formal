module

public import Paper2UniformShift.Defs
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic

/-! # The first unit window: `k L₁(v; α) ≥ √2 - 1` (Theorem 1.4 (ii), lower bound)

With `s = 1/√2` the weight `f(t) = min(1, 2s - 1 + 2 min(t, 1 - t))` has integral `2(√2 - 1)` over
`[0,1]`, and its sum over the times in `[0,1]` at which a runner of speed `v ≥ 1` is at a given point
is at most `v`. Integrating the covering condition against `f` gives the bound. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set

/-- `s = 1 / √2`. -/
def sq : ℝ := 1 / √2

/-- The weight `f(t) = min(1, 2s - 1 + 2 min(t, 1 - t))`. -/
def weight (t : ℝ) : ℝ := min 1 (2 * sq - 1 + 2 * min t (1 - t))

theorem sq_pos : 0 < sq := by unfold sq; positivity
theorem two_sq_sq : 2 * sq ^ 2 = 1 := by unfold sq; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem two_sq : 2 * sq = √2 := by
  unfold sq; rw [mul_one_div, div_eq_iff (by positivity)]; exact (Real.mul_self_sqrt (by norm_num)).symm
theorem half_lt_sq : 1 / 2 < sq := by nlinarith [two_sq_sq, sq_pos]
theorem sq_lt_one : sq < 1 := by nlinarith [two_sq_sq, sq_pos]

theorem continuous_weight : Continuous weight := by unfold weight; fun_prop
theorem weight_le_one (t : ℝ) : weight t ≤ 1 := min_le_left _ _
theorem weight_nonneg {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : 0 ≤ weight t := by
  have h1 : 0 ≤ min t (1 - t) := le_min h.1 (by linarith [h.2])
  exact le_min zero_le_one (by linarith [half_lt_sq])

/-- `∫₀¹ f = 2(√2 - 1)`. -/
theorem integral_weight : ∫ t in (0 : ℝ)..1, weight t = 2 * (√2 - 1) := by
  have hs := half_lt_sq
  have hs1 := sq_lt_one
  have hi : ∀ a b, IntervalIntegrable weight volume a b := fun a b =>
    continuous_weight.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (1 - sq)) (hi _ _),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (1 - sq) sq) (hi _ _)]
  have e1 : ∫ t in (0 : ℝ)..(1 - sq), weight t = ∫ t in (0 : ℝ)..(1 - sq), (2 * sq - 1 + 2 * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have : min t (1 - t) = t := min_eq_left (by linarith [ht.2])
    simp only [weight, this]
    exact min_eq_right (by linarith [ht.2])
  have e2 : ∫ t in (1 - sq)..sq, weight t = ∫ t in (1 - sq)..sq, (1 : ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have : 1 - sq ≤ min t (1 - t) := le_min ht.1 (by linarith [ht.2])
    exact min_eq_left (by linarith)
  have e3 : ∫ t in sq..(1 : ℝ), weight t = ∫ t in sq..(1 : ℝ), (2 * sq + 1 - 2 * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have : min t (1 - t) = 1 - t := min_eq_right (by linarith [ht.1])
    simp only [weight, this]
    rw [min_eq_right (by linarith [ht.1])]; ring
  have lin : ∀ p q a b : ℝ, ∫ t in a..b, (p + q * t) = p * (b - a) + q * ((b ^ 2 - a ^ 2) / 2) := by
    intro p q a b
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
    ring
  have e3' : ∀ t : ℝ, 2 * sq + 1 - 2 * t = 2 * sq + 1 + -2 * t := fun t => by ring
  simp only [e3'] at e3
  rw [e1, e2, e3, lin, lin, intervalIntegral.integral_const, smul_eq_mul, ← two_sq]
  linarith [two_sq_sq]

/-- The tangency identity behind `4s - 2 + 2d ≤ 1 / (1 - d)`. -/
theorem tangency (d : ℝ) : 1 - (1 - d) * (4 * sq - 2 + 2 * d) = 2 * (1 - d - sq) ^ 2 := by
  linear_combination (-1 : ℝ) * two_sq_sq

theorem tangency_nonneg (d : ℝ) : 0 ≤ 1 - (1 - d) * (4 * sq - 2 + 2 * d) := by
  rw [tangency]; positivity

theorem tangent_line {d : ℝ} (hd : d < 1) : 4 * sq - 2 + 2 * d ≤ 1 / (1 - d) := by
  rw [le_div_iff₀ (by linarith)]; linarith [tangency_nonneg d]

/-- The weight over the times `(θ + m) / v`, `a ≤ m ≤ b`, lying in `[0,1]` sums to at most `v`. -/
theorem fibre_sum {v θ : ℝ} (hv : 1 ≤ v) (a b : ℤ) (ha : 0 ≤ (θ + a) / v) (hb : (θ + b) / v ≤ 1) :
    ∑ m ∈ Finset.Icc a b, weight ((θ + m) / v) ≤ v := by
  have hv0 : 0 < v := by linarith
  rcases lt_trichotomy a b with hab | rfl | hab
  · -- at least two solutions
    have hN : (1 : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast (by omega : 1 ≤ b - a)
    set N : ℝ := (b : ℝ) - a with hNdef
    have hNv : N ≤ v := by
      have h1 : 0 ≤ θ + a := by
        have := mul_nonneg ha hv0.le; rwa [div_mul_cancel₀ _ hv0.ne'] at this
      have h2 : θ + b ≤ v := by rwa [div_le_one hv0] at hb
      linarith
    have hsplit : Finset.Icc a b = insert a (insert b (Finset.Ioo a b)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hsplit, Finset.sum_insert (by simp [hab.ne]), Finset.sum_insert (by simp)]
    have hmid : ∑ m ∈ Finset.Ioo a b, weight ((θ + m) / v) ≤ N - 1 := by
      calc _ ≤ ∑ _m ∈ Finset.Ioo a b, (1 : ℝ) := Finset.sum_le_sum fun _ _ => weight_le_one _
        _ = ((b - a - 1).toNat : ℝ) := by simp
        _ = N - 1 := by
          have : ((b - a - 1).toNat : ℤ) = b - a - 1 := Int.toNat_of_nonneg (by omega)
          have h3 : (((b - a - 1).toNat : ℤ) : ℝ) = ((b - a - 1 : ℤ) : ℝ) := by rw [this]
          push_cast at h3; linarith
    have h1 : weight ((θ + a) / v) ≤ 2 * sq - 1 + 2 * ((θ + a) / v) :=
      (min_le_right _ _).trans (by linarith [min_le_left ((θ + a) / v) (1 - (θ + a) / v)])
    have h2 : weight ((θ + b) / v) ≤ 2 * sq - 1 + 2 * (1 - (θ + b) / v) :=
      (min_le_right _ _).trans (by linarith [min_le_right ((θ + b) / v) (1 - (θ + b) / v)])
    have hd : (θ + a) / v + (1 - (θ + b) / v) = 1 - N / v := by rw [hNdef]; ring
    have h3 := tangent_line (d := 1 - N / v) (by have : 0 < N / v := by positivity
                                                 linarith)
    have h4 : 1 / (1 - (1 - N / v)) = v / N := by rw [sub_sub_cancel, one_div_div]
    rw [h4] at h3
    have h5 : v / N ≤ v - N + 1 := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  · simpa using (weight_le_one _).trans hv
  · rw [Finset.Icc_eq_empty (by omega)]; simpa using hv0.le

/-- The set of reals within `δ` of an integer. -/
def near (δ : ℝ) : Set ℝ := {y | ‖(y : UnitAddCircle)‖ ≤ δ}

theorem measurableSet_near (δ : ℝ) : MeasurableSet (near δ) :=
  measurableSet_le (by fun_prop) measurable_const

theorem add_int_mem_near {δ x : ℝ} (n : ℤ) : x + n ∈ near δ ↔ x ∈ near δ := by
  have : ((x + n : ℝ) : UnitAddCircle) = x := by
    rw [AddCircle.coe_add]; simp
  simp only [near, mem_ofPred_eq, this]

theorem integral_near {δ : ℝ} (h : 2 * δ ≤ 1) (h0 : 0 ≤ δ) :
    ∫ x in (0 : ℝ)..1, (near δ).indicator (fun _ => (1 : ℝ)) x = 2 * δ := by
  have h1 := UnitAddCircle.intervalIntegral_preimage 0
    ((Metric.closedBall (0 : UnitAddCircle) δ).indicator fun _ => (1 : ℝ))
  have h2 : ∀ x : ℝ, (Metric.closedBall (0 : UnitAddCircle) δ).indicator (fun _ => (1 : ℝ)) x =
      (near δ).indicator (fun _ => (1 : ℝ)) x := by
    intro x
    have hiff : (x : UnitAddCircle) ∈ Metric.closedBall (0 : UnitAddCircle) δ ↔ x ∈ near δ := by
      rw [Metric.mem_closedBall, dist_zero_right]; rfl
    by_cases hx : x ∈ near δ
    · rw [indicator_of_mem hx, indicator_of_mem (hiff.2 hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (mt hiff.1 hx)]
  simp only [h2, zero_add] at h1
  rw [h1, integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const, Measure.real,
    AddCircle.volume_closedBall, smul_eq_mul, mul_one, min_eq_right h,
    ENNReal.toReal_ofReal (by positivity)]

theorem intervalIntegrable_sum {κ : Type*} {S : Finset κ} {f : κ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x => ∑ i ∈ S, f i x) volume a b := by
  convert IntervalIntegrable.sum S h using 1
  ext x; simp

/-- The unfolded integral: `∫₀¹ f(t) 1[‖vt + α‖ ≤ δ] dt ≤ 2δ`. -/
theorem integral_slab {v α δ : ℝ} (hv : 1 ≤ v) (h0 : 0 ≤ δ) (h : 2 * δ ≤ 1) :
    ∫ t in (0 : ℝ)..1, ((fun t => v * t + α) ⁻¹' near δ).indicator weight t ≤ 2 * δ := by
  have hv0 : 0 < v := by linarith
  set F : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator weight with hF
  have hF0 : ∀ t, 0 ≤ F t := fun t => indicator_nonneg (fun t ht => weight_nonneg ht) t
  have hFi : Integrable F :=
    (integrable_indicator_iff measurableSet_Icc).2 continuous_weight.continuousOn.integrableOn_Icc
  set A : ℝ → ℝ := fun y => F ((y - α) / v) with hA
  have hAi : Integrable A := (hFi.comp_div hv0.ne').comp_sub_right α
  set G : ℝ → ℝ := (near δ).indicator A with hG
  have hGi : Integrable G := hAi.indicator (measurableSet_near δ)
  -- change of variables
  have e1 : ∫ t in (0 : ℝ)..1, ((fun t => v * t + α) ⁻¹' near δ).indicator weight t
      = v⁻¹ * ∫ y, G y := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
      ← integral_indicator measurableSet_Icc]
    have : ∀ t, (Icc (0 : ℝ) 1).indicator (((fun t => v * t + α) ⁻¹' near δ).indicator weight) t
        = (fun y => G (y + α)) (v * t) := by
      intro t
      have h2 : (v * t + α - α) / v = t := by field_simp; ring
      simp only [hG, hA, hF, indicator, mem_preimage, h2]
      split_ifs <;> simp_all
    simp only [this]
    rw [Measure.integral_comp_mul_left (fun y => G (y + α)) v, integral_add_right_eq_self G α,
      abs_of_pos (inv_pos.2 hv0), smul_eq_mul]
  -- unfolding over the integers
  obtain ⟨M, hM⟩ := exists_nat_gt (|α| + v + 1)
  have hαM := abs_lt.1 (show |α| < (M : ℝ) - v - 1 by linarith)
  set S : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hz : ∀ n ∉ S, ∀ x ∈ Icc (0 : ℝ) 1, A (x + n) = 0 := by
    intro n hn x hx
    refine indicator_of_notMem (fun hc => hn ?_) _
    have h1 : 0 ≤ x + n - α := by
      have := mul_nonneg hc.1 hv0.le; rwa [div_mul_cancel₀ _ hv0.ne'] at this
    have h2 : x + n - α ≤ v := by have := hc.2; rwa [div_le_one hv0] at this
    rw [Finset.mem_Icc]
    constructor
    · have : ((-(M : ℤ) : ℤ) : ℝ) ≤ n := by push_cast; linarith [hx.2]
      exact_mod_cast this
    · have : (n : ℝ) ≤ (M : ℤ) := by push_cast; linarith [hx.1]
      exact_mod_cast this
  have e2 : ∫ y, G y = ∑ n ∈ S, ∫ x in (0 : ℝ)..1, G (x + n) := by
    refine hGi.hasSum_intervalIntegral_comp_add_int.unique (hasSum_sum_of_ne_finset_zero ?_)
    intro n hn
    rw [intervalIntegral.integral_congr (g := fun _ => 0), intervalIntegral.integral_zero]
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    simp only [hG, indicator, hz n hn x hx, ite_self]
  have hGn : ∀ n : ℤ, IntervalIntegrable (fun x => G (x + n)) volume 0 1 := fun n =>
    (hGi.comp_add_right (n : ℝ)).intervalIntegrable
  rw [e1, e2, ← intervalIntegral.integral_finsetSum fun n _ => hGn n]
  have hnear : IntervalIntegrable ((near δ).indicator fun _ => (1 : ℝ)) volume 0 1 := by
    rw [intervalIntegrable_iff]
    exact (integrableOn_const (by simp)).indicator (measurableSet_near δ)
  have hle : ∫ x in (0 : ℝ)..1, ∑ n ∈ S, G (x + n) ≤
      ∫ x in (0 : ℝ)..1, v * (near δ).indicator (fun _ => (1 : ℝ)) x := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_sum fun n _ => hGn n) (hnear.const_mul v) fun x hx => ?_
    by_cases hxn : x ∈ near δ
    · have h1 : ∀ n : ℤ, G (x + n) = A (x + n) := fun n =>
        indicator_of_mem ((add_int_mem_near n).2 hxn) _
      simp only [h1, indicator_of_mem hxn, mul_one]
      set T : Finset ℤ := Finset.Icc ⌈α - x⌉ ⌊v + α - x⌋
      have hT : ∀ n : ℤ, n ∈ T ↔ (x + n - α) / v ∈ Icc (0 : ℝ) 1 := by
        intro n
        rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, mem_Icc, le_div_iff₀ hv0, div_le_one hv0]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      calc ∑ n ∈ S, A (x + n) ≤ ∑ n ∈ S ∪ T, A (x + n) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => hF0 _
        _ = ∑ n ∈ T, A (x + n) := (Finset.sum_subset Finset.subset_union_right fun n _ hn =>
            indicator_of_notMem (fun hc => hn ((hT n).2 hc)) _).symm
        _ = ∑ n ∈ T, weight ((x - α + n) / v) := Finset.sum_congr rfl fun n hn => by
            have h3 : (x - α + n) / v = (x + n - α) / v := by ring
            rw [h3]; exact indicator_of_mem ((hT n).1 hn) _
        _ ≤ v := by
            by_cases hTe : ⌈α - x⌉ ≤ ⌊v + α - x⌋
            · refine fibre_sum hv _ _ ?_ ?_
              · have := ((hT _).1 (Finset.left_mem_Icc.2 hTe)).1
                rwa [show (x - α + (⌈α - x⌉ : ℤ)) / v = (x + (⌈α - x⌉ : ℤ) - α) / v by ring]
              · have := ((hT _).1 (Finset.right_mem_Icc.2 hTe)).2
                rwa [show (x - α + (⌊v + α - x⌋ : ℤ)) / v = (x + (⌊v + α - x⌋ : ℤ) - α) / v by ring]
            · simp only [T, Finset.Icc_eq_empty hTe, Finset.sum_empty]; exact hv0.le
    · have h1 : ∀ n : ℤ, G (x + n) = 0 := fun n =>
        indicator_of_notMem (fun hc => hxn ((add_int_mem_near n).1 hc)) _
      simp [h1, indicator_of_notMem hxn]
  rw [intervalIntegral.integral_const_mul, integral_near h h0] at hle
  calc v⁻¹ * _ ≤ v⁻¹ * (v * (2 * δ)) := mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hv0.le)
    _ = 2 * δ := by field_simp

/-- `L₁(v; α) = max_{0 ≤ t ≤ 1} min_i ‖v_i t + α_i‖`. -/
def L1 {ι : Type*} (v α : ι → ℝ) : ℝ :=
  ⨆ t : Icc (0 : ℝ) 1, ⨅ i, ‖((v i * t + α i : ℝ) : UnitAddCircle)‖

section L1
variable {ι : Type*} [Fintype ι] [Nonempty ι] (v α : ι → ℝ)

theorem continuous_minNorm :
    Continuous fun t : ℝ => ⨅ i, ‖((v i * t + α i : ℝ) : UnitAddCircle)‖ := by
  have : (fun t : ℝ => ⨅ i, ‖((v i * t + α i : ℝ) : UnitAddCircle)‖) = fun t =>
      Finset.univ.inf' Finset.univ_nonempty fun i => ‖((v i * t + α i : ℝ) : UnitAddCircle)‖ := by
    ext t; rw [Finset.inf'_univ_eq_ciInf]
  rw [this]
  refine Continuous.finset_inf'_apply _ fun i _ => ?_
  exact continuous_norm.comp ((AddCircle.continuous_mk' 1).comp (by fun_prop))

/-- The supremum in `L₁` is attained. -/
theorem exists_L1 : ∃ t ∈ Icc (0 : ℝ) 1,
    L1 v α = ⨅ i, ‖((v i * t + α i : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨t, ht, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one)
    (continuous_minNorm v α).continuousOn
  exact ⟨t, ht, le_antisymm (ciSup_le fun x => hmax x.2)
    (le_ciSup (f := fun t : Icc (0 : ℝ) 1 => ⨅ i, ‖((v i * t + α i : ℝ) : UnitAddCircle)‖)
      ⟨_, by rintro _ ⟨x, rfl⟩; exact hmax x.2⟩ ⟨t, ht⟩)⟩

/-- **Theorem 1.4 (ii), lower bound.** `k L₁(v; α) ≥ √2 - 1` for all speeds `v_i ≥ 1`. -/
theorem window_lower_bound (hv : ∀ i, 1 ≤ v i) : √2 - 1 ≤ Fintype.card ι * L1 v α := by
  obtain ⟨t₀, -, ht₀⟩ := exists_L1 v α
  have hbdd : BddAbove (range fun t : Icc (0 : ℝ) 1 =>
      ⨅ i, ‖((v i * t + α i : ℝ) : UnitAddCircle)‖) :=
    ⟨1 / 2, by rintro _ ⟨p, rfl⟩; exact iInf_norm_le_half _⟩
  set δ := L1 v α with hδ
  have h0 : 0 ≤ δ := by rw [ht₀]; exact Real.iInf_nonneg fun i => norm_nonneg _
  have h1 : 2 * δ ≤ 1 := by rw [ht₀]; linarith [iInf_norm_le_half fun i => ((v i * t₀ + α i : ℝ) : UnitAddCircle)]
  have hcov : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, v i * t + α i ∈ near δ := by
    intro t ht
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite
      (f := fun i => ‖((v i * t + α i : ℝ) : UnitAddCircle)‖)
    exact ⟨i, hi.trans_le (le_ciSup hbdd ⟨t, ht⟩)⟩
  have hint : ∀ i, IntervalIntegrable
      (((fun t => v i * t + α i) ⁻¹' near δ).indicator weight) volume 0 1 := by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact ((continuous_weight.integrableOn_Icc).mono_set Ioc_subset_Icc_self).indicator
      ((measurableSet_near δ).preimage (by fun_prop))
  have h2 : ∫ t in (0 : ℝ)..1, weight t ≤
      ∫ t in (0 : ℝ)..1, ∑ i, ((fun t => v i * t + α i) ⁻¹' near δ).indicator weight t := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (continuous_weight.intervalIntegrable _ _)
      (intervalIntegrable_sum fun i _ => hint i)
      fun t ht => ?_
    obtain ⟨i, hi⟩ := hcov t ht
    rw [← indicator_of_mem (s := (fun t => v i * t + α i) ⁻¹' near δ) hi weight]
    exact Finset.single_le_sum (f := fun i => ((fun t => v i * t + α i) ⁻¹' near δ).indicator weight t)
      (fun j _ => indicator_apply_nonneg fun _ => weight_nonneg ht) (Finset.mem_univ i)
  rw [integral_weight, intervalIntegral.integral_finsetSum fun i _ => hint i] at h2
  have h3 := h2.trans (Finset.sum_le_sum fun i _ => integral_slab (α := α i) (hv i) h0 h1)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  linarith

/-- The same bound as a statement about one time in `[0,1]`. -/
theorem window_exists (hv : ∀ i, 1 ≤ v i) : ∃ t ∈ Icc (0 : ℝ) 1, ∀ i,
    (√2 - 1) / Fintype.card ι ≤ ‖((v i * t + α i : ℝ) : UnitAddCircle)‖ := by
  obtain ⟨t, ht, h⟩ := exists_L1 v α
  refine ⟨t, ht, fun i => ?_⟩
  have h1 := window_lower_bound v α hv
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀' hk]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hk.le)
  rw [h]
  exact ciInf_le (bddBelow_norm fun i => ((v i * t + α i : ℝ) : UnitAddCircle)) i

end L1

end Paper2
