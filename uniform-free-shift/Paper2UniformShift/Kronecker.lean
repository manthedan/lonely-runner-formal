module

public import Paper2UniformShift.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Tactic

/-! # Kronecker's theorem for a half-line

If `β₁, …, β_d` are linearly independent over `ℤ`, the points `τ β`, `τ ≥ 0`, are dense in the torus
`𝕋ᵈ`. The proof is Weyl's: the time averages of a character tend to its integral, hence so do those
of a continuous function, and a nonnegative function supported off the orbit has integral zero. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set Filter Topology UnitAddTorus

variable {κ : Type*}

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨by rw [AddCircle.measure_univ, ENNReal.ofReal_one]⟩

/-- The orbit `τ ↦ τ β` in the torus. -/
def orbit (β : κ → ℝ) (τ : ℝ) : UnitAddTorus κ := fun j => ((τ * β j : ℝ) : UnitAddCircle)

theorem continuous_orbit (β : κ → ℝ) : Continuous (orbit β) :=
  continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (by fun_prop)

/-- The time average of `f` along the orbit. -/
def average (β : κ → ℝ) (f : C(UnitAddTorus κ, ℂ)) (T : ℝ) : ℂ :=
  (T : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..T, f (orbit β τ)

theorem intervalIntegrable_orbit (β : κ → ℝ) (f : C(UnitAddTorus κ, ℂ)) (a b : ℝ) :
    IntervalIntegrable (fun τ => f (orbit β τ)) volume a b :=
  (f.continuous.comp (continuous_orbit β)).intervalIntegrable a b

theorem norm_average_sub_le (β : κ → ℝ) (f g : C(UnitAddTorus κ, ℂ)) {T : ℝ} (hT : 0 < T) :
    ‖average β f T - average β g T‖ ≤ ‖f - g‖ := by
  unfold average
  rw [← mul_sub, ← intervalIntegral.integral_sub (intervalIntegrable_orbit β f _ _)
    (intervalIntegrable_orbit β g _ _), norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
    hT.le, inv_mul_le_iff₀ hT]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
    (f := fun τ => f (orbit β τ) - g (orbit β τ)) (C := ‖f - g‖)
    fun τ _ => (f - g).norm_coe_le_norm _
  rwa [sub_zero, abs_of_pos hT, mul_comm] at h

variable [Fintype κ]

theorem mFourier_orbit (β : κ → ℝ) (n : κ → ℤ) (τ : ℝ) :
    mFourier n (orbit β τ)
      = Complex.exp ((2 * Real.pi * (∑ j, n j * β j : ℝ) * Complex.I : ℂ) * τ) := by
  simp only [mFourier, ContinuousMap.coe_mk, orbit, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [div_one]; ring

/-- The integral of a nontrivial character vanishes. -/
theorem integral_mFourier {n : κ → ℤ} (hn : n ≠ 0) : ∫ x : UnitAddTorus κ, mFourier n x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hn
  have hi' : (n i : ℝ) ≠ 0 := by exact_mod_cast hi
  -- translation by `y` multiplies the character by `-1`
  classical
  let y : κ → ℝ := Pi.single i (1 / (2 * n i))
  have hy : mFourier n (orbit y 1) = -1 := by
    have h1 : ∑ j, (n j : ℝ) * y j = 1 / 2 := by
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [y, hj]) (by simp)]
      simp only [y, Pi.single_eq_same]; field_simp
    rw [mFourier_orbit, h1, ← Complex.exp_pi_mul_I]
    congr 1; push_cast; ring
  have hmul : ∀ x, mFourier n (x + orbit y 1) = -mFourier n x := fun x => by
    have : mFourier n (x + orbit y 1) = mFourier n x * mFourier n (orbit y 1) := by
      simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul]
    rw [this, hy, mul_neg_one]
  have h := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus κ)))
    (fun x => mFourier n x) (orbit y 1)
  simp_rw [hmul] at h
  rw [integral_neg] at h
  linear_combination -(1 / 2 : ℂ) * h

/-- The time averages of a character tend to its integral. -/
theorem tendsto_average_mFourier {β : κ → ℝ} (hβ : ∀ n : κ → ℤ, ∑ j, n j * β j = 0 → n = 0)
    (n : κ → ℤ) : Tendsto (average β (mFourier n)) atTop (𝓝 (∫ x, mFourier n x)) := by
  by_cases hn : n = 0
  · subst hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp [average, mFourier_zero, hT.ne']
  rw [integral_mFourier hn]
  set c : ℂ := 2 * Real.pi * (∑ j, n j * β j : ℝ) * Complex.I with hc
  have hs : (∑ j, n j * β j : ℝ) ≠ 0 := fun h => hn (hβ n h)
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (by exact_mod_cast Real.pi_ne_zero)) (by exact_mod_cast hs)) Complex.I_ne_zero
  have h1 : ∀ᶠ T : ℝ in atTop, ‖average β (mFourier n) T‖ ≤ T⁻¹ * (2 / ‖c‖) := by
    filter_upwards [eventually_gt_atTop 0] with T hT
    unfold average
    simp_rw [mFourier_orbit, ← hc]
    rw [integral_exp_mul_complex hc0, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hT.le, norm_div]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
      (inv_nonneg.2 hT.le)
    have e : ∀ x : ℝ, ‖Complex.exp (c * x)‖ = 1 := fun x => by
      rw [show c * x = ((2 * Real.pi * (∑ j, n j * β j) * x : ℝ) : ℂ) * Complex.I by
        rw [hc]; push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    refine (norm_sub_le _ _).trans ?_
    rw [e, e]; norm_num
  refine squeeze_zero_norm' h1 ?_
  simpa using tendsto_inv_atTop_zero.mul_const (2 / ‖c‖)

/-- The time averages of a trigonometric polynomial tend to its integral. -/
theorem tendsto_average_span {β : κ → ℝ} (hβ : ∀ n : κ → ℤ, ∑ j, n j * β j = 0 → n = 0)
    {p : C(UnitAddTorus κ, ℂ)} (hp : p ∈ Submodule.span ℂ (range (mFourier (d := κ)))) :
    Tendsto (average β p) atTop (𝓝 (∫ x, p x)) := by
  have hint : ∀ f : C(UnitAddTorus κ, ℂ), Integrable (fun x => f x) volume := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  induction hp using Submodule.span_induction with
  | mem _ h => obtain ⟨n, rfl⟩ := h; exact tendsto_average_mFourier hβ n
  | zero =>
    have h : average β (0 : C(UnitAddTorus κ, ℂ)) = fun _ => 0 := by ext T; simp [average]
    rw [h]
    simp
  | add f g _ _ hf hg =>
    have h := hf.add hg
    rw [← integral_add (hint f) (hint g)] at h
    refine h.congr fun T => ?_
    simp only [average, add_apply]
    rw [intervalIntegral.integral_add (intervalIntegrable_orbit β f _ _)
      (intervalIntegrable_orbit β g _ _), mul_add]
  | smul a f _ hf =>
    have h := hf.const_mul a
    rw [← integral_const_mul] at h
    refine h.congr fun T => ?_
    simp only [average, smul_apply, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]; ring

/-- **Kronecker's theorem.** A half-line with integrally independent slopes meets every nonempty
open subset of the torus. -/
theorem exists_orbit_mem {β : κ → ℝ} (hβ : ∀ n : κ → ℤ, ∑ j, n j * β j = 0 → n = 0)
    {U : Set (UnitAddTorus κ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ τ : ℝ, 0 ≤ τ ∧ orbit β τ ∈ U := by
  by_contra hc
  push Not at hc
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨f, hf, hf0, hf1⟩ := CompletelyRegularSpace.completely_regular x₀ Uᶜ hU.isClosed_compl
    (by simpa using hx₀)
  -- `g = 1 - f` is supported in `U` and `g x₀ = 1`
  let g : UnitAddTorus κ → ℝ := fun x => 1 - f x
  have hg : Continuous g := by fun_prop
  have hg0 : ∀ x, 0 ≤ g x := fun x => sub_nonneg.2 (f x).2.2
  have hgint : Integrable g volume :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpos : 0 < ∫ x, g x := by
    refine (integral_pos_iff_support_of_nonneg hg0 hgint).2 ?_
    exact hg.isOpen_support.measure_pos _ ⟨x₀, by simp [g, hf0]⟩
  let G : C(UnitAddTorus κ, ℂ) := ⟨fun x => (g x : ℂ), by fun_prop⟩
  have hG : ∫ x, G x = ((∫ x, g x : ℝ) : ℂ) := integral_ofReal
  have hG0 : ∀ T, 0 ≤ T → average β G T = 0 := fun T hT => by
    have : ∫ τ in (0 : ℝ)..T, G (orbit β τ) = ∫ τ in (0 : ℝ)..T, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun τ hτ => ?_
      rw [uIcc_of_le hT] at hτ
      have : f (orbit β τ) = 1 := hf1 (hc τ hτ.1)
      simp [G, g, this]
    rw [average, this, intervalIntegral.integral_zero, mul_zero]
  set I := ∫ x, g x with hI
  have hmem : G ∈ closure (Submodule.span ℂ (range (mFourier (d := κ))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hpG⟩ := Metric.mem_closure_iff.1 hmem (I / 3) (by positivity)
  rw [dist_eq_norm] at hpG
  have hlim := tendsto_average_span hβ hp
  obtain ⟨T, hT, hTpos⟩ := ((Metric.tendsto_nhds.1 hlim (I / 3) (by positivity)).and
    (eventually_gt_atTop 0)).exists
  rw [dist_eq_norm] at hT
  have h1 := norm_average_sub_le β G p hTpos
  rw [hG0 T hTpos.le, zero_sub, norm_neg] at h1
  have h2 : ‖∫ x, G x - p x‖ ≤ ‖G - p‖ := by
    have := norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus κ)))
      (f := fun x => G x - p x) (C := ‖G - p‖) (.of_forall fun x => (G - p).norm_coe_le_norm x)
    simpa using this
  have hint : ∀ f : C(UnitAddTorus κ, ℂ), Integrable (fun x => f x) volume := fun f =>
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub (hint G) (hint p)] at h2
  have h3 : ‖∫ x, G x‖ ≤ ‖(∫ x, G x) - ∫ x, p x‖ + ‖average β p T - ∫ x, p x‖
      + ‖average β p T‖ := by
    have e : ∫ x, G x = ((∫ x, G x) - ∫ x, p x) - (average β p T - ∫ x, p x)
      + average β p T := by ring
    calc ‖∫ x, G x‖ = ‖((∫ x, G x) - ∫ x, p x) - (average β p T - ∫ x, p x) + average β p T‖ := by
          rw [← e]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
  rw [hG, Complex.norm_real, Real.norm_of_nonneg hpos.le] at h3
  rw [hG] at h2
  linarith

end Paper2
