module

public import Gain55.EulerProductLocal
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-!
The spatial weight W(x) = exp(-d₀L(x) - TB(x)) and the integral Z₀ in (33). The weight is
positive and nonincreasing on the positive axis, and integrable there since d₀ > 1.
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55.EulerProduct

variable {E : EulerParams} {a θ : ℕ → ℝ}

theorem B_nonneg (E : EulerParams) (x : ℝ) : 0 ≤ E.B x :=
  le_max_of_le_left (mul_nonneg (by norm_num) (le_max_left _ _))

/-- B is nondecreasing on the positive axis. -/
theorem B_mono (hE : E.Valid a) : MonotoneOn E.B (Set.Ioi 0) := fun _ hx _ _ hxy =>
  selectionProfile_mono hE.ell_nonneg hx Set.self_mem_Ici (Set.mem_Ici.mpr hxy) hxy

theorem L_mono (hE : E.Valid a) : MonotoneOn E.L (Set.Ioi 0) := fun x hx y _ hxy => by
  have h0 := x0_pos hE
  have h1 : 0 ≤ x/E.x0 := div_nonneg (le_of_lt hx) h0.le
  have h2 : x/E.x0 ≤ y/E.x0 := div_le_div_of_nonneg_right hxy h0.le
  exact Real.monotoneOn_posLog (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) h2

theorem spatial_pos (E : EulerParams) (x : ℝ) : 0 < E.spatial x := Real.exp_pos _

theorem spatial_antitone (hE : E.Valid a) : AntitoneOn E.spatial (Set.Ioi 0) := by
  intro x hx y hy hxy
  apply Real.exp_le_exp.mpr
  have h1 := mul_le_mul_of_nonneg_left (L_mono hE hx hy hxy) (zero_le_one.trans hE.d0_gt.le)
  have h2 := mul_le_mul_of_nonneg_left (B_mono hE hx hy hxy) hE.T_pos.le
  linarith

theorem spatial_le (hE : E.Valid a) (x : ℝ) : E.spatial x ≤ Real.exp (-E.d0*E.L x) :=
  Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hE.T_pos.le (B_nonneg E x)))

/-- The density exp(-d₀L) has finite mass on the positive axis. -/
theorem integrableOn_exp_L (hE : E.Valid a) :
    IntegrableOn (fun x => Real.exp (-E.d0*E.L x)) (Set.Ioi 0) := by
  have h0 := x0_pos hE
  rw [← Set.Ioc_union_Ioi_eq_Ioi h0.le]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).congr_fun (fun x hx => ?_)
      measurableSet_Ioc
    have : E.L x = 0 := (Real.posLog_eq_zero_iff _).2 (by
      rw [abs_of_pos (div_pos hx.1 h0)]
      exact (div_le_one h0).2 hx.2)
    simp [this]
  · refine IntegrableOn.congr_fun (f := fun x => (E.x0)^E.d0*x^(-E.d0))
      ((integrableOn_Ioi_rpow_of_lt (by linarith [hE.d0_gt]) h0).const_mul _)
      (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := h0.trans hx
    have : E.L x = Real.log x - Real.log E.x0 := by
      rw [← Real.log_div hx0.ne' h0.ne']
      refine Real.posLog_eq_log ?_
      rw [abs_of_pos (div_pos hx0 h0)]
      exact (one_le_div h0).2 (le_of_lt hx)
    beta_reduce
    rw [this, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos hx0, ← Real.exp_add]
    ring_nf

/-- Multiplying the weight by a bounded nonincreasing function preserves integrability. -/
theorem integrableOn_spatial_mul (hE : E.Valid a) {f : ℝ → ℝ} {C : ℝ}
    (h0 : ∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ f x) (hf : AntitoneOn f (Set.Ioi 0))
    (hC : ∀ x ∈ Set.Ioi (0:ℝ), f x ≤ C) :
    IntegrableOn (fun x => E.spatial x*f x) (Set.Ioi 0) := by
  refine ((integrableOn_exp_L hE).mul_const C).mono' ?_ ?_
  · exact ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi (spatial_antitone hE)).mul
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hf)).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (spatial_pos E x).le (h0 x hx))]
    exact mul_le_mul (spatial_le hE x) (hC x hx) (h0 x hx) (Real.exp_pos _).le

/-- The integrand of Z₀ is integrable. -/
theorem integrableOn_volume (hE : E.Valid a) (hθ : ∀ p ∈ E.smallPrimes, 0 ≤ θ p) :
    IntegrableOn (fun x => E.spatial x*∏ p ∈ E.smallPrimes, E.smallFactor (θ p) (a p) p x)
      (Set.Ioi 0) := by
  have h0 : ∀ p ∈ E.smallPrimes, ∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ E.smallFactor (θ p) (a p) p x :=
    fun p hp x hx => zero_le_one.trans (one_le_smallFactor hE hp (hθ p hp) hx)
  exact integrableOn_spatial_mul hE (fun x hx => prod_nonneg fun p hp => h0 p hp x hx)
    (AntitoneOn.finsetProd (fun p hp => smallFactor_antitone hE hp (hθ p hp)) h0)
    (fun x hx => prod_le_prod₀ (fun p hp => h0 p hp x hx) fun p hp => smallFactor_le_one hE hp x)

/-- Z₀ > 0. -/
theorem volume_pos (hE : E.Valid a) (hθ : ∀ p ∈ E.smallPrimes, 0 ≤ θ p) :
    0 < E.volume θ a := by
  have hpos : ∀ x ∈ Set.Ioi (0:ℝ),
      0 < E.spatial x*∏ p ∈ E.smallPrimes, E.smallFactor (θ p) (a p) p x := fun x hx =>
    mul_pos (spatial_pos E x) (prod_pos fun p hp =>
      zero_lt_one.trans_le (one_le_smallFactor hE hp (hθ p hp) hx))
  unfold EulerParams.volume
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => (hpos x hx).le)
    (integrableOn_volume hE hθ), Set.inter_eq_self_of_subset_right
    (s := Function.support _) (fun x hx => (hpos x hx).ne')]
  simp

/-- Z₀ depends only on the tilts and the caps of the small primes. -/
theorem volume_congr {θ' a' : ℕ → ℝ} (h : ∀ p ∈ E.smallPrimes, θ p = θ' p ∧ a p = a' p) :
    E.volume θ a = E.volume θ' a' := by
  unfold EulerParams.volume
  congr 1
  funext x
  rw [prod_congr rfl fun p hp => by rw [(h p hp).1, (h p hp).2]]

end LonelyRunner.Gain55.EulerProduct
