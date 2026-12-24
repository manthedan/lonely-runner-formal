module

public import Mathlib.Dynamics.Ergodic.Action.Regular
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! # Branches: the displacement as the variable of integration (equation (2.2)) -/

@[expose] public section

namespace Paper2

open MeasureTheory Set ENNReal

/-- One period `[0,1)`. -/
abbrev I01 : Set ℝ := Ico 0 1

/-- The integral of a `1`-periodic function over one period does not depend on the period. -/
theorem lintegral_period {g : ℝ → ℝ≥0∞} (hg : Function.Periodic g 1) (a b : ℝ) :
    ∫⁻ x in Ico a (a + 1), g x = ∫⁻ x in Ico b (b + 1), g x := by
  rw [setLIntegral_congr Ico_ae_eq_Ioc, setLIntegral_congr Ico_ae_eq_Ioc]
  refine (isAddFundamentalDomain_Ioc one_pos a).setLIntegral_eq (isAddFundamentalDomain_Ioc one_pos b)
    g ?_
  rintro ⟨_, n, rfl⟩ x
  change g (n • (1 : ℝ) + x) = g x
  rw [add_comm]
  exact hg.zsmul n x

theorem lintegral_period_sub {g : ℝ → ℝ≥0∞} (hg : Function.Periodic g 1) (c : ℝ) :
    ∫⁻ x in I01, g (x - c) = ∫⁻ x in I01, g x := by
  have h := (measurePreserving_sub_right volume c).setLIntegral_comp_emb
    (MeasurableEquiv.subRight c).measurableEmbedding g (Ico 0 1)
  change ∫⁻ x in Ico 0 1, g (x - c) = _ at h
  rw [h, show (fun x : ℝ => x - c) '' Ico 0 1 = Ico (-c) (-c + 1) by
    rw [image_sub_const_Ico]; congr 1 <;> ring, lintegral_period hg (-c) 0, zero_add]

theorem fract_add_natCast_of_mem {x : ℝ} (hx : x ∈ I01) (n : ℕ) : Int.fract (x + n) = x := by
  rw [Int.fract_add_natCast, Int.fract_eq_self.2 hx]

theorem lintegral_Ico_nat (f : ℝ → ℝ≥0∞) (N : ℕ) :
    ∫⁻ y in Ico (0 : ℝ) N, f y = ∑ n ∈ Finset.range N, ∫⁻ x in I01, f (x + n) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← ih, Nat.cast_succ,
      ← Ico_union_Ico_eq_Ico (Nat.cast_nonneg N) (le_add_of_nonneg_right zero_le_one),
      lintegral_union measurableSet_Ico (Ico_disjoint_Ico_same)]
    congr 1
    have h := (measurePreserving_add_right volume (N : ℝ)).setLIntegral_comp_emb
      (MeasurableEquiv.addRight (N : ℝ)).measurableEmbedding f (Ico 0 1)
    change ∫⁻ x in Ico 0 1, f (x + N) = _ at h
    rw [h]; congr 2
    rw [image_add_const_Ico, zero_add, add_comm (1 : ℝ)]

/-- Equation (2.2): the times `t` in one period are split into the `|d|` branches
`x ↦ (x + n - c) / d` on which the displacement `c + d t` equals `x` modulo one. -/
theorem branch_formula {d : ℤ} (hd : d ≠ 0) (c : ℝ) {Ψ : ℝ → ℝ≥0∞} (hΨ : Function.Periodic Ψ 1) :
    ∫⁻ t in I01, Ψ t = ∑ n ∈ Finset.range d.natAbs,
      ∫⁻ x in I01, ENNReal.ofReal |(d : ℝ)|⁻¹ * Ψ ((x + n - c) / d) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hN : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← lintegral_Ico_nat (fun y => ENNReal.ofReal |(d : ℝ)|⁻¹ * Ψ ((y - c) / d))]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ico (0 : ℝ) d.natAbs)
    (f := fun y => (y - c) / d) (f' := fun _ => (d : ℝ)⁻¹) measurableSet_Ico
    (fun x _ => by
      simpa [div_eq_mul_inv] using (((hasDerivAt_id x).sub_const c).div_const (d : ℝ)).hasDerivWithinAt)
    (fun x _ y _ hxy => by
      simp only at hxy
      rw [div_left_inj₀ hd'] at hxy; linarith) Ψ
  simp only [abs_inv] at h
  rw [← h]
  rcases lt_or_gt_of_ne hd' with hneg | hpos
  · have : (fun y => (y - c) / (d : ℝ)) '' Ico (0 : ℝ) d.natAbs = Ioc (-c / d - 1) (-c / d - 1 + 1) := by
      rw [hN, abs_of_neg hneg]
      ext t
      simp only [mem_image, mem_Ico, mem_Ioc]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        have e1 : (y - c) / (d : ℝ) = y / d + -c / d := by ring
        have e2 : y / (d : ℝ) ≤ 0 := div_nonpos_of_nonneg_of_nonpos h1 hneg.le
        have e3 : -1 < y / (d : ℝ) := by rw [lt_div_iff_of_neg hneg]; linarith
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨t * d + c, ⟨?_, ?_⟩, by field_simp; ring⟩
        · have : t * d ≥ (-c / d) * d := mul_le_mul_of_nonpos_right (by linarith) hneg.le
          rw [div_mul_cancel₀ _ hd'] at this; linarith
        · have : t * d < (-c / d - 1) * d := mul_lt_mul_of_neg_right h1 hneg
          rw [sub_mul, div_mul_cancel₀ _ hd'] at this; linarith
    rw [this, ← setLIntegral_congr Ico_ae_eq_Ioc, lintegral_period hΨ _ 0, zero_add]
  · have : (fun y => (y - c) / (d : ℝ)) '' Ico (0 : ℝ) d.natAbs = Ico (-c / d) (-c / d + 1) := by
      rw [hN, abs_of_pos hpos]
      ext t
      simp only [mem_image, mem_Ico]
      constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
        have e1 : (y - c) / (d : ℝ) = y / d + -c / d := by ring
        have e2 : 0 ≤ y / (d : ℝ) := div_nonneg h1 hpos.le
        have e3 : y / (d : ℝ) < 1 := by rwa [div_lt_one hpos]
        constructor <;> linarith
      · rintro ⟨h1, h2⟩
        refine ⟨t * d + c, ⟨?_, ?_⟩, by field_simp; ring⟩
        · have : (-c / d) * d ≤ t * d := mul_le_mul_of_nonneg_right h1 hpos.le
          rw [div_mul_cancel₀ _ hd'] at this; linarith
        · have : t * d < (-c / d + 1) * d := mul_lt_mul_of_pos_right h2 hpos
          rw [add_mul, div_mul_cancel₀ _ hd'] at this; linarith
    rw [this, lintegral_period hΨ _ 0, zero_add]

/-- The measure of the origins `z` whose backward distance to a point `c` lies in `[a, y)`. -/
theorem lintegral_arc {a y : ℝ} (ha : 0 ≤ a) (hy : y ≤ 1) (c : ℝ) :
    ∫⁻ z in I01, (if a ≤ Int.fract (z - c) ∧ Int.fract (z - c) < y then 1 else 0 : ℝ≥0∞)
      = ENNReal.ofReal (y - a) := by
  have hper : Function.Periodic
      (fun x : ℝ => (if a ≤ Int.fract x ∧ Int.fract x < y then 1 else 0 : ℝ≥0∞)) 1 := by
    intro x; simp only [Int.fract_add_one]
  rw [lintegral_period_sub hper c]
  have h1 : ∫⁻ x in I01, (if a ≤ Int.fract x ∧ Int.fract x < y then 1 else 0 : ℝ≥0∞)
      = ∫⁻ x in I01, (Ico a y).indicator 1 x := by
    refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [Int.fract_eq_self.2 hx, indicator, mem_Ico, Pi.one_apply]
  rw [h1, lintegral_indicator_one measurableSet_Ico, Measure.restrict_apply measurableSet_Ico,
    inter_eq_left.2 (Ico_subset_Ico ha hy), Real.volume_Ico]

end Paper2
