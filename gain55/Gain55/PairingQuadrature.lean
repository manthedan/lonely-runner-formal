module

public import Gain55.PairingCharge
public import Gain55.Quadrature

@[expose] public section

/-! Apply the full-grid estimate (37) to the rows in (4). -/
open MeasureTheory
namespace LonelyRunner.Gain55

variable {F : ℝ → ℝ} {α r x y : ℝ}

theorem QuadProfile.pairing (h : QuadProfile F α) (ha : 0 < α) : PairingProfile F α :=
  ⟨h.mono, h.pl.choose_spec.1, h.zero, h.top, ha⟩

theorem pairingR_error (hF : QuadProfile F α) (hr : 0 < r) (hr' : r ≤ 2)
    (hx : 0 < x) (hy : 0 < y) :
    |pairingR F α r x y - (2*x*y)⁻¹ * ∫ z, pairingH F α r x y z| ≤
      (quadVar F + α/r) / (4*x*y) := by
  simpa only [quadSample, one_mul, quadRow, pairingH, pairingR, div_eq_inv_mul]
    using quad_error_row hF hr hr' hx hy QuadGrid.full

theorem pairingRPlus_error (hF : QuadProfile F α) (hx : 0 < x) (hxy : x ≤ y) :
    |pairingRPlus F y x - (2*y*x)⁻¹ * ∫ z, pairingHPlus F y x z| ≤
      quadVar F / (4*y*x) := by
  simpa only [quadSample, one_mul, quadPlusRow, pairingHPlus, pairingRPlus, div_eq_inv_mul]
    using quad_error_plus hF hx hxy QuadGrid.full

/-- The ordinary test for a speed in an almost cover, with every sampled row
replaced by its integral and a certified error. The transported error (4a)
remains a separate term. -/
theorem Almost.pairing_integral_bound {V : Finset ℕ} {v : ℕ} {n : ℝ}
    (H : Almost n V) (hv : v ∈ V) (hF : QuadProfile F α) (ha : 0 < α) :
    α/n ≤ α * row n V v +
      (∑ w ∈ V.erase v,
        let X := pairingX n v w
        let Y := pairingY n v w
        (2*X*Y)⁻¹ * (∫ z, pairingH F α 1 X Y z) + (quadVar F + α)/(4*X*Y))/n^2 +
      (pairingError n V v (pairingInv F α) α 1 1 (pairingPaid n V v) +
       pairingError n V v (pairingInv F α) α 1 (-1) (pairingPaid n V v))/2 := by
  refine (H.pairing_row_bound hv (hF.pairing ha)).trans
    (add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun w hw => ?_) (sq_nonneg _))) le_rfl)
  obtain ⟨hx, hy⟩ := pairing_xy_pos H.nz (H.pos v hv) (H.pos w (Finset.mem_of_mem_erase hw))
  have h := (abs_le.mp (pairingR_error hF one_pos one_le_two hx hy)).2
  rw [div_one] at h
  exact sub_le_iff_le_add'.mp h

end LonelyRunner.Gain55
