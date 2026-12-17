module

public import Gain55.Interfaces

@[expose] public section

/-!
The finite final step of display (33). Put `s = selMass N w S` and
`K = Z / s * ∏ V_p`. The tangent bound `1 + x ≤ exp x` at `x = h u - log K` gives
`w u * (h u - log K) ≤ exp (h u) / K - w u`, as `0 ≤ w u ≤ 1`. Sum over `S` and use
the counting estimate: the right side is at most `N * s - N * s = 0`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The pointwise tangent bound, with the weight dropped from the exponential. -/
theorem logComparison_pointwise {w h K : ℝ} (hK : 0 < K) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    w * h ≤ w * Real.log K + (Real.exp h / K - w) := by
  have ht := Real.add_one_le_exp (h - Real.log K)
  rw [Real.exp_sub, Real.exp_log hK] at ht
  have h1 := mul_le_mul_of_nonneg_left ht hw.1
  have h2 := mul_le_of_le_one_left (div_pos (Real.exp_pos h) hK).le hw.2
  linarith

/-- The finite weighted log inequality of (33), from the counting estimate on `S`. -/
theorem log_comparison : LogTarget := by
  intro S P w h V N Z hN hZ hs hV hw hcount
  have hprod : 0 < ∏ p ∈ P, V p := prod_pos hV
  have hsum : ∑ u ∈ S, w u = N * selMass N w S := by
    rw [selMass, mul_inv_cancel_left₀ hN.ne']
  set s := selMass N w S with hsdef
  have hK : 0 < Z / s * ∏ p ∈ P, V p := mul_pos (div_pos hZ hs) hprod
  have hlog : Real.log (Z / s * ∏ p ∈ P, V p) =
      Real.log (Z / s) + ∑ p ∈ P, Real.log (V p) := by
    rw [Real.log_mul (div_pos hZ hs).ne' hprod.ne', Real.log_prod fun p hp => (hV p hp).ne']
  have hexp : (∑ u ∈ S, Real.exp (h u)) / (Z / s * ∏ p ∈ P, V p) ≤ N * s := by
    rw [div_le_iff₀ hK]
    refine hcount.trans (le_of_eq ?_)
    field_simp
  have key := sum_le_sum fun u hu => logComparison_pointwise (h := h u) hK (hw u hu)
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← sum_div, hsum] at key
  calc selMass N (fun u => w u * h u) S
      ≤ N⁻¹ * (N * s * Real.log (Z / s * ∏ p ∈ P, V p)) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hN).le
    _ = s * Real.log (Z / s) + s * ∑ p ∈ P, Real.log (V p) := by
        rw [mul_assoc, inv_mul_cancel_left₀ hN.ne', hlog, mul_add]

end LonelyRunner.Gain55
