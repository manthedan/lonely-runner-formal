module

public import Gain55.Interfaces

@[expose] public section

/-!
The weighted graph bound (26), first inequality, and the selection (29).

Passing from unit weights to weights `w` in `[0,1]` loses the factor
`1 - w u * w v ≥ 0` on each ordered pair. Since `f ≤ 1`, the edge sum drops by at
most as much as the squared mass, whatever the sign of `f`. The penalty only
decreases. A maximizing subset then does at least as well as `V` itself.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The squared mass as a sum over ordered pairs. -/
theorem graphSelection_mass_sq (N : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    selMass N w S ^ 2 = (N^2)⁻¹ * ∑ u ∈ S, ∑ v ∈ S, w u * w v := by
  rw [selMass, mul_pow, inv_pow, sq (∑ u ∈ S, w u), sum_mul_sum]

/-- The edge sum lost on passing to the weights `w` is at most the lost squared
mass. No lower bound on `f` is needed. -/
theorem graphSelection_edge_loss {N : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {V : Finset ℕ}
    (hw : ∀ u ∈ V, w u ∈ Set.Icc (0:ℝ) 1) (hf : ∀ u ∈ V, ∀ v ∈ V, f u v ≤ 1) :
    selEdge N (fun _ => 1) f V - selEdge N w f V ≤
      selMass N (fun _ => 1) V ^ 2 - selMass N w V ^ 2 := by
  rw [graphSelection_mass_sq, graphSelection_mass_sq, selEdge, selEdge, ← mul_sub, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simp only [← sum_sub_distrib]
  refine sum_le_sum fun u hu => sum_le_sum fun v hv => ?_
  have hloss : 0 ≤ 1 - w u * w v :=
    sub_nonneg.mpr ((mul_le_of_le_one_right (hw u hu).1 (hw v hv).2).trans (hw u hu).2)
  linarith [mul_le_mul_of_nonneg_left (hf u hu v hv) hloss]

/-- Weights at most one do not increase a nonnegative penalty. -/
theorem graphSelection_penalty_le {N : ℝ} (hN : 0 < N) {w pen : ℕ → ℝ} {V : Finset ℕ}
    (hw : ∀ u ∈ V, w u ∈ Set.Icc (0:ℝ) 1) (hpen : ∀ u ∈ V, 0 ≤ pen u) :
    selPenalty N w pen V ≤ selPenalty N (fun _ => 1) pen V :=
  mul_le_mul_of_nonneg_left
    (sum_le_sum fun u hu => mul_le_mul_of_nonneg_right (hw u hu).2 (hpen u hu))
    (inv_pos.mpr hN).le

/-- The edge sum is at most the squared mass, again for `f` of any sign. -/
theorem graphSelection_edge_le {N : ℝ} {w : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {S : Finset ℕ}
    (hw : ∀ u ∈ S, 0 ≤ w u) (hf : ∀ u ∈ S, ∀ v ∈ S, f u v ≤ 1) :
    selEdge N w f S ≤ selMass N w S ^ 2 := by
  rw [graphSelection_mass_sq, selEdge]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact sum_le_sum fun u hu => sum_le_sum fun v hv =>
    mul_le_of_le_one_right (mul_nonneg (hw u hu) (hw v hv)) (hf u hu v hv)

/-- (26), first inequality, and (29). -/
theorem graph_selection : GraphTarget := by
  intro V N lam D b w pen f hN hw hpen hf hunit hb
  have h26 : selMass N w V ^ 2 - D ≤ selEdge N w f V - selPenalty N w pen V := by
    linarith [graphSelection_edge_loss (N := N) hw hf, graphSelection_penalty_le hN hw hpen]
  obtain ⟨S, hS, hmax⟩ := exists_selection N lam w pen f V
  have hbS : b ≤ selObjective N lam w pen f S := by
    refine le_trans ?_ (hmax V Subset.rfl)
    rw [selObjective]
    linarith
  have hwS : ∀ u ∈ S, 0 ≤ w u := fun u hu => (hw u (hS hu)).1
  have hedge : selEdge N w f S ≤ selMass N w S ^ 2 :=
    graphSelection_edge_le hwS fun u hu v hv => hf u (hS hu) v (hS hv)
  have hpenS : 0 ≤ selPenalty N w pen S :=
    mul_nonneg (inv_pos.mpr hN).le
      (sum_nonneg fun u hu => mul_nonneg (hwS u hu) (hpen u (hS hu)))
  refine ⟨h26, S, hS, hmax, hbS, ?_, ?_⟩
  · rw [selObjective] at hbS
    linarith
  · exact mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg hS fun u hu _ => (hw u hu).1) (inv_pos.mpr hN).le

end LonelyRunner.Gain55
