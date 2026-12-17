module

public import Gain55.Selection

@[expose] public section

/-! Section 6 profiles used in the selection bound (30). -/
noncomputable section
namespace LonelyRunner.Gain55

/-- The function B in the mixed-pairs estimate, with κ = 0.3734. -/
def selectionProfile (ell ρ x : ℝ) : ℝ :=
  max ((1 / 0.3734) * max 0 (0.30 * ell - (1.8 * ell + 0.80) / x))
    (if 2 ≤ x then 0.4 * max 0 (ell - ρ) else 0)

/-- The discount E. The finite set P and the values e are arbitrary, since
only the cutoff on the position is needed in (30). -/
def selectionDiscount (N x₀ ell ρ : ℝ) (P : Finset ℕ) (e : ℕ → ℝ) (u : ℕ) : ℝ :=
  if u/N ≤ x₀ then
    min (selectionProfile ell ρ (u/N)) (0.4 * ∑ p ∈ P with p ∣ u, e p)
  else 0

theorem selectionProfile_mono {ell ρ x₀ : ℝ} (he : 0 ≤ ell) (hx : 0 < x₀) :
    MonotoneOn (selectionProfile ell ρ) (Set.Ici x₀) := by
  intro x hx' y _ hxy
  have xpos : 0 < x := hx.trans_le hx'
  unfold selectionProfile
  apply max_le_max
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact max_le_max le_rfl (sub_le_sub_left
      (div_le_div_of_nonneg_left (by positivity) xpos hxy) _)
  · by_cases h : 2 ≤ x
    · simp [h, h.trans hxy]
    · simp only [h, ↓reduceIte]
      split
      · positivity
      · exact le_rfl

/-- Display (30) with the explicit B and E of Section 6. -/
theorem selection_cost_profile {N lam d₀ x₀ ell ρ : ℝ} {P : Finset ℕ}
    {w e : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {S V : Finset ℕ}
    (hN : 0 < N) (hx : 0 < x₀) (he : 0 ≤ ell) (hd : 0 ≤ d₀)
    (hden : 0 < lam + selectionProfile ell ρ x₀)
    (hw : ∀ u ∈ V, 0 ≤ w u) (hS : S ⊆ V)
    (hmax : ∀ U ⊆ V, selObjective N lam w
        (fun u => selectionProfile ell ρ (u/N) - selectionDiscount N x₀ ell ρ P e u) f U ≤
      selObjective N lam w
        (fun u => selectionProfile ell ρ (u/N) - selectionDiscount N x₀ ell ρ P e u) f S) :
    d₀/N * ∑ u ∈ S, w u * Real.posLog (u/N/x₀) ≤
      d₀/(lam + selectionProfile ell ρ x₀)/N^2 * ∑ u ∈ S, ∑ u' ∈ S,
        w u * w u' * f u u' * max (Real.posLog (u/N/x₀)) (Real.posLog (u'/N/x₀)) :=
  selection_cost_log hN hx hd hden hw (selectionProfile_mono he hx)
    (fun u _ hu => by simp [selectionDiscount, not_le.mpr hu]) hS hmax

end LonelyRunner.Gain55
