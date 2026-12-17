module

public import Gain55.GraphSelection
public import Gain55.LogComparison

@[expose] public section

namespace LonelyRunner.Gain55

/-- A single selection satisfies (29), (30), and the last implication of (33).
The positive lower bound in (28) ensures its mass is nonzero. The counting
estimate remains a hypothesis and may depend on the selected subset. -/
theorem selected_bounds {V : Finset ℕ} {N lam D b β d : ℝ}
    {w pen L : ℕ → ℝ} {f : ℕ → ℕ → ℝ}
    (hN : 0 < N) (hb : 0 < b) (hd : 0 ≤ d) (hden : 0 < lam + β)
    (hw : ∀ u ∈ V, w u ∈ Set.Icc (0:ℝ) 1) (hp : ∀ u ∈ V, 0 ≤ pen u)
    (hf : ∀ u ∈ V, ∀ v ∈ V, f u v ≤ 1)
    (hL : ∀ u ∈ V, 0 ≤ L u) (hβ : ∀ u ∈ V, 0 < L u → β ≤ pen u)
    (hunit : selMass N (fun _ => 1) V ^ 2 - D ≤
      selEdge N (fun _ => 1) f V - selPenalty N (fun _ => 1) pen V)
    (hlower : selMass N w V ^ 2 - D - lam * selMass N w V ≥ b) :
    ∃ S ⊆ V, b ≤ selObjective N lam w pen f S ∧
      b ≤ selMass N w S ^ 2 - lam * selMass N w S ∧ selMass N w S ≤ selMass N w V ∧
      0 < selMass N w S ∧
      (d/N * ∑ u ∈ S, w u * L u ≤
        d/(lam+β)/N^2 * ∑ u ∈ S, ∑ v ∈ S, w u * w v * f u v * max (L u) (L v)) ∧
      ∀ (P : Finset ℕ) (h F : ℕ → ℝ) (Z : ℝ), 0 < Z → (∀ p ∈ P, 0 < F p) →
        (∑ u ∈ S, Real.exp (h u)) ≤ N * Z * ∏ p ∈ P, F p →
        selMass N (fun u => w u * h u) S ≤
          selMass N w S * Real.log (Z / selMass N w S) +
          selMass N w S * ∑ p ∈ P, Real.log (F p) := by
  obtain ⟨_, S, hS, hmax, hobj, hsq, hm⟩ :=
    graph_selection V N lam D b w pen f hN hw hp hf hunit hlower
  have hs : 0 < selMass N w S := by
    have hnonneg : 0 ≤ selMass N w S := mul_nonneg (inv_pos.mpr hN).le
      (Finset.sum_nonneg fun u hu => (hw u (hS hu)).1)
    refine hnonneg.lt_of_ne fun heq => ?_
    rw [← heq] at hsq
    linarith
  exact ⟨S, hS, hobj, hsq, hm, hs,
    selection_cost hN hd hden (fun u hu => (hw u hu).1) hL hβ hS hmax,
    fun P h F Z hZ hF => log_comparison S P w h F N Z hN hZ hs hF (fun u hu => hw u (hS hu))⟩

end LonelyRunner.Gain55
