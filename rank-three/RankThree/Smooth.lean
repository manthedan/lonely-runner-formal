module

public import RankThree.SmoothPhases
public import RankThree.SmoothCorrelation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded partition on which translates of the difference count have
small total variation. Fourier estimates on a finite set of characters
control the entire sum by Cauchy–Schwarz. -/

public section
namespace RankThree
open Finset Smooth
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem translate_fourier (S : Finset G) (ψ : AddChar G ℂ) (u : G) :
    ∑ t, (smoothW S (t-u) : ℂ) * ψ t =
      ((‖∑ x ∈ S, ψ x‖ ^ 2 : ℝ) : ℂ) * ψ u := by
  rw [← weight_transform, sum_mul]
  symm
  apply Fintype.sum_equiv (Equiv.addRight u)
  intro t
  simp only [show Equiv.addRight u t = t + u from rfl, add_sub_cancel_right, AddChar.map_add_eq_mul, mul_assoc]

private theorem translated_difference (S : Finset G) (ψ : AddChar G ℂ) (u v : G) :
    ‖∑ t, ((smoothW S (t-u) - smoothW S (t-v) : ℝ) : ℂ) * ψ t‖ =
      ‖ψ u - ψ v‖ * ‖∑ x ∈ S, ψ x‖ ^ 2 := by
  simp only [Complex.ofReal_sub, sub_mul, sum_sub_distrib, translate_fourier]
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow, abs_norm, mul_comm]

private theorem l1_fourier (g : G → ℝ) :
    (∑ t, |g t|)^2 ≤ ∑ ψ : AddChar G ℂ, ‖∑ t, (g t : ℂ) * ψ t‖ ^ 2 := by
  rw [parseval]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  exact cauchy (fun t => |g t|)

private theorem partition_estimate (S : Finset G) (L : ℕ) (hL : 1 ≤ L) (u v : G)
    (h : ∀ ψ : AddChar G ℂ, (L : ℝ) * ‖ψ u - ψ v‖ * ‖∑ x ∈ S, ψ x‖ ≤ Fintype.card G) :
    (∑ t, |smoothW S (t-u) - smoothW S (t-v)|) ≤ (Fintype.card G : ℝ)^2 / L := by
  let N := (Fintype.card G : ℝ)
  let g (t) := smoothW S (t-u) - smoothW S (t-v)
  rw [le_div_iff₀ (by exact_mod_cast hL : (0:ℝ) < L)]
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [mul_comm, mul_pow]
  apply (mul_le_mul_of_nonneg_left (l1_fourier g) (sq_nonneg _)).trans
  calc
    _ ≤ N^2 * ∑ ψ : AddChar G ℂ, ‖∑ x ∈ S, ψ x‖ ^ 2 := by
      rw [mul_sum, mul_sum]
      apply sum_le_sum
      intro ψ _
      unfold g
      rw [translated_difference]
      calc
        _ = ((L:ℝ) * ‖ψ u - ψ v‖ * ‖∑ x ∈ S, ψ x‖)^2 * ‖∑ x ∈ S, ψ x‖^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (h ψ) 2) (sq_nonneg _)
    _ ≤ N^2 * N^2 := mul_le_mul_of_nonneg_left (mass_bound S) (sq_nonneg _)
    _ = _ := (sq (N^2)).symm

/-- Using a square grid for each large character gives an explicit number of colors. -/
theorem smooth_partition_explicit (L : ℕ) (hL : 1 ≤ L) :
    ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G),
      ∃ f : G → Fin (((4*L+1)^2) ^ (2*L)^2), ∀ u v, f u = f v →
        (∑ t, |smoothW S (t-u) - smoothW S (t-v)|) ≤ (Fintype.card G : ℝ)^2 / L := by
  intro G _ _ _ S
  obtain ⟨f, hf⟩ := phase_partition_explicit L hL S
  exact ⟨f, fun u v he => partition_estimate S L hL u v (hf u v he)⟩

/-- The number of colors is uniform over all finite abelian groups and all subsets. -/
theorem smooth_partition (L : ℕ) (hL : 1 ≤ L) :
    ∃ C : ℕ, ∀ {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G),
      ∃ f : G → Fin C, ∀ u v, f u = f v →
        (∑ t, |smoothW S (t-u) - smoothW S (t-v)|) ≤ (Fintype.card G : ℝ)^2 / L :=
  ⟨((4*L+1)^2) ^ (2*L)^2, smooth_partition_explicit L hL⟩

end RankThree
