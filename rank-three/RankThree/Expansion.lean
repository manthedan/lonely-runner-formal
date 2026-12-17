module

public import RankThree.ExpansionFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Expansion from a bound on the number of terms on each affine hyperplane. -/

public section
namespace RankThree
open Finset
variable {p : ℕ} [Fact p.Prime] {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

namespace Expansion

private noncomputable def mass (Y : Finset G) (ψ : AddChar G ℂ) : ℝ :=
  ‖∑ y ∈ Y, ψ y‖ ^ 2

private theorem stay_count (Y : Finset G) (t : G) :
    ∑ ψ : AddChar G ℂ, mass Y ψ * (ψ t).re =
      ((Y.filter fun y => y + t ∈ Y).card : ℝ) * Fintype.card G := by
  simp only [mass, correlation Y (fun x => x)]
  rw [sum_comm]
  have h (y : G) : (∑ ψ : AddChar G ℂ, ∑ z ∈ Y, (ψ (y + t - z)).re) =
      if y + t ∈ Y then (Fintype.card G : ℝ) else 0 := by
    rw [sum_comm]
    simp_rw [← Complex.re_sum, AddChar.sum_apply_eq_ite, sub_eq_zero]
    rw [sum_ite_eq]
    split <;> simp
  simp_rw [h, ← sum_filter, sum_const, nsmul_eq_mul]

private theorem mass_sum (Y : Finset G) :
    ∑ ψ : AddChar G ℂ, mass Y ψ = (Y.card : ℝ) * Fintype.card G := by
  simpa using stay_count Y 0

variable [Module (ZMod p) G]

private theorem stay_bound (s : Finset ι) (a : ι → G) (r : ℕ) (hrp : r ≤ p)
    (hf : ∀ f : G →ₗ[ZMod p] ZMod p, f ≠ 0 → ∀ b,
      (s.filter fun i => f (a i) = b).card * (16 * p) ≤ s.card * r)
    (Y : Finset G) :
    4 * (∑ j ∈ range r, ∑ i ∈ s,
      ((Y.filter fun y => y + j • a i ∈ Y).card : ℝ) * Fintype.card G) ≤
      (r : ℝ) * s.card * (Y.card * (Fintype.card G : ℝ) + 3 * (Y.card : ℝ)^2) := by
  classical
  have h (ψ : AddChar G ℂ) :
      4 * (∑ j ∈ range r, ∑ i ∈ s, mass Y ψ * (ψ (j • a i)).re) ≤
      (r : ℝ) * s.card * (mass Y ψ + if ψ = 0 then 3 * (Y.card : ℝ)^2 else 0) := by
    by_cases hψ : ψ = 0
    · subst ψ
      simp [mass]
      exact le_of_eq (by ring)
    · simp only [ite_eq_right hψ, add_zero, ← mul_sum]
      have h0 : 0 ≤ mass Y ψ := sq_nonneg _
      linarith only [mul_le_mul_of_nonneg_left (spectral_bound s a r hrp hf ψ hψ) h0]
  have hh := sum_le_sum (s := univ) fun ψ _ => h ψ
  simp only [← mul_sum, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, mass_sum] at hh
  simp_rw [← stay_count]
  refine le_trans (le_of_eq ?_) hh
  congr 1
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun _ _ => sum_comm

end Expansion

/-- Some multiple of one of the available vectors moves at least an eighth of
the points of a set of density at most one half outside the set. -/
theorem expansion [Module (ZMod p) G] (s : Finset ι) (a : ι → G) (r : ℕ) (hr : 1 ≤ r)
    (hrp : r ≤ p) (hs : s.Nonempty)
    (hf : ∀ f : G →ₗ[ZMod p] ZMod p, f ≠ 0 → ∀ b,
      (s.filter fun i => f (a i) = b).card * (16 * p) ≤ s.card * r)
    (Y : Finset G) (hY : 2 * Y.card ≤ Fintype.card G) :
    ∃ i ∈ s, ∃ j : ℕ, j < r ∧ Y.card ≤ 8 * (Y.filter fun y => y + j • a i ∉ Y).card := by
  by_contra! h
  have h0 : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h1 : 2 * (Y.card : ℝ) ≤ Fintype.card G := by exact_mod_cast hY
  have h2 (j : ℕ) (hj : j ∈ range r) (i : ι) (hi : i ∈ s) :
      (Y.card : ℝ) * Fintype.card G + 3 * (Y.card : ℝ)^2 <
      4 * (((Y.filter fun y => y + j • a i ∈ Y).card : ℝ) * Fintype.card G) := by
    have hc := card_filter_add_card_filter_not (s := Y) (fun y => y + j • a i ∈ Y)
    have hab := h i hi j (mem_range.mp hj)
    have ha : 3 * (Y.card : ℝ) <
        4 * ((Y.filter fun y => y + j • a i ∈ Y).card : ℝ) := by
      exact_mod_cast (show 3 * Y.card < 4 * (Y.filter fun y => y + j • a i ∈ Y).card by omega)
    linarith only [mul_lt_mul_of_pos_right ha h0, mul_le_mul_of_nonneg_left h1
      (Nat.cast_nonneg Y.card : (0 : ℝ) ≤ _), sq_nonneg (Y.card : ℝ)]
  have hh := sum_lt_sum_of_nonempty (show (range r).Nonempty from ⟨0, mem_range.mpr hr⟩)
    fun j hj => sum_lt_sum_of_nonempty hs (h2 j hj)
  simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hh
  rw [← mul_assoc] at hh
  exact (not_lt_of_ge (Expansion.stay_bound s a r hrp hf Y)) hh

end RankThree
