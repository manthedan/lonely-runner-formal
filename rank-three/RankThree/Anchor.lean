module

public import RankThree.SmoothFourier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! If two translates of a difference count are close, their phases
are close after subtracting a character correlated with the anchor. -/
public section
namespace RankThree
open Finset
open scoped ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem anchor_error (S : Finset G) (φ P : G → ℂ) (u : G) (z : ℂ)
    (ψ : AddChar G ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ a ∈ S, ∀ b ∈ S, ‖φ a * conj (φ b) * z - P (a-b+u)‖ ≤ ε) :
    ‖((‖∑ x ∈ S, φ x * ψ x‖ ^ 2 : ℝ) : ℂ) * (z * ψ u) -
      ∑ t, (smoothW S (t-u) : ℂ) * (P t * ψ t)‖ ≤ (Fintype.card G : ℝ)^2 * ε := by
  have hw : ∑ t, (smoothW S (t-u) : ℂ) * (P t * ψ t) =
      ∑ a ∈ S, ∑ b ∈ S, P (a-b+u) * ψ (a-b+u) := by
    have hs := sum_fiberwise' (S ×ˢ S) (fun x => x.1-x.2+u) (fun t => P t * ψ t)
    simpa only [smoothW, sum_product, sum_const, nsmul_eq_mul, eq_sub_iff_add_eq,
      Complex.ofReal_natCast] using hs
  rw [Smooth.expand, hw, sum_mul, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hN : (S.card : ℝ) ≤ Fintype.card G := by exact_mod_cast card_le_univ S
  calc
    _ ≤ ∑ _a ∈ S, ∑ _b ∈ S, ε := by
      apply sum_le_sum
      intro a ha
      rw [sum_mul, ← sum_sub_distrib]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro b hb
      rw [show φ a * conj (φ b) * ψ (a-b) * (z * ψ u) - P (a-b+u) * ψ (a-b+u) =
          (φ a * conj (φ b) * z - P (a-b+u)) * ψ (a-b+u) by
            rw [AddChar.map_add_eq_mul]; ring, norm_mul, ψ.norm_apply, mul_one]
      exact h a ha b hb
    _ ≤ _ := by
      simp only [sum_const, nsmul_eq_mul, sq, ← mul_assoc]
      gcongr

theorem anchor_compare (S : Finset G) (φ : G → ℂ) (hn : ∀ x, ‖φ x‖ = 1)
    (u v : G) (z w : ℂ) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (ψ : AddChar G ℂ) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a-b+u=c-d+v →
      ‖φ a * conj (φ b) * z - φ c * conj (φ d) * w‖ ≤ ε)
    (hself : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a-b=c-d →
      ‖φ a * conj (φ b) - φ c * conj (φ d)‖ ≤ ε)
    (hnear : (∑ t, |smoothW S (t-u) - smoothW S (t-v)|) ≤ (Fintype.card G : ℝ)^2 * ε) :
    ‖∑ x ∈ S, φ x * ψ x‖ ^ 2 * ‖z * ψ u - w * ψ v‖ ≤
      3 * (Fintype.card G : ℝ)^2 * ε := by
  have ex (t : G) : ∃ r : ℂ, ‖r‖ = 1 ∧
      (∀ a ∈ S, ∀ b ∈ S, a-b+u=t → ‖φ a * conj (φ b) * z - r‖ ≤ ε) ∧
      (∀ a ∈ S, ∀ b ∈ S, a-b+v=t → ‖φ a * conj (φ b) * w - r‖ ≤ ε) := by
    by_cases h1 : ∃ a ∈ S, ∃ b ∈ S, a-b+u=t
    · obtain ⟨a,ha,b,hb,rfl⟩ := h1
      refine ⟨φ a * conj (φ b) * z, by simp [hn, hz], ?_, ?_⟩
      · intro c hc d hd hh
        rw [← sub_mul, norm_mul, hz, mul_one]
        exact hself c hc d hd a ha b hb (add_right_cancel hh)
      intro c hc d hd hh
      rw [norm_sub_rev]
      exact h a ha b hb c hc d hd hh.symm
    by_cases h2 : ∃ a ∈ S, ∃ b ∈ S, a-b+v=t
    · obtain ⟨a,ha,b,hb,rfl⟩ := h2
      refine ⟨φ a * conj (φ b) * w, by simp [hn, hw], ?_, ?_⟩
      · exact fun c hc d hd hh => (h1 ⟨c,hc,d,hd,hh⟩).elim
      intro c hc d hd hh
      rw [← sub_mul, norm_mul, hw, mul_one]
      exact hself c hc d hd a ha b hb (add_right_cancel hh)
    exact ⟨1,norm_one,fun a ha b hb hh => (h1 ⟨a,ha,b,hb,hh⟩).elim,
      fun a ha b hb hh => (h2 ⟨a,ha,b,hb,hh⟩).elim⟩
  choose P hP h1 h2 using ex
  let A (u : G) := ∑ t, (smoothW S (t-u) : ℂ) * (P t * ψ t)
  have hA : ‖A u - A v‖ ≤ (Fintype.card G : ℝ)^2 * ε := by
    unfold A
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    simp only [← sub_mul, ← Complex.ofReal_sub, norm_mul, hP, ψ.norm_apply, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact hnear
  let R := ((‖∑ x ∈ S, φ x * ψ x‖ ^ 2 : ℝ) : ℂ)
  have hR : ‖R‖ = ‖∑ x ∈ S, φ x * ψ x‖ ^ 2 := by simp [R]
  rw [← hR, ← norm_mul, mul_sub]
  have hu := anchor_error S φ P u z ψ he (fun a ha b hb => h1 _ a ha b hb rfl)
  have hv := anchor_error S φ P v w ψ he (fun a ha b hb => h2 _ a ha b hb rfl)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (A u) _).trans
  rw [norm_sub_rev _ (A v)] at hv
  apply (add_le_add hu ((norm_sub_le_norm_sub_add_norm_sub _ (A v) _).trans
    (add_le_add hA hv))).trans
  apply le_of_eq
  ring

end RankThree
