module

public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic.Ring

/-! Orthogonality and the Fourier transform of the weighted pair count.
All Fourier sums are unnormalized. -/

@[expose] public section
namespace RankThree
open Finset
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The number of ordered pairs in S of difference t. -/
noncomputable def smoothW (S : Finset G) (t : G) : ℝ :=
  ((S ×ˢ S).filter fun ab => ab.1 - ab.2 = t).card

namespace Smooth

/-- The weighted difference counts of a function on S. -/
noncomputable def pairs (S : Finset G) (φ : G → ℂ) (t : G) : ℂ :=
  ∑ ab ∈ S ×ˢ S with ab.1 - ab.2 = t, φ ab.1 * conj (φ ab.2)

omit [DecidableEq G] in
theorem expand (S : Finset G) (φ : G → ℂ) (ψ : AddChar G ℂ) :
    ((‖∑ x ∈ S, φ x * ψ x‖ ^ 2 : ℝ) : ℂ) =
      ∑ x ∈ S, ∑ y ∈ S, φ x * conj (φ y) * ψ (x-y) := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  rw [map_mul, AddChar.map_sub_eq_div, div_eq_mul_inv, AddChar.inv_apply_eq_conj]
  ring

theorem parseval (S : Finset G) (φ : G → ℂ) :
    ∑ ψ : AddChar G ℂ, ‖∑ x ∈ S, φ x * ψ x‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ x ∈ S, ‖φ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_natCast, mul_sum]
  simp_rw [expand]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite, sub_eq_zero, mul_ite, mul_zero]
  rw [sum_ite_eq, ite_eq_left hx, Complex.mul_conj, Complex.sq_norm, mul_comm]

theorem pairs_transform (S : Finset G) (φ : G → ℂ) (ψ : AddChar G ℂ) :
    ∑ t, pairs S φ t * ψ t = ((‖∑ x ∈ S, φ x * ψ x‖ ^ 2 : ℝ) : ℂ) := by
  rw [expand, ← sum_product' S S, ← sum_fiberwise (S ×ˢ S) (fun ab => ab.1 - ab.2)]
  refine sum_congr rfl fun t _ => ?_
  unfold pairs
  rw [sum_mul]
  exact sum_congr rfl fun ab hab => by rw [(mem_filter.mp hab).2]

theorem weight_transform (S : Finset G) (ψ : AddChar G ℂ) :
    ∑ t, (smoothW S t : ℂ) * ψ t = ((‖∑ x ∈ S, ψ x‖ ^ 2 : ℝ) : ℂ) := by
  simpa [smoothW, pairs] using pairs_transform S (fun _ => 1) ψ

theorem weight_sum (S : Finset G) : ∑ t, smoothW S t = (S.card : ℝ)^2 := by
  apply Complex.ofReal_injective
  simpa using weight_transform S 0

theorem mass_sum (S : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖∑ x ∈ S, ψ x‖ ^ 2 = (Fintype.card G : ℝ) * S.card := by
  simpa using parseval S (fun _ => 1)

omit [DecidableEq G] [AddCommGroup G] in
theorem cauchy (f : G → ℝ) :
    (∑ t, f t)^2 ≤ (Fintype.card G : ℝ) * ∑ t, (f t)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1 : ℝ)) f

end Smooth
end RankThree
