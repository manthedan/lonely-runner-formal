module

public import Gain55.WeightedDivisibility
public import Gain55.SmallPrime

@[expose] public section

/-! The summed small-prime contribution to (32), using the Section 6 discount. -/
open Finset
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

/-- Sum the discount over the selected set, reversing the order of summation.
This accounts for low-speed mass only on multiples of each prime. -/
theorem discount_mass_le {S P : Finset ℕ} {w e : ℕ → ℝ} {N : ℝ}
    (hN : 0 < N) (hw : ∀ u ∈ S, 0 ≤ w u) (he : ∀ p ∈ P, 0 ≤ e p)
    (x₀ ell ρ : ℝ) :
    selPenalty N w (selectionDiscount N x₀ ell ρ P e) S ≤
      ∑ p ∈ P, 0.4 * selMass N w (mult p S) * e p := by
  have hu (u : ℕ) (h : u ∈ S) :
      w u * selectionDiscount N x₀ ell ρ P e u ≤
        ∑ p ∈ P, if p ∣ u then w u * (0.4 * e p) else 0 := by
    rw [← sum_filter, ← mul_sum, ← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw u h)
    unfold selectionDiscount
    split
    · exact min_le_right _ _
    · exact mul_nonneg (by norm_num) (sum_nonneg fun p hp => he p (mem_filter.mp hp).1)
  unfold selPenalty
  refine (mul_le_mul_of_nonneg_left (sum_le_sum hu) (inv_pos.mpr hN).le).trans ?_
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro p _
  rw [← sum_filter, ← sum_mul]
  unfold selMass mult
  apply le_of_eq
  ring

/-- Finite small-prime part of (32), once the caps have been transferred.
C p u denotes the full price of the p-part of u. -/
theorem small_prime_total {S P : Finset ℕ} {w e A a θ : ℕ → ℝ} {C : ℕ → ℕ → ℝ}
    {N T : ℝ} (hN : 0 < N) (hT : 0 ≤ T) (hw : ∀ u ∈ S, 0 ≤ w u)
    (he : ∀ p ∈ P, 0 ≤ e p) (hA : ∀ p ∈ P, T/2 ≤ A p)
    (hC : ∀ p ∈ P, ∀ u ∈ mult p S, A p ≤ C p u)
    (hcap : ∀ p ∈ P, selMass N w (mult p S) + e p ≤ a p) (x₀ ell ρ : ℝ) :
    (∑ p ∈ P, selEdge N w (fun u v => min (C p u) (C p v)) (mult p S)) +
      T * selPenalty N w (selectionDiscount N x₀ ell ρ P e) S ≤
    ∑ p ∈ P, (selMass N (fun u => w u * (θ p + a p * (C p u - A p))) (mult p S) +
      max 0 (A p * (a p)^2 - θ p * a p)) := by
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (discount_mass_le hN hw he x₀ ell ρ) hT)).trans ?_
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [show T * (0.4 * selMass N w (mult p S) * e p) =
      0.4 * T * selMass N w (mult p S) * e p by ring]
  exact small_prime _ _ _ _ _ _ _ _ _ hN hT (hA p hp) (he p hp)
    (fun u hu => hw u (mem_filter.mp hu).1) (hC p hp) (hcap p hp)

end LonelyRunner.Gain55
