module

public import Gain55.Interfaces
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

open Finset
namespace LonelyRunner.Gain55

/-- Split the logarithm of a positive natural number by its prime divisors. -/
theorem pair_log_sum {g : ℕ} (hg : g ≠ 0) :
    Real.log g = ∑ p ∈ g.primeFactors, (g.factorization p : ℝ) * Real.log p := by
  have eq : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) ^ g.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hg
  have hpos : ∀ p ∈ g.primeFactors, (p : ℝ) ^ g.factorization p ≠ 0 := by
    intro p hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero)
  rw [eq, Real.log_prod hpos]
  simp only [Real.log_pow]

/-- In (31) two distinct prime divisors suffice to pay the two half-costs.
A single prime divisor instead uses the position-sensitive hypothesis. -/
theorem pair_cost : PairTarget := by
  intro g P c T b γ z hg hP hb hc hz hcost hsingle
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hP (fun p hp _ => hc p hp))
  have hg0 : g ≠ 0 := by omega
  by_cases one : g.primeFactors.card = 1
  · obtain ⟨p, hp⟩ := card_eq_one.mp one
    rw [hp, sum_singleton]
    exact hsingle p hp
  have nz : g.primeFactors.card ≠ 0 := by
    intro hempty
    have h := Nat.prod_primeFactors_pow_factorization hg0
    rw [card_eq_zero.mp hempty, prod_empty] at h
    omega
  have two : (2 : ℝ) ≤ g.primeFactors.card := by
    exact_mod_cast (show 2 ≤ g.primeFactors.card by omega)
  apply hz.trans
  apply max_le
  · by_cases ht : 0 ≤ T
    · have h := sum_le_sum (s := g.primeFactors) fun p hp => (hcost p hp).1
      rw [sum_const, nsmul_eq_mul] at h
      exact le_trans (by nlinarith) h
    · exact (le_of_not_ge ht).trans (sum_nonneg fun p hp => hc p (hP hp))
  · have h := sum_le_sum (s := g.primeFactors) fun p hp => (hcost p hp).2
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h
    rw [pair_log_sum hg0, mul_sum]
    simp only [← mul_assoc]
    exact le_trans (by nlinarith) h

end LonelyRunner.Gain55
