module

public import RankThree.RationalCRT

/-! Alternating sums against arbitrary multilinear Boolean polynomials.
A monomial with support U is the indicator that U is contained in the
selected positions. Its removal costs one deletion per variable. -/

public section
namespace RankThree
open Finset

variable {ι R : Type} [DecidableEq ι] [CommRing R]

theorem restrict_monomial (S U : Finset ι) (a : Finset ι → R) (n : ℕ)
    (h : ∀ T ⊆ S, n < T.card → ∑ I ∈ T.powerset, a I = 0)
    (hn : n + U.card < S.card) :
    ∑ I ∈ S.powerset, (if U ⊆ I then a I else 0) = 0 := by
  induction U using Finset.induction_on generalizing S with
  | empty => simpa using h S Subset.rfl (by simpa using hn)
  | @insert i U hi ih =>
    rw [card_insert_of_notMem hi] at hn
    have hs := ih S h (by omega)
    have ht := ih (S.erase i) (fun T hT => h T (hT.trans (erase_subset _ _)))
      (by
        by_cases hiS : i ∈ S
        · rw [card_erase_of_mem hiS]; omega
        · rw [erase_eq_of_notMem hiS]; omega)
    have hset : S.powerset.filter (fun I => i ∉ I) = (S.erase i).powerset := by
      ext I
      simp only [mem_filter, mem_powerset, subset_erase]
    have he := sum_filter_add_sum_filter_not S.powerset (fun I => i ∈ I)
      (fun I => if U ⊆ I then a I else 0)
    rw [hs, hset, ht, add_zero, sum_filter] at he
    simpa only [insert_subset_iff, ite_and] using he

/-- Boolean evaluation on I is the sum of coefficients over supports U ⊆ I. -/
theorem weighted_boolean_sum (S : Finset ι) (a b : Finset ι → R) (n k : ℕ)
    (h : ∀ T ⊆ S, n < T.card → ∑ I ∈ T.powerset, a I = 0)
    (hb : ∀ U ⊆ S, k < U.card → b U = 0)
    (hn : n + k < S.card) :
    ∑ I ∈ S.powerset, a I * (∑ U ∈ I.powerset, b U) = 0 := by
  have he (I : Finset ι) (hi : I ∈ S.powerset) :
      ∑ U ∈ I.powerset, b U = ∑ U ∈ S.powerset, (if U ⊆ I then b U else 0) := by
    rw [← sum_filter]
    congr 1
    ext U
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans (mem_powerset.mp hi), h⟩, And.right⟩
  rw [sum_congr rfl (fun I hi => congrArg (a I * ·) (he I hi))]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro U hU
  by_cases hu : U.card ≤ k
  · have ht := congrArg (· * b U) (restrict_monomial S U a n h (by omega))
    simpa only [sum_mul, ite_mul, mul_ite, zero_mul, mul_zero] using ht
  · simp [hb U (mem_powerset.mp hU) (lt_of_not_ge hu)]

end RankThree
