module

public import CoprimeThirds.Types

/-! # Uniform subpower bound for the divisor function

For each natural exponent k the ratio τ(n)^k / n is bounded. The factors
at primes at least 2^k cost nothing. At each smaller prime the exponential
growth of the prime powers absorbs the polynomial in the exponent.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower

open Finset Filter

private lemma polynomial_bound (k : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ a : ℕ, (a+1)^k ≤ B * 2^a := by
  obtain ⟨m,hm⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
  refine ⟨m^k+2,by omega,fun a => ?_⟩
  rcases le_total m (a+1) with h|h
  · have hv : ((a+1:ℕ):ℝ)^k / 2^(a+1) < 1 := hm _ h
    have hu : (a+1)^k ≤ 2^(a+1) := by
      rw [div_lt_iff₀ (by positivity),one_mul] at hv
      exact_mod_cast hv.le
    rw [pow_succ'] at hu
    exact hu.trans (Nat.mul_le_mul_right _ (by omega))
  · exact (Nat.pow_le_pow_left h k).trans ((show m^k ≤ m^k+2 by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity)))

theorem divisor_power_bound (k : ℕ) (hk : k ≠ 0) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, (#n.divisors)^k ≤ C*n := by
  obtain ⟨B,hB,h⟩ := polynomial_bound k
  refine ⟨B^(2^k),one_le_pow₀ hB,fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [hk]
  have hpr (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p + 1)^k ≤ (if p < 2^k then B else 1) * p^n.factorization p := by
    split
    · exact (h _).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _))
    · rename_i hbig
      rw [one_mul]
      apply (Nat.pow_le_pow_left (show n.factorization p + 1 ≤ 2^n.factorization p
        from Nat.lt_two_pow_self) k).trans
      rw [← pow_mul,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (le_of_not_gt hbig) _
  have hc : #(n.primeFactors.filter (· < 2^k)) ≤ 2^k :=
    (card_le_card (show n.primeFactors.filter (· < 2^k) ⊆ range (2^k) from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  rw [Nat.card_divisors hn,← prod_pow]
  apply (prod_le_prod hpr).trans
  rw [prod_mul_distrib,← prod_filter,prod_const,← Nat.prod_primeFactors_pow_factorization hn]
  exact Nat.mul_le_mul_right n (Nat.pow_le_pow_right hB hc)

/-- A common majorant for all divisor counts through n. -/
def maxDivisors (n : ℕ) := (range (n+1)).sup fun m => #m.divisors

lemma le_maxDivisors {m n : ℕ} (hm : m ≤ n) : #m.divisors ≤ maxDivisors n :=
  le_sup (f := fun m : ℕ => #m.divisors) (mem_range.mpr (Nat.lt_succ_of_le hm))

lemma one_le_maxDivisors {n : ℕ} (hn : 1 ≤ n) : 1 ≤ maxDivisors n := by
  simpa using le_maxDivisors hn

theorem maxDivisors_power (k : ℕ) (hk : k ≠ 0) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, (maxDivisors n)^k ≤ C*n := by
  obtain ⟨C,hC,h⟩ := divisor_power_bound k hk
  refine ⟨C,hC,fun n => ?_⟩
  obtain ⟨m,hm,he⟩ := exists_mem_eq_sup (s := range (n+1))
    (show (range (n+1)).Nonempty from ⟨0,mem_range.mpr (by omega)⟩)
    (fun m => #m.divisors)
  rw [maxDivisors,he]
  exact (h _).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (mem_range.mp hm)))

end CoprimeThirds.CoverLower
