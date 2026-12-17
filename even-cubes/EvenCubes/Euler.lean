module

public import EvenCubes.Reciprocal

/-! # Mean of the inverse coprime proportion

The average is an Euler product. We bound the product over primes from
seven on using a geometric series estimate for their total contribution.
-/

@[expose] public section
namespace EvenCubes.Reciprocal
open Finset Eligible Tail

variable {M L d : ℕ}

def inverseWeight (P : Finset ℕ) (x : ℕ) : ℚ :=
  ∏ p ∈ hits P x, (p : ℚ) / (p - 1)

def factor (p : ℕ) : ℚ := 1 / (p : ℚ) / (p - 1)

private lemma insert_term {p : ℕ} {P : Finset ℕ} (hp : p.Prime) (hn : p ∉ P) (x : ℕ) :
    inverseWeight (insert p P) x =
      inverseWeight P x + (if p ∣ x then inverseWeight P x else 0) / (p - 1 : ℚ) := by
  unfold inverseWeight hits
  rw [filter_insert]
  by_cases h : p ∣ x
  · have hl : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
    simp only [ite_eq_left h,prod_insert (show p ∉ P.filter (· ∣ x) from
      fun h => hn (mem_filter.mp h).1)]
    field_simp
    ring
  · simp [h]

lemma divisor_count (hd : d ∣ M) (hpos : 0 < d) :
    (((range M).filter (d ∣ ·)).card : ℚ) = M / d := by
  simpa using sieve M d ∅ ∅ hd hpos (by simp)

lemma weighted_sieve (P : Finset ℕ) (hd : d ∣ M) (hd0 : 0 < d)
    (hs : ∀ p ∈ P, p.Prime ∧ p ∣ M ∧ ¬p ∣ d) :
    (∑ x ∈ range M with d ∣ x, inverseWeight P x) =
      M / (d : ℚ) * ∏ p ∈ P, (1 + factor p) := by
  induction P using Finset.induction_on generalizing d with
  | empty => simp [inverseWeight, hits, divisor_count hd hd0]
  | @insert p P hn ih =>
    rw [forall_mem_insert] at hs
    obtain ⟨⟨hp, hpM, hpd⟩, hs⟩ := hs
    have hcop := hp.coprime_iff_not_dvd.mpr hpd
    have hs' : ∀ q ∈ P, q.Prime ∧ q ∣ M ∧ ¬q ∣ p * d := by
      intro q hq
      obtain ⟨hprime, hM, hnd⟩ := hs q hq
      refine ⟨hprime, hM, ?_⟩
      rw [hprime.dvd_mul, hp.dvd_iff_eq hprime.ne_one]
      exact not_or.mpr ⟨fun he => hn (he ▸ hq), hnd⟩
    have both : ((range M).filter (d ∣ ·)).filter (p ∣ ·) = (range M).filter (p*d ∣ ·) := by
      ext x
      have e : p*d ∣ x ↔ p ∣ x ∧ d ∣ x :=
        ⟨fun h => ⟨(Nat.dvd_mul_right p d).trans h, (Nat.dvd_mul_left d p).trans h⟩,
          fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
      simp only [mem_filter, e]
      tauto
    simp_rw [insert_term hp hn]
    rw [sum_add_distrib, ← sum_div, ← sum_filter, both, ih hd hd0 hs,
      ih (hcop.mul_dvd_of_dvd_of_dvd hpM hd) (Nat.mul_pos hp.pos hd0) hs',
      prod_insert hn, Nat.cast_mul, factor]
    ring

lemma factor_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ factor p := by
  have h : 1 < (p : ℚ) := by exact_mod_cast hp.one_lt
  unfold factor
  positivity

private lemma factor_sum (hL : 23 ≤ L) : ∑ p ∈ (primes L).erase 5, factor p < 58/1000 := by
  rw [split_primes hL, sum_union (disjoint_primes _)]
  have hhead : ∑ p ∈ head, factor p < 48/1000 := by decide +kernel
  have htail := prime_tail (tail L) (fun _ hp => tail_spec hp)
  have htail' : ∑ p ∈ tail L, factor p ≤
      24 / 23 * ∑ p ∈ tail L, 1 / ((p : ℚ) * p) := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    have h : (24 : ℚ) ≤ p := by exact_mod_cast (tail_spec hp).2
    have h' : (1 : ℚ) < p := by linarith
    unfold factor
    field_simp
    linarith
  unfold t at htail
  linarith

private lemma product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (1 - ∑ p ∈ P, factor p) * ∏ p ∈ P, (1 + factor p) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    rw [forall_mem_insert] at hP
    obtain ⟨hp, hP⟩ := hP
    have hs : 0 ≤ ∑ q ∈ P, factor q := sum_nonneg fun q hq => factor_nonneg (hP q hq)
    have ht : 0 ≤ ∏ q ∈ P, (1 + factor q) :=
      prod_nonneg fun q hq => add_nonneg zero_le_one (factor_nonneg (hP q hq))
    rw [sum_insert hn, prod_insert hn, ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ ht) (ih hP)
    nlinarith [factor_nonneg hp]

lemma euler_bound (hL : 23 ≤ L) :
    ∏ p ∈ primes L, (1 + factor p) ≤ 1115 / 1000 := by
  let P := (primes L).erase 5
  have hs : (∑ p ∈ P, factor p) < 58/1000 := factor_sum hL
  have hP (p : ℕ) (hp : p ∈ P) := (prime_spec (mem_of_mem_erase hp)).1
  have ht : 0 ≤ ∏ q ∈ P, (1 + factor q) :=
    prod_nonneg fun q hq => add_nonneg zero_le_one (factor_nonneg (hP q hq))
  rw [← mul_prod_erase _ (fun p => 1 + factor p) (five_mem hL),
    show factor 5 = 1/20 by decide +kernel]
  change (1 + 1/20) * (∏ p ∈ P, (1 + factor p)) ≤ 1115/1000
  nlinarith [product_bound P hP]

end EvenCubes.Reciprocal
