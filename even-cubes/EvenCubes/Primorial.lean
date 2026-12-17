module

public import EvenCubes.Sieve

/-! # Primorial degrees with few integers avoiding a prescribed set of primes -/

@[expose] public section

namespace EvenCubes

open Finset

/-- Removing the prime two still leaves arbitrarily large finite reciprocal sums. -/
private theorem odd_prime_sum (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ Odd p) ∧ B < ∑ p ∈ P, 1 / (p : ℝ) := by
  have hu : ∃ S : Finset Nat.Primes, B + 1 < ∑ p ∈ S, 1 / (p : ℝ) := by
    by_contra! h
    apply Nat.Primes.not_summable_one_div
    exact summable_of_sum_le (fun p => by positivity) h
  obtain ⟨S, hS⟩ := hu
  let e : Nat.Primes ↪ ℕ := Function.Embedding.subtype Nat.Prime
  let Q := S.map e
  have hQ : B + 1 < ∑ p ∈ Q, 1 / (p : ℝ) := by
    unfold Q
    rw [sum_map]
    exact hS
  refine ⟨Q.erase 2, ?_, ?_⟩
  · intro p hp
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    obtain ⟨r, _, rfl⟩ := mem_map.mp hmem
    exact ⟨r.property, r.property.eq_two_or_odd'.resolve_left hne⟩
  · by_cases h2 : 2 ∈ Q
    · rw [← sum_erase_add Q (fun p => 1 / (p : ℝ)) h2] at hQ
      norm_num at hQ ⊢
      linarith
    · rw [erase_eq_of_notMem h2]
      linarith

/-- An elementary upper bound for a finite Euler product. -/
private theorem sieve_product_bound (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, ((p : ℝ) - 1) / p) * (1 + ∑ p ∈ P, 1 / (p : ℝ)) ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hps ih =>
    rw [forall_mem_insert] at hP
    obtain ⟨hp, hS⟩ := hP
    let A := ∏ q ∈ S, ((q : ℝ) - 1) / q
    let B := ∑ q ∈ S, 1 / (q : ℝ)
    have hA : 0 ≤ A := by
      apply prod_nonneg
      intro q hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hS q hq).pos
      exact div_nonneg (sub_nonneg.mpr hq1) (by positivity)
    have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hfrac : ((p : ℝ) - 1) / p = 1 - 1 / (p : ℝ) := by field_simp
    rw [prod_insert hps, sum_insert hps, hfrac]
    calc
      _ = A * (1 + B) - A * (1 / p * (1 / p + B)) := by unfold A B; ring
      _ ≤ A * (1 + B) := sub_le_self _ (by positivity)
      _ ≤ 1 := ih hS

/-- The exact proportion of integers avoiding all the selected prime factors. -/
private theorem sieve_avoid (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ∣ n) :
    (((range n).filter fun x => ∀ p ∈ P, ¬ p ∣ x).card : ℝ) =
      (n : ℝ) * ∏ p ∈ P, ((p : ℝ) - 1) / p := by
  have h := sieve n 1 P ∅ (one_dvd _) (by decide)
    (fun p hp => ⟨(hP p hp).1, (hP p hp).2, (hP p hp).1.not_dvd_one⟩)
  simp only [one_dvd, true_and, notMem_empty, iff_false, Nat.cast_one, div_one, ite_false] at h
  have h' := congrArg (Rat.cast : ℚ → ℝ) h
  push_cast at h'
  exact h'

/-- Fix a finite list for the desired sieve loss. Enlarge the primorial
past all these primes, and far enough to absorb the list's length. -/
theorem sparse_degrees (ε : ℝ) (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 5 ≤ n ∧ Even n ∧ 3 ∣ n ∧ (∃ m, n = primorial m) ∧
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ∣ n ∧ p < n) ∧
        (((range n).filter fun x => ∀ p ∈ P, ¬ p ∣ x).card : ℝ) + P.card + 1 ≤ ε * n := by
  obtain ⟨P, hP, hsum⟩ := odd_prime_sum (1 / (ε / 2))
  have hprod : (∏ p ∈ P, ((p : ℝ) - 1) / p) ≤ ε / 2 := by
    have hs := (div_lt_iff₀ (half_pos hε)).mp hsum
    refine le_of_mul_le_mul_right
      ((sieve_product_bound P (fun p hp => (hP p hp).1)).trans ?_) (by positivity)
    linarith only [hs, hε]
  obtain ⟨k, hk⟩ := exists_nat_gt (((P.card : ℝ) + 1) / (ε / 2))
  let m := N + k + 5 + P.sup id
  let n := primorial m
  have hm : 5 ≤ m := by unfold m; omega
  have hmn : m < n := lt_primorial_self (by omega)
  have h2 : Even n := even_iff_two_dvd.mpr (Nat.prime_two.dvd_primorial_iff.mpr (by omega))
  have h3 : 3 ∣ n := Nat.prime_three.dvd_primorial_iff.mpr (by omega)
  have hdiv : ∀ p ∈ P, p.Prime ∧ p ∣ n ∧ p < n := by
    intro p hp
    have hsup : p ≤ P.sup id := Finset.le_sup (f := id) hp
    have hpm : p ≤ m := by unfold m; omega
    exact ⟨(hP p hp).1, (hP p hp).1.dvd_primorial_iff.mpr hpm, hpm.trans_lt hmn⟩
  have hkM : N + k ≤ m := by unfold m; omega
  refine ⟨n, by omega, by omega, h2, h3, ⟨m,rfl⟩, P, hdiv, ?_⟩
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hcost := (div_le_iff₀ (half_pos hε)).mp (hk.le.trans hkn)
  rw [sieve_avoid n P (fun p hp => ⟨(hdiv p hp).1, (hdiv p hp).2.1⟩)]
  linarith only [hcost, mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg (α := ℝ) n)]

end EvenCubes
