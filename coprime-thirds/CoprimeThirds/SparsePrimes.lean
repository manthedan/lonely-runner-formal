module

public import CoprimeThirds.Examples

/-! Identify the only relevant exceptional prime at a union example.
The bound on small prime factors leaves arbitrarily many large factors. -/

@[expose] public section
namespace CoprimeThirds
open Finset

variable {n : ℕ} [NeZero n]

lemma union_parameter (ho : Odd n) (hd : 3 ∣ n) (hn : 3 < n)
    (hc : 15 ∣ n ∨ ¬ 9 ∣ n) :
    ∃ q : ℕ, q.Prime ∧ 5 ≤ q ∧ q ∣ n ∧
      (∀ p ∈ n.primeFactors.erase 3, q ≤ p) ∧
      3*((n/3)/(n/3).minFac) ≤ 5*(n/(3*q)) ∧
      bound n = n/3 + 2*(n/(3*q)) ∧ Listed (multiples n 3 ∪ multiples n q) ∧
      (∀ K : ℕ, (9 ∣ n ∨ 15 ∣ n ∨ (n/3).minFac ≤ K) → q ≤ 5 + K) := by
  have hn2 : ¬2 ∣ n := by rw [Nat.odd_iff] at ho; omega
  have hp := Nat.minFac_prime (show n/3 ≠ 1 by omega)
  have hm : 3 ≤ (n/3).minFac := by
    have := hp.two_le
    have := Nat.minFac_eq_two_iff (n/3)
    omega
  have h5 (p : ℕ) (h : p ∈ n.primeFactors.erase 3) : 5 ≤ p := by
    obtain ⟨hne,hh⟩ := mem_erase.mp h
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hh
    have hp2 : p ≠ 2 := by rintro rfl; contradiction
    have := hpr.two_le
    have := Nat.odd_iff.mp (hpr.odd_of_ne_two hp2)
    omega
  by_cases h15 : 15 ∣ n
  · have hv := Nat.div_le_div_left (a := n/3) hm (by decide)
    refine ⟨5,Nat.prime_five,le_rfl,by omega,h5,by omega,?_,?_,fun _ _ => by omega⟩
    · simp [bound,hn2,h15]
    · simp [Listed,hn2,h15]
  have h9 := hc.resolve_left h15
  have hq := Nat.minFac_dvd (n/3)
  have hqn := hq.trans (Nat.div_dvd_of_dvd hd)
  have hmem : (n/3).minFac ∈ n.primeFactors.erase 3 := mem_erase.mpr
    ⟨by intro h; rw [h] at hq; omega,hp.mem_primeFactors hqn (NeZero.ne n)⟩
  refine ⟨_,hp,h5 _ hmem,hqn,?_,?_,?_,?_,by omega⟩
  · intro p hh
    obtain ⟨hne,hf⟩ := mem_erase.mp hh
    obtain ⟨hp',hpn,_⟩ := Nat.mem_primeFactors.mp hf
    have hcp := (Nat.coprime_primes Nat.prime_three hp').mpr hne.symm
    exact Nat.minFac_le_of_dvd hp'.two_le
      ((Nat.dvd_div_iff_mul_dvd hd).mpr (hcp.mul_dvd_of_dvd_of_dvd hd hpn))
  · rw [Nat.div_div_eq_div_mul]; omega
  · simp [bound,hn2,h15,h9,hd,show n ≠ 3 by omega]
  · simp [Listed,hn2,h15,h9,show n ≠ 3 by omega]

end CoprimeThirds
