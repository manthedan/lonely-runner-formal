module

public import CoprimeThirds.Definitions

/-! # Error terms for the three residue classes -/

@[expose] public section
namespace CoprimeThirds
open Finset

def other (n : ℕ) := n.primeFactors.erase 3

def budget (n : ℕ) := ∑ p ∈ other n, n / (3*p)

private lemma budget_singleton {n p : ℕ} (hc : (other n).card ≤ 1)
    (hp : p ∈ other n) : budget n = n / (3*p) := by
  have he : other n = {p} :=
    eq_singleton_iff_unique_mem.mpr ⟨hp,fun x hx => card_le_one.mp hc x hx p hp⟩
  rw [budget, he, sum_singleton]

private lemma budget_small {n : ℕ} (ho : Odd n) (hd : 3 ∣ n)
    (hc : (other n).card ≤ 1) (h15 : ¬15 ∣ n) : budget n ≤ n / 21 := by
  have hmin (p : ℕ) (hp : p ∈ other n) : 7 ≤ p := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hp
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hmem
    rw [Nat.odd_iff] at ho
    have h2 : p ≠ 2 := by rintro rfl; omega
    have h5 : p ≠ 5 := by rintro rfl; omega
    have := hpr.eq_two_or_odd
    have := hpr.two_le
    omega
  calc
    budget n ≤ (other n).card • (n / 21) := by
      apply sum_le_card_nsmul
      intro p hp
      exact Nat.div_le_div_left (by have := hmin p hp; omega) (by decide)
    _ ≤ n / 21 := by simpa using Nat.mul_le_mul_right (n / 21) hc

theorem third_arithmetic {n : ℕ} [NeZero n] (ho : Odd n) (hd : 3 ∣ n)
    (hc : (other n).card ≤ 1) (hne : n ≠ 3) :
    n / 3 + max (2*budget n) ((n/3) / (n/3).minFac) ≤ bound n := by
  have h2 : ¬2 ∣ n := by rw [Nat.odd_iff] at ho; omega
  have hm : n / 3 ≠ 1 := by omega
  have hp := Nat.minFac_prime hm
  have hpm : 3 ≤ (n/3).minFac := by
    have := hp.two_le
    have := Nat.minFac_eq_two_iff (n/3)
    omega
  have hu := Nat.div_le_div_left (a := n/3) hpm (by decide)
  simp only [bound, h2, hd, hne, ↓reduceIte]
  split
  · rename_i h15
    have h5 : 5 ∈ other n := mem_erase.mpr ⟨by decide, Nat.prime_five.mem_primeFactors
      (dvd_trans (by decide : 5 ∣ 15) h15) (NeZero.ne n)⟩
    rw [budget_singleton hc h5]
    omega
  rename_i h15
  split
  · have := budget_small ho hd hc h15
    omega
  · rename_i h9
    have hpn := Nat.minFac_dvd (n/3)
    have hp3 : (n/3).minFac ≠ 3 := by
      intro he
      rw [he] at hpn
      omega
    have hmem : (n/3).minFac ∈ other n :=
      mem_erase.mpr ⟨hp3,hp.mem_primeFactors (hpn.trans (Nat.div_dvd_of_dvd hd)) (NeZero.ne n)⟩
    rw [budget_singleton hc hmem, Nat.div_div_eq_div_mul]
    omega

end CoprimeThirds
