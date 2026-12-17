module

public import CoprimeThirds.ProfileBound
public import CoprimeThirds.Five

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)}

lemma sorted_prime {p q : ℕ} (hp : p.Prime) (h5 : 5 ≤ q) (hle : q ≤ p)
    (h : 7 ≤ p → Endpoint p) : Sorted p q := by
  have ho := hp.odd_of_ne_two (by omega)
  by_cases h7 : 7 ≤ p
  · exact sorted_of_endpoint h7 ho (by exact_mod_cast (show 2 ≤ q by omega))
      (by exact_mod_cast hle) (h h7)
  rw [Nat.odd_iff] at ho
  obtain ⟨rfl,rfl⟩ : p = 5 ∧ q = 5 := by omega
  norm_num
  exact sorted_five

theorem odd_bound (ho : Odd n) (hd : 3 ∣ n) (hn : 3 < n)
    (hs : ∀ p ∈ n.primeFactors.erase 3, 7 ≤ p → Endpoint p) (hf : Free A) :
    #A ≤ bound n := by
  have h2 : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
  have hp5 (p : ℕ) (hp : p ∈ n.primeFactors.erase 3) :
      p.Prime ∧ 5 ≤ p := by
    obtain ⟨hne,hh⟩ := mem_erase.mp hp
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hh
    have := hpr.two_le
    have := Nat.odd_iff.mp (hpr.odd_of_ne_two (by rintro rfl; contradiction))
    exact ⟨hpr,by omega⟩
  by_cases h5 : 5 ∣ n
  · have h15 : 15 ∣ n := by omega
    have h := radical_bound hd (by decide : 2 ≤ 5) (fun t ht ht' => by
      have htt := ht'.trans (Nat.div_dvd_of_dvd hd)
      have : t ≠ 2 := by rintro rfl; contradiction
      omega) (fun p hp => sorted_prime (hp5 p hp).1 le_rfl (hp5 p hp).2 (hs p hp)) hf
    rw [bound,ite_eq_right h2,ite_eq_left h15]
    omega
  refine upper_of_endpoint ho hd h5 hn (fun p hp => hs p hp ?_) hf
  obtain ⟨hpr,hle⟩ := hp5 p hp
  have hdv := Nat.dvd_of_mem_primeFactors (mem_erase.mp hp).2
  have : p ≠ 5 := by rintro rfl; contradiction
  have := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
  omega

end CoprimeThirds.Rank
