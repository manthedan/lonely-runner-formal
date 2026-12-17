module

public import CoprimeThirds.AltSet
public import CoprimeThirds.AltDivisor
public import CoprimeThirds.AltSizes

/-! # A two-prime upper bound for alternating groups of odd degree

Use one subgroup per selected subset size and two extra subgroups for
cycle partitions with a common divisor. Taking the primes three and five
gives a cofinal family of degrees with covering ratio at most 4/15 + o(1).
-/

@[expose] public section
open Equiv Filter Finset

namespace CoprimeThirds

theorem upper_two_primes (n p q : ℕ) (hn : Odd n) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : p ∣ n) (he : q ∣ n) :
    2 * gamma n + n / p + n / q ≤ n + n / (p*q) + 4 := by
  classical
  have hpq : p * q ≤ n := Nat.le_of_dvd hn.pos
    (((Nat.coprime_primes hp hq).mpr hne).mul_dvd_of_dvd_of_dvd hd he)
  have h4 : 4 ≤ n := (Nat.mul_le_mul hp.two_le hq.two_le).trans hpq
  have hpn : p < n := (lt_mul_of_one_lt_right hp.pos hq.one_lt).trans_le hpq
  have hqn : q < n := (lt_mul_of_one_lt_left hq.pos hp.one_lt).trans_le hpq
  obtain ⟨P,hP,hpcover⟩ := alt_divisor h4 hp.two_le hd hpn
  obtain ⟨Q,hQ,hqcover⟩ := alt_divisor h4 hq.two_le he hqn
  have hsets (k : ℕ) (hk : k ∈ sizes n p q) :
      ∃ H : Subgroup (alternatingGroup (Fin n)), H ≠ ⊤ ∧
        ∀ σ : alternatingGroup (Fin n), ∀ a ≤ (σ : Perm (Fin n)).partition.parts,
          a.sum = k → ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ H := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    exact alt_set h4 h₁ (by omega)
  choose! K hK hkcover using hsets
  let D := (sizes n p q).image K
  let C := insert P (insert Q D)
  have hc : NormalCover C := by
    constructor
    · intro H hH
      rcases mem_insert.mp hH with rfl | hH
      · exact hP
      rcases mem_insert.mp hH with rfl | hH
      · exact hQ
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hH
      exact hK k hk
    · intro σ
      let s := (σ : Perm (Fin n)).partition.parts
      have hs : s.sum = n := (σ : Perm (Fin n)).partition.parts_sum.trans (Fintype.card_fin _)
      rcases sizes_cases hd he s hs with h | h | ⟨a,ha,hk⟩
      · exact ⟨P,mem_insert_self ..,hpcover σ h⟩
      · exact ⟨Q,mem_insert_of_mem (mem_insert_self ..),hqcover σ h⟩
      · have hmem : K a.sum ∈ D := mem_image_of_mem K hk
        exact ⟨K a.sum,mem_insert_of_mem (mem_insert_of_mem hmem),hkcover _ hk σ a ha rfl⟩
  have hg : gamma n ≤ C.card := Nat.sInf_le ⟨C,hc,rfl⟩
  have hsize : C.card ≤ (sizes n p q).card + 2 :=
    (card_insert_le P _).trans (Nat.add_le_add_right
      ((card_insert_le Q D).trans (Nat.add_le_add_right card_image_le _)) _)
  have hcount := sizes_count hn hp hq hne hd he
  omega

theorem upper_liminf (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, Odd n ∧ (gamma n : ℝ) ≤ (4 / 15 + ε) * n := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2 / ε)
  refine frequently_atTop.mpr fun k => ?_
  let n := 15 * (2 * (k + N) + 1)
  have ho : Odd n := by rw [Nat.odd_iff]; unfold n; omega
  refine ⟨n, by unfold n; omega, ho, ?_⟩
  have h15 : 15 ∣ n := dvd_mul_right 15 _
  have hu := upper_two_primes n 3 5 ho Nat.prime_three Nat.prime_five (by decide)
    (dvd_trans (by decide : 3 ∣ 15) h15) (dvd_trans (by decide : 5 ∣ 15) h15)
  have hc : 15 * gamma n ≤ 4 * n + 30 := by omega
  have hr : 15 * (gamma n : ℝ) ≤ 4 * n + 30 := by exact_mod_cast hc
  have ht : 2 ≤ ε * n := by
    rw [mul_comm, ← div_le_iff₀ hε]
    exact hN.le.trans (Nat.cast_le.mpr (by unfold n; omega))
  linarith

end CoprimeThirds
