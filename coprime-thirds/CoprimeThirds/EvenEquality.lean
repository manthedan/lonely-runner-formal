module

public import CoprimeThirds.EvenEqualityOrbit
public import CoprimeThirds.Multiples

/-! # Equality for even orders

When there is an odd prime divisor, the sharp intersection estimate
puts its least such prime q into the set. Alternation with step q
then excludes every occupied odd label prime to q, since otherwise a
unit would be occupied. With no odd prime divisor, an occupied odd
label is itself a unit and alternation reaches the whole odd class.
-/

@[expose] public section
namespace CoprimeThirds
open Finset

namespace EvenEquality
variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)}

private lemma even_only (h : ¬(A ∩ odds n).Nonempty) : A ⊆ multiples n 2 := by
  intro x hx
  simp only [multiples,mem_filter,mem_univ,true_and]
  by_contra hne
  exact h ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,hne⟩⟩⟩

private lemma unit_odd (he : 2 ∣ n) {z : ZMod n}
    (hz : z ∈ A ∩ odds n) (hc : z.val.Coprime n) (hf : Free A)
    (hcard : #A = n/2) : A = odds n := by
  obtain ⟨hza,hzo⟩ := mem_inter.mp hz
  have hfill := fill hf hza ∅ (fun x h => False.elim (h (hc.of_dvd_left (Nat.gcd_dvd_left ..))))
    (by rw [card_empty]; omega)
  symm
  apply eq_of_subset_of_card_le _ (by rw [hcard, odds_card he])
  intro y hy
  have heven : 2 ∣ (y-z).val := by
    have hzo' := (mem_filter.mp hzo).2
    have hyo := (mem_filter.mp hy).2
    rw [← sub_add_cancel y z, ZMod.val_add, Nat.dvd_mod_iff he] at hyo
    omega
  obtain ⟨k,hk⟩ := heven
  have hk' := congrArg (Nat.cast (R := ZMod n)) hk
  rw [ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_two] at hk'
  have hinv : z * z⁻¹ = 1 := by
    rw [ZMod.mul_inv_eq_gcd, Nat.coprime_iff_gcd_eq_one.mp hc, Nat.cast_one]
  have hy' := orbit hf hza hfill hza (hc.of_dvd_left (Nat.gcd_dvd_left ..)) (z⁻¹ * k).val
  rwa [ZMod.natCast_zmod_val, ← mul_assoc, mul_assoc (2 : ZMod n), hinv, mul_one,
    ← hk',add_sub_cancel] at hy'

lemma binary (he : 2 ∣ n) (hP : ¬ (oddPrimes n).Nonempty) :
    Free A ∧ #A = n/2 ↔ A = multiples n 2 ∨ A = univ \ multiples n 2 := by
  rw [show univ \ multiples n 2 = odds n by ext; simp [odds,multiples]]
  constructor
  · rintro ⟨hf,hcard⟩
    by_cases hy : (A ∩ odds n).Nonempty
    · obtain ⟨z,hz⟩ := hy
      right
      refine unit_odd he hz ?_ hf hcard
      apply Nat.coprime_of_dvd
      intro p hp hd hn
      have hp2 : p ≠ 2 := by
        rintro rfl
        exact (mem_filter.mp (mem_inter.mp hz).2).2 hd
      exact hP ⟨p,mem_erase.mpr ⟨hp2,hp.mem_primeFactors hn (NeZero.ne n)⟩⟩
    · exact Or.inl (eq_of_subset_of_card_le (even_only hy) (by rw [hcard,mult_card he]))
  · rintro (rfl | rfl)
    · refine ⟨?_,mult_card he⟩
      intro x hx y hy _
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (Nat.dvd_gcd (mem_filter.mp hx).2 (mem_filter.mp hy).2) he
    · refine ⟨?_,odds_card he⟩
      intro x hx y hy hz
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have hz' := (mem_filter.mp hz).2
      rw [ZMod.val_add,Nat.dvd_mod_iff he] at hz'
      omega

omit [NeZero n] in
private lemma twice_div {q : ℕ} (hd : q ∣ n) (h2q : 2 * q ∣ n) :
    2 * (n / (2*q)) = n / q := by
  rw [mul_comm 2 q, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel']
  exact (Nat.dvd_div_iff_mul_dvd hd).mpr (mul_comm 2 q ▸ h2q)

private lemma mixed_subset (he : 2 ∣ n) (hP : (oddPrimes n).Nonempty)
    (hf : Free A) (hcard : #A = bound n) :
    A ⊆ multiples n 2 ∪ multiples n ((oddPrimes n).min' hP) := by
  let q := (oddPrimes n).min' hP
  obtain ⟨hne,hmem⟩ := mem_erase.mp ((oddPrimes n).min'_mem hP)
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  have h2q : 2 * q ∣ n :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr hne.symm).mul_dvd_of_dvd_of_dvd he hd
  rw [bound,ite_eq_left he,dite_eq_left hP] at hcard
  change #A = n/2 + n/(2*q) at hcard
  have hq : 0 < q := hp.pos
  have hle := Nat.le_of_dvd (NeZero.pos n) h2q
  have hpos := Nat.div_pos hle (show 0 < 2*q by omega)
  have hlt : q < n := by omega
  have hval : (q : ZMod n).val = q := ZMod.val_natCast_of_lt hlt
  have hz : (q : ZMod n) ∈ A := by
    by_cases hy : (A ∩ odds n).Nonempty
    · obtain ⟨x,hx,_,hs⟩ := small_intersection he hP _ inter_subset_right hy
      have ht := translate_odd he hf hx
      rw [hcard] at ht
      have hqodd : ¬ 2 ∣ q := fun h =>
        hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
      apply inter_subset_left (hs (Nat.le_of_add_le_add_left ht) ?_)
      refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      · rwa [hval]
      · rw [hval]
    · have := card_le_card (even_only hy)
      rw [mult_card he] at this
      omega
  have hdiv := twice_div (q := q) hd h2q
  have hfill := fill hf hz (multiples n q) (by
    intro y hy
    rw [hval] at hy
    obtain ⟨p,hp',hxy,_⟩ := Nat.Prime.not_coprime_iff_dvd.mp hy
    obtain ⟨hpx,hpy⟩ := Nat.dvd_gcd_iff.mp hxy
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp' hp).mp hpx
    exact mem_filter.mpr ⟨mem_univ _,heq ▸ hpy⟩) (by rw [mult_card hd,← hdiv]; omega)
  intro y hy
  apply mem_union.mpr
  simp only [multiples,mem_filter,mem_univ,true_and]
  by_contra! h
  have hy2 := Nat.coprime_comm.mp (Nat.prime_two.coprime_iff_not_dvd.mpr h.1)
  have hyq := hp.coprime_iff_not_dvd.mpr h.2
  obtain ⟨k,hk⟩ := unit_representative h2q (hy2.mul_right hyq.symm)
  rw [Nat.cast_mul,Nat.cast_two] at hk
  exact no_unit hf (by omega) hk (orbit hf hz hfill hy
    (by rw [hval, Nat.coprime_iff_gcd_eq_one.mp hyq]; exact Nat.coprime_one_left n) k)

lemma mixed (he : 2 ∣ n) (hP : (oddPrimes n).Nonempty) :
    Free A ∧ #A = bound n ↔ A = multiples n 2 ∪ multiples n ((oddPrimes n).min' hP) := by
  obtain ⟨hne,hmem⟩ := mem_erase.mp ((oddPrimes n).min'_mem hP)
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hmem
  obtain ⟨_,hu,hc⟩ := two_factors_result he hd Nat.prime_two hp hne.symm
  have hbound : #(multiples n 2 ∪ multiples n ((oddPrimes n).min' hP)) = bound n := by
    rw [hc,bound,ite_eq_left he,dite_eq_left hP]
    simp
  constructor
  · rintro ⟨hf,hcard⟩
    exact eq_of_subset_of_card_le (mixed_subset he hP hf hcard) (by rw [hbound,hcard])
  · rintro rfl
    exact ⟨hu,hbound⟩

end EvenEquality

/-- Both directions of the classification, with no symmetry assumption. -/
theorem even_classification {n : ℕ} [NeZero n] (he : 2 ∣ n) (A : Finset (ZMod n)) :
    Free A ∧ A.card = bound n ↔ Listed A := by
  rw [Listed,ite_eq_left he]
  by_cases hP : (oddPrimes n).Nonempty
  · rw [dite_eq_left hP]
    exact EvenEquality.mixed he hP
  · rw [dite_eq_right hP,bound,ite_eq_left he,dite_eq_right hP]
    exact EvenEquality.binary he hP

end CoprimeThirds
