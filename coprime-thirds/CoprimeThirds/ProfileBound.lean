module

public import CoprimeThirds.Descent
public import CoprimeThirds.Profile
public import CoprimeThirds.Rank
public import CoprimeThirds.ThirdArithmetic

/-! Reduction of the odd upper bound away from five to the signed
endpoint packing estimate at each prime dividing the order. -/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

variable {n : ℕ} [NeZero n] {A : Finset (ZMod n)}

lemma radical_bound (hd : 3 ∣ n) {q : ℕ} (hq : 2 ≤ q)
    (hr : ∀ t : ℕ, 1 < t → t ∣ n/3 → q ≤ 2*t)
    (hs : ∀ p ∈ n.primeFactors.erase 3, Sorted p q) (hf : Free A) :
    3*q*#A ≤ (q+2)*n := by
  let m := ∏ p ∈ n.primeFactors, p
  have hm : m ∣ n := Nat.prod_primeFactors_dvd _
  have : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hm (NeZero.pos n)).ne'⟩
  have hp (p : ℕ) (hh : p ∈ n.primeFactors) : p ∣ m := dvd_prod_of_mem _ hh
  have h3 := hp 3 (Nat.prime_three.mem_primeFactors hd (NeZero.ne n))
  have hdv : n/m ∣ n/3 := (Nat.dvd_div_iff_mul_dvd hd).mpr
    ((Nat.mul_dvd_mul_right h3 (n/m)).trans (Nat.mul_div_cancel' hm).dvd)
  have hq' : 2 ≤ (q : ℝ) := by exact_mod_cast hq
  have hv := profile_valid hq' hm hp (fun t ht h => by exact_mod_cast hr t ht (h.trans hdv)) hf
  have h := upper hd hq' hs hv
  have hq0 : (0 : ℝ) < q := by linarith
  field_simp at h
  exact_mod_cast (show 3 * (q : ℝ) * #A ≤ (q+2)*n by linarith only [h])

theorem upper_of_endpoint (ho : Odd n) (hd : 3 ∣ n) (h5 : ¬5 ∣ n) (hn : 3 < n)
    (hs : ∀ p ∈ n.primeFactors.erase 3, Endpoint p) (hf : Free A) : #A ≤ bound n := by
  have h2 : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
  have h15 : ¬15 ∣ n := by omega
  have he (p : ℕ) (hp : p ∈ n.primeFactors.erase 3) :
      7 ≤ p ∧ (n/3).minFac ≤ p ∧ Odd p := by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hp
    obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hmem
    have hpo := hpr.odd_of_ne_two (by rintro rfl; contradiction)
    have hc := (Nat.coprime_primes Nat.prime_three hpr).mpr hne.symm
    have hpm := (Nat.dvd_div_iff_mul_dvd hd).mpr (hc.mul_dvd_of_dvd_of_dvd hd hpn)
    refine ⟨?_,Nat.minFac_le_of_dvd hpr.two_le hpm,hpo⟩
    have := Nat.odd_iff.mp hpo
    have := hpr.two_le
    have : p ≠ 5 := by rintro rfl; contradiction
    omega
  have hmin : 3 ≤ (n/3).minFac := by
    have := (Nat.minFac_prime (show n/3 ≠ 1 by omega)).two_le
    have := Nat.minFac_eq_two_iff (n/3)
    omega
  simp only [bound,h2,h15,hd,show n ≠ 3 by omega,↓reduceIte]
  split
  · have h := radical_bound hd (by decide : 2 ≤ 6) (fun t ht ht' => by
      have := Nat.minFac_le_of_dvd ht ht'; omega) (fun p hp =>
        sorted_of_endpoint (he p hp).1 (he p hp).2.2 (by norm_num)
          (by exact_mod_cast (show 6 ≤ p by have := (he p hp).1; omega)) (hs p hp)) hf
    omega
  · let q := (n/3).minFac
    have hq : 2 ≤ q := by unfold q; omega
    have h := radical_bound hd hq (fun t ht ht' => by
      have := Nat.minFac_le_of_dvd ht ht'; unfold q; omega) (fun p hp =>
        sorted_of_endpoint (he p hp).1 (he p hp).2.2 (by exact_mod_cast hq)
          (by exact_mod_cast (he p hp).2.1) (hs p hp)) hf
    have hqn : 3*q ∣ n := (Nat.dvd_div_iff_mul_dvd hd).mp (Nat.minFac_dvd _)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*q by omega)
    have hh := Nat.mul_div_cancel' hqn
    have hh' := Nat.mul_div_cancel' hd
    change 3*q*#A ≤ 3*q*(n/3 + 2*(n/(3*q)))
    linarith only [h,hh,congrArg (q * ·) hh']

end CoprimeThirds.Rank
