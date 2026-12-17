module

public import CoprimeThirds.CompactGap
public import CoprimeThirds.EndpointUpper
public import CoprimeThirds.SparseTransfer

/-!
# Retaining the two primes of a union example

Kneser's estimate allows the parameter q + 1, even if the order
contains a second factor of three in the case q = 5. Descent at this
larger parameter can remove every prime except three and q.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

variable {n q : ℕ} [NeZero n] {A : Finset (ZMod n)}

lemma union_divisor (hd : 3 ∣ n) (hc : 15 ∣ n ∨ ¬9 ∣ n)
    (hm : ∀ p ∈ n.primeFactors.erase 3, q ≤ p)
    (t : ℕ) (ht : 1 < t) (htn : t ∣ n/3) : q+1 ≤ 2*t := by
  have hp := Nat.minFac_prime ht.ne'
  have hpt := Nat.minFac_dvd t
  have hle := Nat.le_of_dvd (show 0 < t by omega) hpt
  have hpm := hpt.trans htn
  by_cases h3 : t.minFac = 3
  · rw [h3] at hpm
    have h5 := hm 5 (mem_erase.mpr ⟨by decide,
      Nat.prime_five.mem_primeFactors (by omega) (NeZero.ne n)⟩)
    omega
  have hq := hm _ (mem_erase.mpr ⟨h3,hp.mem_primeFactors
    (hpm.trans (Nat.div_dvd_of_dvd hd)) (NeZero.ne n)⟩)
  omega

lemma union_valid (hd : 3 ∣ n) (hc : 15 ∣ n ∨ ¬9 ∣ n)
    (hq : q.Prime) (h5 : 5 ≤ q) (hdq : 3*q ∣ n)
    (hm : ∀ p ∈ n.primeFactors.erase 3, q ≤ p) (hf : Free A) :
    Valid ((q:ℝ) + 1) A hdq := by
  let m := ∏ p ∈ n.primeFactors, p
  have hmn : m ∣ n := Nat.prod_primeFactors_dvd _
  have : NeZero m := ⟨(Nat.pos_of_dvd_of_pos hmn (NeZero.pos n)).ne'⟩
  have hp (p : ℕ) (hh : p ∈ n.primeFactors) : p ∣ m := dvd_prod_of_mem _ hh
  have h3 := hp 3 (Nat.prime_three.mem_primeFactors hd (NeZero.ne n))
  have hdv : n/m ∣ n/3 := (Nat.dvd_div_iff_mul_dvd hd).mpr
    ((Nat.mul_dvd_mul_right h3 (n/m)).trans (Nat.mul_div_cancel' hmn).dvd)
  have h2 : 2 ≤ (q:ℝ)+1 := by exact_mod_cast (show 2 ≤ q+1 by omega)
  have hv := profile_valid h2 hmn hp (fun t ht h => by
    exact_mod_cast union_divisor hd hc hm t ht (h.trans hdv)) hf
  have hcop := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  have hsq := (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_three.squarefree,hq.squarefree⟩
  have : NeZero (3*q) := ⟨hsq.ne_zero⟩
  refine retain hdq hsq h2 ?_ hv
  intro p hp' hn
  have hne : p ≠ 3 := by rintro rfl; exact hn (dvd_mul_right ..)
  have hneq : p ≠ q := by rintro rfl; exact hn (dvd_mul_left ..)
  have hqp := hm _ (mem_erase.mpr ⟨hne,hp'⟩)
  obtain ⟨hpr,hpn,_⟩ := Nat.mem_primeFactors.mp hp'
  have hodd := hpr.odd_of_ne_two (by omega)
  have h7 : 7 ≤ p := by rw [Nat.odd_iff] at hodd; omega
  exact sorted_of_endpoint h7 hodd h2 (by exact_mod_cast (show q+1 ≤ p by omega)) (endpoint h7 hodd)

variable [NeZero q]

def outside (q : ℕ) [NeZero q] : Finset (ZMod (3*q)) :=
  univ.filter fun i => ¬3 ∣ i.val ∧ ¬q ∣ i.val

omit [NeZero q] [NeZero n] in
lemma bound_quotient (hdq : 3*q ∣ n) (hb : bound n = n/3 + 2*(n/(3*q))) :
    bound n = (q+2) * (n/(3*q)) := by
  have hd := (dvd_mul_right 3 q).trans hdq
  have hq := (Nat.dvd_div_iff_mul_dvd hd).mpr hdq
  rw [hb,add_mul,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel' hq]

lemma outside_mass (hdq : 3*q ∣ n) (A : Finset (ZMod n)) :
    (∑ i ∈ outside q, density A hdq i) =
      (#(A \ (multiples n 3 ∪ multiples n q)) : ℝ) / (↑(n/(3*q) : ℕ) : ℝ) := by
  have he : (A.filter fun x => ZMod.castHom hdq (ZMod (3*q)) x ∈ outside q) =
      A \ (multiples n 3 ∪ multiples n q) := by
    ext x
    simp only [outside,multiples,mem_filter,mem_univ,true_and,mem_sdiff,mem_union,not_or,
      ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.val_natCast,
      Nat.dvd_mod_iff (dvd_mul_right 3 q),Nat.dvd_mod_iff (dvd_mul_left q 3)]
  rw [density_sum,he]

lemma near_total (hdq : 3*q ∣ n) (hb : bound n = n/3 + 2*(n/(3*q)))
    {δ : ℝ} (ha : (bound n : ℝ) ≤ #A + δ * n) :
    (q:ℝ)+2 ≤ (∑ i, density A hdq i) + δ * (↑(3*q : ℕ) : ℝ) := by
  have he : (bound n : ℝ) = ((q:ℝ)+2) * (↑(n/(3*q) : ℕ) : ℝ) := by
    exact_mod_cast bound_quotient hdq hb
  have hn : (↑(3*q : ℕ) : ℝ) * (↑(n/(3*q) : ℕ) : ℝ) = n := by
    exact_mod_cast Nat.mul_div_cancel' hdq
  rw [density_total]
  apply le_of_mul_le_mul_right _ (divisor_pos hdq)
  rw [← he,add_mul,div_mul_cancel₀ _ (divisor_pos hdq).ne',mul_assoc,hn]
  exact ha

end CoprimeThirds.Rank
