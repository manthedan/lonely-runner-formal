module

public import CoprimeThirds.Containment
public import CoprimeThirds.Forced
public import CoprimeThirds.ExtraCover
public import CoprimeThirds.AltUpper

/-! # Exact normal covering numbers

A cover smaller than the claimed optimum would miss at least the
extremal number of labels minus one. Containment then suffices for
the pattern modulo nine. For the union, the only remaining case
forces two distinct transitive members.
-/

@[expose] public section
namespace CoprimeThirds
open Filter Finset CoverLower

theorem gamma_nine (classification : PrimitiveTypes) :
    ∀ᶠ n : ℕ in atTop, Odd n → 9 ∣ n → ¬ 5 ∣ n →
      gamma n = (5 * n + 9) / 18 := by
  filter_upwards [containment classification 0 9 (by decide)] with n hc
  intro ho h9 h5
  have : NeZero n := ⟨ho.pos.ne'⟩
  have hn := Nat.le_of_dvd ho.pos h9
  have h2 : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
  have h15 : ¬15 ∣ n := by omega
  have h3 : 3 ∣ n := by omega
  have hb : bound n = 4 * (n / 9) := by simp [bound,h2,h15,h9]
  have ht (S : Finset (ZMod n)) (hs : Listed S) : Testing S 9 := by
    simp only [Listed,h2,h15,h9,↓reduceIte] at hs
    obtain ⟨u,hu,rfl⟩ := hs
    exact nine_testing h9 u hu
  apply le_antisymm (nine_upper ho h9)
  by_contra! h
  obtain ⟨C,hC,he⟩ := minimum (n := n) (by omega)
  have hcount := size C
  have hpos := card_pos.mpr (transitive_nonempty ho hC)
  obtain ⟨S,hs,hm⟩ := hc ho h3 (.inl h9) ht C hC (by omega)
  have := (card_le_card hm).trans_eq (listed_odd ho h3 hs).2
  omega

lemma union_row {n q : ℕ} [NeZero n] (ho : Odd n) (h3 : 3 ∣ n)
    (hq : q.Prime) (h5 : 5 ≤ q) (hd : q ∣ n)
    (hm : ∀ p ∈ n.primeFactors.erase 3, q ≤ p) (hc : q = 5 ∨ ¬9 ∣ n) :
    relevant n q ∧ bound n = n/3 + 2*(n/(3*q)) ∧
    ∀ S : Finset (ZMod n), Listed S → S = multiples n 3 ∪ multiples n q := by
  have h2 : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
  by_cases h15 : 15 ∣ n
  · have := hm 5 (mem_erase.mpr ⟨by decide,
      Nat.prime_five.mem_primeFactors (by omega) (NeZero.ne n)⟩)
    have he : q = 5 := by omega
    subst q
    exact ⟨.inr (.inl h15),by simp [bound,h2,h15],by simp [Listed,h2,h15]⟩
  have h9 : ¬9 ∣ n := hc.resolve_left (by rintro rfl; omega)
  have hn := Nat.le_of_dvd ho.pos hd
  have hp := Nat.minFac_prime (show n/3 ≠ 1 by omega)
  have hpn := Nat.minFac_dvd (n/3)
  have hne : (n/3).minFac ≠ 3 := by intro h; rw [h] at hpn; omega
  have hq' := hm _ (mem_erase.mpr ⟨hne,hp.mem_primeFactors
    (hpn.trans (Nat.div_dvd_of_dvd h3)) (NeZero.ne n)⟩)
  have hcp := (Nat.coprime_primes Nat.prime_three hq).mpr (show 3 ≠ q by omega)
  have he : (n/3).minFac = q := le_antisymm (Nat.minFac_le_of_dvd hq.two_le
    ((Nat.dvd_div_iff_mul_dvd h3).mpr (hcp.mul_dvd_of_dvd_of_dvd h3 hd))) hq'
  have hn3 : n ≠ 3 := by omega
  exact ⟨.inr (.inr he.le),by simp [bound,h2,h15,h9,hn3,h3,he],
    by simp [Listed,h2,h15,h9,hn3,he]⟩

theorem gamma_union (classification : PrimitiveTypes) (q : ℕ) (hq : q.Prime)
    (h5 : 5 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Odd n → 3 ∣ n → q ∣ n →
      (∀ p ∈ n.primeFactors.erase 3, q ≤ p) → (q = 5 ∨ ¬ 9 ∣ n) →
      gamma n = n / 3 - n / (3*q) + 2 := by
  filter_upwards [containment classification q (3*q) (by positivity),
    eventually_ge_atTop (441 + 2*q + q*(2*q+1))] with n hc hn
  intro ho h3 hd hm hcase
  have : NeZero n := ⟨ho.pos.ne'⟩
  obtain ⟨hr,hb,hl⟩ := union_row ho h3 hq h5 hd hm hcase
  have hne : 3 ≠ q := by omega
  have hcp := (Nat.coprime_primes Nat.prime_three hq).mpr hne
  have hdiv : 3 ∣ n/q := (Nat.dvd_div_iff_mul_dvd hd).mpr
    (hcp.symm.mul_dvd_of_dvd_of_dvd hd h3)
  have heq : 3 * (n/(3*q)) = n/q := by
    rw [mul_comm 3 q,← Nat.div_div_eq_div_mul,Nat.mul_div_cancel' hdiv]
  have hle : n / (3*q) ≤ n / 3 := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  apply le_antisymm
  · have := upper_two_primes n 3 q ho Nat.prime_three hq hne h3 hd
    omega
  by_contra! h
  obtain ⟨C,hC,he⟩ := minimum (n := n) (by omega)
  have hcount := size C
  have hpos := card_pos.mpr (transitive_nonempty ho hC)
  have ht (S : Finset (ZMod n)) (hs : Listed S) : Testing S (3*q) := by
    rw [hl _ hs]
    exact union_testing h3 hq h5 hd
  obtain ⟨S,hs,hsub⟩ := hc ho h3 hr ht C hC (by omega)
  rw [hl _ hs] at hsub
  have := union_lower ho hq h5 h3 hd hn hC hsub
  omega

end CoprimeThirds
