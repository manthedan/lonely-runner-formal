module

public import CoprimeThirds.Multiples

/-! # Progressions for detecting exceptional lengths

For a union, impose the two divisibilities on the two complementary
parts by the Chinese remainder theorem. For the pattern modulo nine,
one part can always be chosen in a unit class of the pattern.
-/

@[expose] public section
namespace CoprimeThirds
open Finset

def Testing {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (L : ℕ) : Prop :=
  Symmetric S ∧ ∀ x : ℕ, 0 < x → 2*x < n → (x : ZMod n) ∉ S →
    ∃ a : ℕ, (∀ p : ℕ, p.Prime → p ∣ L → p ∣ a →
      ¬p ∣ n.gcd x ∧ ¬p ∣ ((n-x)/(n.gcd x))) ∧
    ∀ y : ℕ, y < n-x → y%L = a%L →
      (y : ZMod n) ∈ S ∧ ((n-x-y : ℕ):ZMod n) ∈ S

theorem union_testing {n q : ℕ} [NeZero n] (h3 : 3 ∣ n) (hq : q.Prime)
    (h5 : 5 ≤ q) (hd : q ∣ n) : Testing (multiples n 3 ∪ multiples n q) (3*q) := by
  have hne : 3 ≠ q := by omega
  refine ⟨(two_factors_result h3 hd Nat.prime_three hq hne).1,?_⟩
  intro x _ hlt hout
  have hxn : x < n := by omega
  simp only [mem_union,multiples,mem_filter,mem_univ,true_and,
    ZMod.val_natCast_of_lt hxn] at hout
  obtain ⟨a,ha3,haq⟩ := Nat.chineseRemainder
    ((Nat.coprime_primes Nat.prime_three hq).mpr hne) 0 (n-x)
  refine ⟨a,?_,?_⟩
  · intro p hp hpd _
    have hpn : p ∣ n := hpd.trans
      (((Nat.coprime_primes Nat.prime_three hq).mpr hne).mul_dvd_of_dvd_of_dvd h3 hd)
    have hpx : ¬p ∣ x := by
      intro h
      apply hout
      rcases hp.dvd_mul.mp hpd with h'|h'
      · exact .inl ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h' ▸ h)
      · exact .inr ((Nat.prime_dvd_prime_iff_eq hp hq).mp h' ▸ h)
    have hg : n.gcd x ∣ n-x := Nat.dvd_sub (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
    exact ⟨fun h => hpx (h.trans (Nat.gcd_dvd_right ..)),
      fun h => hpx ((Nat.dvd_sub_iff_right hxn.le hpn).mp (h.trans (Nat.div_dvd_of_dvd hg)))⟩
  · intro y hy he
    have hya : y ≡ a [MOD 3*q] := he
    have hy3 := Nat.modEq_zero_iff_dvd.mp ((hya.of_dvd (dvd_mul_right 3 q)).trans ha3)
    have hzq := (Nat.modEq_iff_dvd' hy.le).mp ((hya.of_dvd (dvd_mul_left q 3)).trans haq)
    simp only [mem_union,multiples,mem_filter,mem_univ,true_and,
      ZMod.val_natCast_of_lt (by omega : y < n),
      ZMod.val_natCast_of_lt (by omega : n-x-y < n)]
    exact ⟨.inl hy3,.inr hzq⟩

private lemma nine_choice : ∀ u : ZMod 9, ¬3 ∣ u.val → ∀ t : ZMod 9,
    t ∉ ({3,-3,u,-u} : Finset (ZMod 9)) →
    ∃ a : ZMod 9, ¬3 ∣ a.val ∧ a ∈ ({3,-3,u,-u} : Finset (ZMod 9)) ∧
      -t-a ∈ ({3,-3,u,-u} : Finset (ZMod 9)) := by
  decide

theorem nine_testing {n : ℕ} [NeZero n] (hd : 9 ∣ n) (u : ZMod 9)
    (hu : ¬3 ∣ u.val) : Testing (nineSet n u) 9 := by
  refine ⟨(nine_result hd hu).1,?_⟩
  intro x hx hlt hout
  have hxn : x < n := by omega
  simp only [nineSet,mem_filter,mem_univ,true_and,ZMod.val_natCast_of_lt hxn] at hout
  obtain ⟨a,ha,ha',hz⟩ := nine_choice u hu x hout
  refine ⟨a.val,?_,?_⟩
  · intro p hp hpd hpa
    have hp3 : p ∣ 3 := hp.dvd_of_dvd_pow (show p ∣ 3^2 from hpd)
    have h : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
    exact False.elim (ha (h ▸ hpa))
  · intro y hy he
    have hya : (y : ZMod 9) = a :=
      ((ZMod.natCast_eq_natCast_iff y a.val 9).mpr he).trans (ZMod.natCast_zmod_val a)
    have hn : (n : ZMod 9) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr hd
    simp only [nineSet,mem_filter,mem_univ,true_and,
      ZMod.val_natCast_of_lt (by omega : y < n),
      ZMod.val_natCast_of_lt (by omega : n-x-y < n)]
    rw [Nat.cast_sub hy.le,Nat.cast_sub hxn.le,hn,zero_sub,hya]
    exact ⟨ha',hz⟩

end CoprimeThirds
