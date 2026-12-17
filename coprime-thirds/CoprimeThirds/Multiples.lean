module

public import CoprimeThirds.MultiplesAux

/-! # Constructions at multiples of two or three

A sum relation among three points each divisible by one of two fixed
factors forces one factor to divide all three. At multiples of nine a
different construction uses four residue classes.
-/

@[expose] public section
open Finset

namespace CoprimeThirds

variable {n p q : ℕ} [NeZero n]

private theorem mem_multiples (x : ZMod n) : x ∈ multiples n p ↔ p ∣ x.val := by
  simp [multiples]

private theorem mult_zero (hp : p ∣ n) (x : ZMod n) :
    x ∈ multiples n p ↔ ZMod.castHom hp (ZMod p) x = 0 := by
  rw [mem_multiples, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]

private theorem mult_symm (hp : p ∣ n) : Symmetric (multiples n p) := by
  intro x hx
  rwa [mult_zero hp, map_neg, neg_eq_zero, ← mult_zero]

theorem mult_card (hp : p ∣ n) : (multiples n p).card = n / p := by
  have : NeZero p := ⟨(Nat.pos_of_dvd_of_pos hp (NeZero.pos n)).ne'⟩
  rw [← card_cast_fiber hp 0]
  congr 1
  ext x
  rw [mem_filter, mult_zero hp]
  exact (and_iff_right (mem_univ x)).symm

private theorem one_factor (hp : p ∣ n) (hp' : 1 < p) :
    ∃ A : Finset (ZMod n), Symmetric A ∧ Free A ∧ A.card = n / p := by
  refine ⟨multiples n p, mult_symm hp, ?_, mult_card hp⟩
  intro x hx y hy _
  exact Nat.not_coprime_of_dvd_of_dvd hp'
    (Nat.dvd_gcd ((mem_multiples x).mp hx) ((mem_multiples y).mp hy)) hp

private theorem mult_add (hp : p ∣ n) (x y : ZMod n)
    (hx : x ∈ multiples n p) (hz : x + y ∈ multiples n p) : y ∈ multiples n p := by
  rw [mult_zero hp] at hx hz ⊢
  rwa [map_add, hx, zero_add] at hz

private theorem two_factors_free (hp : p ∣ n) (hq : q ∣ n) (hp' : 1 < p) (hq' : 1 < q) :
    Free (multiples n p ∪ multiples n q) := by
  intro x hx y hy hz hc
  have bad {r : ℕ} (hr : r ∣ n) (hr' : 1 < r) (hx : x ∈ multiples n r) (hy : y ∈ multiples n r) :
      False :=
    Nat.not_coprime_of_dvd_of_dvd hr'
      (Nat.dvd_gcd ((mem_multiples x).mp hx) ((mem_multiples y).mp hy)) hr hc
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact bad hp hp' hx hy
  · rcases mem_union.mp hz with hz | hz
    · exact bad hp hp' hx (mult_add hp x y hx hz)
    · exact bad hq hq' (mult_add hq y x hy (add_comm x y ▸ hz)) hy
  · rcases mem_union.mp hz with hz | hz
    · exact bad hp hp' (mult_add hp y x hy (add_comm x y ▸ hz)) hy
    · exact bad hq hq' hx (mult_add hq x y hx hz)
  · exact bad hq hq' hx hy

theorem two_factors_result (hp : p ∣ n) (hq : q ∣ n)
    (hp' : p.Prime) (hq' : q.Prime) (h : p ≠ q) :
    Symmetric (multiples n p ∪ multiples n q) ∧ Free (multiples n p ∪ multiples n q) ∧
      (multiples n p ∪ multiples n q).card = n / p + (p - 1) * (n / (p*q)) := by
  refine ⟨?_, two_factors_free hp hq hp'.one_lt hq'.one_lt, ?_⟩
  · intro x hx
    exact mem_union.mpr ((mem_union.mp hx).imp (mult_symm hp x) (mult_symm hq x))
  · have hc := (Nat.coprime_primes hp' hq').mpr h
    have hpq := hc.mul_dvd_of_dvd_of_dvd hp hq
    have he : multiples n p ∩ multiples n q = multiples n (p*q) := by
      ext x
      rw [mem_inter, mem_multiples, mem_multiples, mem_multiples]
      exact ⟨fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2,
        fun h => ⟨(dvd_mul_right p q).trans h, (dvd_mul_left q p).trans h⟩⟩
    have hu := card_union_add_card_inter (multiples n p) (multiples n q)
    rw [he, mult_card hpq, mult_card hp, mult_card hq] at hu
    have hdiv : p * (n / (p*q)) = n / q := by
      rw [mul_comm p q, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel']
      exact (Nat.dvd_div_iff_mul_dvd hq).mpr (mul_comm p q ▸ hpq)
    have hle : n / (p*q) ≤ n / q := by
      rw [← hdiv]
      exact Nat.le_mul_of_pos_left _ hp'.pos
    rw [Nat.sub_one_mul, hdiv]
    omega

private theorem two_factors (hp : p ∣ n) (hq : q ∣ n)
    (hp' : p.Prime) (hq' : q.Prime) (h : p ≠ q) :
    ∃ A : Finset (ZMod n), Symmetric A ∧ Free A ∧ A.card = n / p + (p - 1) * (n / (p*q)) :=
  ⟨_,two_factors_result hp hq hp' hq' h⟩

private def pattern (u : ZMod 9) : Finset (ZMod 9) := {3,-3,u,-u}

private lemma nine_eq (hd : 9 ∣ n) (u : ZMod 9) :
    nineSet n u = univ.filter (fun x => ZMod.castHom hd (ZMod 9) x ∈ pattern u) := by
  simp only [nineSet,pattern,ZMod.castHom_apply,ZMod.cast_eq_val]

theorem nine_card (hd : 9 ∣ n) {u : ZMod 9} (hu : ¬3 ∣ u.val) :
    (nineSet n u).card = 4 * (n/9) := by
  have hc : ∀ v : ZMod 9, ¬3 ∣ v.val → (pattern v).card = 4 := by decide
  rw [nine_eq hd,card_cast_filter hd, hc u hu]

theorem nine_result (h9 : 9 ∣ n) {u : ZMod 9} (hu : ¬3 ∣ u.val) :
    Symmetric (nineSet n u) ∧ Free (nineSet n u) ∧ (nineSet n u).card = 4 * (n/9) := by
  let f := ZMod.castHom h9 (ZMod 9)
  refine ⟨?_, ?_, nine_card h9 hu⟩
  · rw [nine_eq h9]
    intro x hx
    have hs : ∀ v : ZMod 9, ∀ i ∈ pattern v, -i ∈ pattern v := by decide
    exact mem_filter.mpr ⟨mem_univ _, by rw [map_neg]; exact hs u _ (mem_filter.mp hx).2⟩
  · rw [nine_eq h9]
    intro x hx y hy hz
    have he : ∀ v : ZMod 9, ¬3 ∣ v.val → ∀ i ∈ pattern v, ∀ j ∈ pattern v,
        i+j ∈ pattern v → 3 ∣ i.val ∧ 3 ∣ j.val := by decide
    have hxy := he u hu _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
      (by rw [← map_add]; exact (mem_filter.mp hz).2)
    have hd (z : ZMod n) (hz : 3 ∣ (f z).val) : 3 ∣ z.val := by
      unfold f at hz
      rwa [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
        Nat.dvd_mod_iff (by decide : 3 ∣ 9)] at hz
    exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 3)
      (Nat.dvd_gcd (hd x hxy.1) (hd y hxy.2)) (dvd_trans (by decide : 3 ∣ 9) h9)

theorem multiples_lower (n : ℕ) [NeZero n] (h : 2 ∣ n ∨ 3 ∣ n) :
    ∃ A : Finset (ZMod n), Symmetric A ∧ Free A ∧ A.card = bound n := by
  unfold bound
  split_ifs with h2 ho h15 h9 hn h3
  · obtain ⟨hne, hmem⟩ := mem_erase.mp ((oddPrimes n).min'_mem ho)
    obtain ⟨hq, hqn, _⟩ := Nat.mem_primeFactors.mp hmem
    simpa using two_factors h2 hqn Nat.prime_two hq hne.symm
  · exact one_factor h2 (by decide)
  · simpa using two_factors (dvd_trans (by decide : 3 ∣ 15) h15)
      (dvd_trans (by decide : 5 ∣ 15) h15) Nat.prime_three Nat.prime_five (by decide)
  · exact ⟨_,nine_result h9 (u := 1) (by decide)⟩
  · subst n
    exact one_factor (dvd_refl 3) (by decide)
  · have hn1 : n / 3 ≠ 1 := by
      intro hh
      apply hn
      rw [← Nat.mul_div_cancel' h3, hh, mul_one]
    have hq := Nat.minFac_prime hn1
    have hd := (Nat.dvd_div_iff_mul_dvd h3).mp (Nat.minFac_dvd (n/3))
    have hne : 3 ≠ (n/3).minFac := by
      intro he
      rw [← he] at hd
      exact h9 hd
    exact two_factors h3 ((dvd_mul_left _ _).trans hd) Nat.prime_three hq hne
  · exact False.elim (h.elim h2 h3)

end CoprimeThirds
