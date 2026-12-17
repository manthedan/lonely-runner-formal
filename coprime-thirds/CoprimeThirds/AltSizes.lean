module

public import CoprimeThirds.Definitions

/-! # Subset sizes for the two-prime covering construction

A union of cycles and its complement define the same intransitive
stabilizer, so one keeps just the smaller of their two sizes.
-/

@[expose] public section
namespace CoprimeThirds
open Finset

def sizes (n p q : ℕ) :=
  (Ioc 0 (n/2)).filter fun k => ¬p ∣ k ∧ ¬q ∣ k

private lemma positive_multiples (m p : ℕ) :
    ((Ioc 0 m).filter fun k => p ∣ k).card = m / p := by
  rw [← Nat.card_multiples']
  congr 1
  ext x
  simp only [mem_filter, mem_Ioc, mem_range]
  omega

private lemma half_divisor {n d : ℕ} (ho : Odd n) (hd : d ∣ n) :
    2 * (n / 2 / d) + 1 = n / d := by
  have h := ho.of_dvd_nat (Nat.div_dvd_of_dvd hd)
  rw [Nat.odd_iff] at h
  rw [Nat.div_div_eq_div_mul, mul_comm 2 d, ← Nat.div_div_eq_div_mul]
  omega

theorem sizes_count {n p q : ℕ} (ho : Odd n) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hd : p ∣ n) (he : q ∣ n) :
    2*(sizes n p q).card + n / p + n / q = n + n / (p*q) := by
  let S := Ioc 0 (n/2)
  let T := fun d : ℕ => S.filter fun k => d ∣ k
  have hcop := (Nat.coprime_primes hp hq).mpr hne
  have hinter : T p ∩ T q = T (p*q) := by
    ext k
    simp only [T, mem_inter, mem_filter]
    exact ⟨fun h => ⟨h.1.1,hcop.mul_dvd_of_dvd_of_dvd h.1.2 h.2.2⟩,
      fun h => ⟨⟨h.1,(dvd_mul_right p q).trans h.2⟩,⟨h.1,(dvd_mul_left q p).trans h.2⟩⟩⟩
  have hunion : T p ∪ T q ⊆ S := union_subset (filter_subset ..) (filter_subset ..)
  have hrest : S \ (T p ∪ T q) = sizes n p q := by
    ext k
    simp only [mem_sdiff, mem_union, T, mem_filter, sizes, S]
    tauto
  have hpart := card_sdiff_add_card_eq_card hunion
  have hu := card_union_add_card_inter (T p) (T q)
  rw [hrest, show S.card = n/2 by simp [S]] at hpart
  rw [hinter] at hu
  have h (d : ℕ) (hdn : d ∣ n) : 2 * (T d).card + 1 = n / d := by
    rw [show (T d).card = n / 2 / d from positive_multiples (n/2) d]
    exact half_divisor ho hdn
  have h₁ := h p hd
  have h₂ := h q he
  have h₃ := h (p*q) (hcop.mul_dvd_of_dvd_of_dvd hd he)
  rw [Nat.odd_iff] at ho
  omega

private lemma small_side {n p q : ℕ} (hd : p ∣ n) (he : q ∣ n)
    {s a : Multiset ℕ} (hs : s.sum = n) (ha : a ≤ s)
    (hp : ¬p ∣ a.sum) (hq : ¬q ∣ a.sum) :
    ∃ b ≤ s, b.sum ∈ sizes n p q := by
  by_cases h : a.sum ≤ n / 2
  · have hpos : 0 < a.sum := Nat.pos_of_ne_zero fun h0 => hp (h0 ▸ dvd_zero _)
    exact ⟨a,ha,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,h⟩,hp,hq⟩⟩
  have hsum : (s-a).sum + a.sum = n := by
    rw [← Multiset.sum_add, Multiset.sub_add_cancel ha, hs]
  have hp' : ¬p ∣ (s-a).sum := fun ht =>
    hp ((Nat.dvd_add_iff_right ht).mpr (hsum.symm ▸ hd))
  have hq' : ¬q ∣ (s-a).sum := fun ht =>
    hq ((Nat.dvd_add_iff_right ht).mpr (hsum.symm ▸ he))
  have hpos : 0 < (s-a).sum := Nat.pos_of_ne_zero fun h0 => hp' (h0 ▸ dvd_zero _)
  exact ⟨s-a, Multiset.sub_le_self ..,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpos,by omega⟩,hp',hq'⟩⟩

/-- Either a prime divides every part, or a union of parts (possibly
after passing to its complement) has an admissible size. -/
theorem sizes_cases {n p q : ℕ} (hd : p ∣ n) (he : q ∣ n) (s : Multiset ℕ)
    (hs : s.sum = n) : (∀ i ∈ s, p ∣ i) ∨ (∀ i ∈ s, q ∣ i) ∨
      ∃ a ≤ s, a.sum ∈ sizes n p q := by
  by_cases hp : ∀ i ∈ s, p ∣ i
  · exact Or.inl hp
  by_cases hq : ∀ i ∈ s, q ∣ i
  · exact Or.inr (Or.inl hq)
  right; right
  push Not at hp hq
  obtain ⟨x,hx,hpx⟩ := hp
  obtain ⟨y,hy,hqy⟩ := hq
  by_cases hqx : q ∣ x
  · by_cases hpy : p ∣ y
    · have hne : x ≠ y := by rintro rfl; contradiction
      have hpair : x ::ₘ {y} ≤ s :=
        (Multiset.cons_le_of_notMem (by simpa using hne : x ∉ ({y} : Multiset ℕ))).mpr
          ⟨hx, Multiset.singleton_le.mpr hy⟩
      apply small_side hd he hs hpair
      · simpa only [Multiset.sum_cons, Multiset.sum_singleton, ← Nat.dvd_add_iff_left hpy]
          using hpx
      · simpa only [Multiset.sum_cons, Multiset.sum_singleton, ← Nat.dvd_add_iff_right hqx]
          using hqy
    · exact small_side hd he hs (Multiset.singleton_le.mpr hy) (by simpa) (by simpa)
  · exact small_side hd he hs (Multiset.singleton_le.mpr hx) (by simpa) (by simpa)

end CoprimeThirds
