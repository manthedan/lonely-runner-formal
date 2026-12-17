module

public import CoprimeThirds.AltSet
public import CoprimeThirds.AltDivisor
public import CoprimeThirds.AltPairs
public import CoprimeThirds.AltParity

/-! # Alternating covers from ordinary symmetric sum-free sets

The common-divisor subgroup covers full cycles. Every other permutation
has at least three parts. Two parts and their sum cannot all lie in the
given sum-free set, so some union of cycles supplies a selected size.
-/

@[expose] public section
open Equiv Finset

namespace CoprimeThirds

private theorem ordinary_part {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hs : Symmetric A) (hf : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A)
    {s : Multiset ℕ} (ht : s.sum = n) (hp : ∀ i ∈ s, 0 < i) (hc : 3 ≤ s.card) :
    ∃ b ≤ s, b.sum ∈ selected A := by
  obtain ⟨x,y,hx,hy,hxy,h₁,h₂,h₃⟩ := parts_triple ht hp hc
  by_cases hxa : (x : ZMod n) ∈ A
  · by_cases hya : (y : ZMod n) ∈ A
    · apply selected_part hs ht h₃
      · rw [Multiset.sum_pair]; omega
      · rwa [Multiset.sum_pair]
      · rw [Multiset.sum_pair, Nat.cast_add]
        exact hf _ hxa _ hya
    · apply selected_part hs ht h₂
      · rwa [Multiset.sum_singleton]
      · rw [Multiset.sum_singleton]; omega
      · rwa [Multiset.sum_singleton]
  · apply selected_part hs ht h₁
    · rwa [Multiset.sum_singleton]
    · rw [Multiset.sum_singleton]; omega
    · rwa [Multiset.sum_singleton]

theorem cover_ordinary {n : ℕ} [NeZero n] (ho : Odd n) (hn : 1 < n) (hc : ¬ n.Prime)
    {A : Finset (ZMod n)} (hs : Symmetric A) (hf : ∀ x ∈ A, ∀ y ∈ A, x+y ∉ A) :
    2 * gamma n + A.card ≤ n + 1 := by
  classical
  have h4 : 4 ≤ n := by
    by_contra h
    have h3 : n = 3 := by rw [Nat.odd_iff] at ho; omega
    exact hc (h3.symm ▸ Nat.prime_three)
  have hp := Nat.minFac_prime hn.ne'
  have hd := Nat.minFac_dvd n
  have hlt := lt_of_le_of_ne (Nat.minFac_le ho.pos) (fun he => hc (he ▸ hp))
  obtain ⟨P,hP,hpcover⟩ := alt_divisor h4 hp.two_le hd hlt
  have hsets (k : ℕ) (hk : k ∈ selected A) :
      ∃ H : Subgroup (alternatingGroup (Fin n)), H ≠ ⊤ ∧
        ∀ σ : alternatingGroup (Fin n), ∀ a ≤ (σ : Perm (Fin n)).partition.parts,
          a.sum = k → ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ H := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hk).1
    exact alt_set h4 h₁ (by omega)
  choose! K hK hkcover using hsets
  let C := insert P ((selected A).image K)
  have hC : NormalCover C := by
    constructor
    · intro H hH
      rcases mem_insert.mp hH with rfl | hH
      · exact hP
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hH
      exact hK k hk
    · intro σ
      let t := (σ : Perm (Fin n)).partition
      by_cases ht : t.parts = {n}
      · refine ⟨P,mem_insert_self ..,hpcover σ ?_⟩
        change ∀ i ∈ t.parts, n.minFac ∣ i
        simpa [ht] using hd
      · have hsum : t.parts.sum = n := t.parts_sum.trans (Fintype.card_fin _)
        obtain ⟨b,hb,hk⟩ := ordinary_part hs hf hsum (fun _ hi => t.parts_pos hi)
          (many_parts ho σ ht)
        exact ⟨K b.sum,mem_insert_of_mem (mem_image_of_mem K hk),hkcover _ hk σ b hb rfl⟩
  have hg : gamma n ≤ C.card := Nat.sInf_le ⟨C,hC,rfl⟩
  have hsize : C.card ≤ (selected A).card + 1 :=
    (card_insert_le P _).trans (Nat.add_le_add_right card_image_le _)
  have hz : 0 ∉ A := fun h => hf 0 h 0 h (by simpa)
  have hcount := selected_count ho hs hz
  omega

end CoprimeThirds
