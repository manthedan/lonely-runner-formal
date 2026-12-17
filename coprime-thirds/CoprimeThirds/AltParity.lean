module

public import CoprimeThirds.Definitions

/-! # Extracting two proper parts in odd alternating degree

The sign of an even permutation in odd degree forces an odd number of
cycles when fixed points are included. Unless there is just one cycle,
two parts can be taken with a positive remainder. -/

@[expose] public section
open Equiv Equiv.Perm Multiset
namespace CoprimeThirds

theorem many_parts {n : ℕ} (hn : Odd n) (σ : alternatingGroup (Fin n))
    (ht : (σ : Perm (Fin n)).partition.parts ≠ {n}) :
    3 ≤ (σ : Perm (Fin n)).partition.parts.card := by
  let τ := (σ : Perm (Fin n))
  have hodd : Odd τ.partition.parts.card := by
    by_contra h
    have hsign : τ.sign = -1 := by
      rw [sign_of_cycleType]
      apply Odd.neg_one_pow
      rw [parts_partition, card_add, card_replicate, ← sum_cycleType, Fintype.card_fin] at h
      rw [Nat.odd_iff] at hn h ⊢
      have hle := τ.sum_cycleType_le
      rw [Fintype.card_fin] at hle
      omega
    have he : τ.sign = 1 := mem_alternatingGroup.mp σ.property
    exact (by decide : (-1 : ℤˣ) ≠ 1) (hsign.symm.trans he)
  have hne : τ.partition.parts.card ≠ 1 := by
    intro h
    obtain ⟨a,ha⟩ := card_eq_one.mp h
    have hs : τ.partition.parts.sum = n := τ.partition.parts_sum.trans (Fintype.card_fin _)
    rw [ha,sum_singleton] at hs
    rw [hs] at ha
    exact ht ha
  change 3 ≤ τ.partition.parts.card
  rw [Nat.odd_iff] at hodd
  omega

private lemma split_part {s : Multiset ℕ} (h : 0 < s.card) :
    ∃ x t, s = x ::ₘ t := by
  obtain ⟨x,hx⟩ := card_pos_iff_exists_mem.mp h
  exact ⟨x,exists_cons_of_mem hx⟩

theorem parts_triple {n : ℕ} {s : Multiset ℕ} (hs : s.sum = n)
    (hpos : ∀ i ∈ s, 0 < i) (hc : 3 ≤ s.card) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x+y < n ∧ ({x} : Multiset ℕ) ≤ s ∧
      ({y} : Multiset ℕ) ≤ s ∧ ({x,y} : Multiset ℕ) ≤ s := by
  obtain ⟨x,t,rfl⟩ := split_part (show 0 < s.card by omega)
  rw [card_cons] at hc
  obtain ⟨y,u,rfl⟩ := split_part (show 0 < t.card by omega)
  rw [card_cons] at hc
  obtain ⟨z,v,rfl⟩ := split_part (show 0 < u.card by omega)
  have hz := hpos z (by simp)
  simp only [sum_cons] at hs
  refine ⟨x,y,hpos _ (by simp),hpos _ (by simp),by omega,
    singleton_le.mpr (by simp),singleton_le.mpr (by simp),?_⟩
  exact cons_le_cons _ (singleton_le.mpr (by simp))

end CoprimeThirds
