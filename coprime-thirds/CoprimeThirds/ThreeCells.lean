module

public import CoprimeThirds.Imprimitive

/-! # Three cycles in an imprimitive subgroup

Coprimality excludes both one cell and three singleton cells. The
singleton in the remaining split supplies the distinguished part.
-/

@[expose] public section

namespace CoprimeThirds
open Equiv Multiset Imprimitive

variable {n x y z b : ℕ}

private theorem common_eq_one (hcop : Nat.Coprime (Nat.gcd x y) n)
    {u : ℕ} (hn : u ∣ n) (h : ∀ a ∈ ({x,y,z} : Multiset ℕ), u ∣ a) : u = 1 := by
  have hu := Nat.dvd_gcd (h x (by simp)) (h y (by simp))
  exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hu hn)

private theorem cell_pos (hb : 1 < b) {s : Multiset ℕ} (hs : Cell b s) :
    0 < s.card := by
  obtain ⟨u, hu, h, _⟩ := hs
  by_contra! hh
  rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero hh), sum_zero] at h
  exact (Nat.mul_pos hu (by omega : 0 < b)).ne h

private theorem not_all_singleton {D : Multiset (Multiset ℕ)} (hb : 1 < b) (hd : b ∣ n)
    (hcop : Nat.Coprime (Nat.gcd x y) n)
    (hs : D.join = {x,y,z}) (hc : ∀ s ∈ D, Cell b s) :
    ∃ s ∈ D, 2 ≤ s.card := by
  by_contra! h
  apply hb.ne'
  apply common_eq_one hcop hd (z := z)
  intro a ha
  rw [← hs, mem_join] at ha
  obtain ⟨s, hs, ha⟩ := ha
  have hpos := cell_pos hb (hc s hs)
  have hlt := h s hs
  obtain ⟨c, rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨u, _, he, _⟩ := hc _ hs
  rw [mem_singleton.mp ha, ← sum_singleton c, he]
  exact dvd_mul_left _ _

private theorem cells_le_parts {D : Multiset (Multiset ℕ)} (hb : 1 < b)
    (hc : ∀ s ∈ D, Cell b s) : D.card ≤ D.join.card := by
  rw [card_join]
  simpa using sum_map_le_sum_map (fun _ => 1) Multiset.card
    (s := D) (fun s hs => cell_pos hb (hc s hs))

/-- In a coprime three-part cycle partition, a nontrivial block system
forces one part to be a multiple of the block size and the other two
to be multiples of the number of blocks left over. -/
theorem imprimitive_three {n x y z : ℕ} {σ : Perm (Fin n)} {H : Subgroup (Perm (Fin n))}
    (htrans : MulAction.IsPretransitive H (Fin n)) (himp : ¬ MulAction.IsPreprimitive H (Fin n))
    (hmem : σ ∈ H) (ht : σ.partition.parts = {x,y,z}) (hc : Nat.Coprime (Nat.gcd x y) n) :
    ∃ c u v b : ℕ, σ.partition.parts = {c,u,v} ∧ 1 < b ∧ b < n ∧ b ∣ n ∧
      b ∣ c ∧ (n-c)/b ∣ u ∧ (n-c)/b ∣ v := by
  obtain ⟨b,hb,hlt,hd,D,hD,hcell⟩ := block_partition htrans himp hmem
  obtain ⟨s,hm,h2⟩ := not_all_singleton hb hd hc (hD.trans ht) hcell
  have cs := hcell s hm
  obtain ⟨R,rfl⟩ := exists_cons_of_mem hm
  have cr : ∀ t ∈ R, Cell b t := fun t h => hcell t (mem_cons_of_mem h)
  rw [join_cons] at hD
  have h3 := congrArg Multiset.card (hD.trans ht)
  simp only [card_add,insert_eq_cons,card_cons,card_singleton] at h3
  have hle := cells_le_parts hb cr
  have hn := σ.partition.parts_sum
  rw [← hD,Fintype.card_fin] at hn
  rcases (show R.card = 0 ∨ R.card = 1 by omega) with h | h
  · obtain rfl := card_eq_zero.mp h
    rw [join_zero,add_zero] at hD hn
    obtain ⟨u,_,hs,hu⟩ := cs
    have hn' : n = u*b := hn.symm.trans hs
    have he : u = 1 := common_eq_one hc (show u ∣ n from ⟨b,hn'⟩) (z := z) (by
      rw [← ht,← hD]
      exact fun a ha => (hu a ha).2)
    rw [he,one_mul] at hn'
    omega
  · obtain ⟨t,rfl⟩ := card_eq_one.mp h
    rw [singleton_join] at hD hn h3
    have ct := cr t (by simp)
    have hp := cell_pos hb ct
    obtain ⟨c,rfl⟩ := card_eq_one.mp (show t.card = 1 by omega)
    obtain ⟨u,v,rfl⟩ := card_eq_two.mp (show s.card = 2 by omega)
    obtain ⟨i,_,hi,_⟩ := ct
    obtain ⟨j,_,hj,hj'⟩ := cs
    rw [sum_singleton] at hi
    rw [sum_add,sum_singleton,hj] at hn
    have he : (n-c)/b = j := by
      rw [← hn,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega : 0 < b)]
    refine ⟨c,u,v,b,?_,hb,hlt,hd,⟨i,hi.trans (mul_comm ..)⟩,?_⟩
    · rw [← hD,add_comm,singleton_add]
      rfl
    · rw [he]
      exact ⟨(hj' u (by simp)).2,(hj' v (by simp)).2⟩

end CoprimeThirds
