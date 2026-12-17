module

public import CoprimeThirds.Imprimitive
public import CoprimeThirds.Types

/-! # The arithmetic form of the block criterion

Partition the multiset of cycles, counting repeated lengths separately.
Starting from a system of blocks we can enlarge the block size to the
gcd of the cell sums. Conversely a proper grouping satisfying the
divisibilities already forces that gcd to be a proper divisor above one.
-/

@[expose] public section
namespace CoprimeThirds
open Equiv Multiset

namespace Imprimitive
variable {s : Multiset ℕ} {D : Multiset (Multiset ℕ)} {b : ℕ}

lemma sum_bound (h : ∀ x ∈ s, 0 < x ∧ b ∣ x) : s.card * b ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x t ih =>
    obtain ⟨hx,hd⟩ := h x (mem_cons_self ..)
    rw [card_cons,sum_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (Nat.le_of_dvd hx hd) (ih fun _ hy => h _ (mem_cons_of_mem hy))

lemma more_than_one (hd : D.card < D.join.card) : ∃ t ∈ D, 1 < t.card := by
  by_contra! hh
  rw [card_join] at hd
  have h := sum_map_le_sum_map Multiset.card (fun _ => 1) hh
  exact hd.not_ge (by simpa using h)

lemma partition_of_cells (hg : s.gcd = 1) (hb : 1 < b) (hlt : b < s.sum)
    (hd : D.join = s) (hc : ∀ t ∈ D, Cell b t) : CellPartition s D := by
  have hp (t : Multiset ℕ) (ht : t ∈ D) : 0 < t.card := by
    obtain ⟨u,hu,he,_⟩ := hc t ht
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_zero] at he
    exact (Nat.mul_pos hu (by omega : 0 < b)).ne he
  have hb' : b ∣ (D.map Multiset.sum).gcd := by
    apply Multiset.dvd_gcd.mpr
    intro a ha
    obtain ⟨t,ht,rfl⟩ := mem_map.mp ha
    obtain ⟨u,_,he,_⟩ := hc t ht
    rw [he]
    exact dvd_mul_left ..
  refine ⟨hd,?_,?_,?_⟩
  · by_contra! h
    rcases (show D.card = 0 ∨ D.card = 1 by omega) with h|h
    · rw [← hd,card_eq_zero.mp h,join_zero,sum_zero] at hlt
      omega
    obtain ⟨t,rfl⟩ := card_eq_one.mp h
    rw [singleton_join] at hd
    subst t
    obtain ⟨u,_,he,hu⟩ := hc s (by simp)
    have : u ∣ s.gcd := Multiset.dvd_gcd.mpr fun x hx => (hu x hx).2
    rw [hg] at this
    rw [Nat.eq_one_of_dvd_one this,one_mul] at he
    omega
  · have hex : ∃ t ∈ D, 1 < t.card := by
      by_contra! hh
      have hdiv : b ∣ s.gcd := by
        apply Multiset.dvd_gcd.mpr
        intro x hx
        rw [← hd,mem_join] at hx
        obtain ⟨t,ht,hx⟩ := hx
        obtain ⟨z,rfl⟩ := card_eq_one.mp (le_antisymm (hh t ht) (hp t ht))
        obtain ⟨u,_,he,_⟩ := hc _ ht
        rw [mem_singleton.mp hx,← sum_singleton z,he]
        exact dvd_mul_left ..
      rw [hg] at hdiv
      exact hb.ne' (Nat.eq_one_of_dvd_one hdiv)
    rw [← hd,card_join]
    simpa using (Multiset.sum_lt_sum (s := D) (f := fun _ => 1) (g := Multiset.card) hp hex)
  · intro t ht
    obtain ⟨u,_,he,hu⟩ := hc t ht
    refine ⟨hp t ht,fun x hx => ?_⟩
    have hg' : (D.map Multiset.sum).gcd ∣ t.sum := Multiset.gcd_dvd (mem_map.mpr ⟨t,ht,rfl⟩)
    apply (Nat.div_dvd_div_left hg' hb').trans
    rw [he,Nat.mul_div_cancel _ (show 0 < b by omega)]
    exact (hu x hx).2

lemma cells_of_partition (hp : ∀ x ∈ s, 0 < x) (h : CellPartition s D) :
    let b := (D.map Multiset.sum).gcd
    1 < b ∧ b < s.sum ∧ ∀ t ∈ D, Cell b t := by
  obtain ⟨hd,hl,hu,hm⟩ := h
  let b := (D.map Multiset.sum).gcd
  have ht (t : Multiset ℕ) (h : t ∈ D) : 0 < t.sum ∧ b ∣ t.sum := by
    have hall (x : ℕ) (hx : x ∈ t) : 0 < x := hp x (hd ▸ mem_join.mpr ⟨t,h,hx⟩)
    have hh := sum_bound (s := t) (b := 1) (fun x hx => ⟨hall x hx,one_dvd x⟩)
    have := (hm t h).1
    exact ⟨by omega,Multiset.gcd_dvd (mem_map.mpr ⟨t,h,rfl⟩)⟩
  have hcell (t : Multiset ℕ) (h : t ∈ D) : Cell b t := by
    obtain ⟨hpos,hdiv⟩ := ht t h
    exact ⟨t.sum / b,Nat.div_pos (Nat.le_of_dvd hpos hdiv) (Nat.pos_of_dvd_of_pos hdiv hpos),
      (Nat.div_mul_cancel hdiv).symm,fun x hx =>
        ⟨hp x (hd ▸ mem_join.mpr ⟨t,h,hx⟩),(hm t h).2 x hx⟩⟩
  have hb : 1 < b := by
    obtain ⟨t,hh,hc⟩ := more_than_one (D := D) (by rwa [hd])
    obtain ⟨u,hpos,he,hx⟩ := hcell t hh
    have hle := sum_bound hx
    rw [he,mul_comm u] at hle
    exact hc.trans_le (Nat.le_of_mul_le_mul_right hle hpos)
  refine ⟨hb,?_,hcell⟩
  have hle : (D.map Multiset.sum).card * b ≤ (D.map Multiset.sum).sum := by
    apply sum_bound
    intro x hx
    obtain ⟨t,ht',rfl⟩ := mem_map.mp hx
    exact ht t ht'
  rw [card_map,← sum_join,hd] at hle
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left (by omega : 0 < b) hl) hle

end Imprimitive
end CoprimeThirds
