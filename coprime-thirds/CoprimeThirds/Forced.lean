module

public import CoprimeThirds.ForcedBlocks
public import CoprimeThirds.ForcedCommutator
public import CoprimeThirds.Multiples

/-! # Two transitive members are necessary at equality

A single transitive member would have to realize all three partitions
with two equal parts r, for r = 3, q, 6. The first two force primitivity.
The last supplies a permutation of small support, so the first and last
together force the whole alternating group.
-/

@[expose] public section
namespace CoprimeThirds.CoverLower
open Equiv Finset Forced
open scoped Classical

variable {n q : ℕ} [NeZero n] {C : Finset (Subgroup (alternatingGroup (Fin n)))}

/-- The obstruction only needs six small nonzero sizes and their complements. -/
theorem two_transitive (ho : Odd n) (hq : q.Prime) (h5 : 5 ≤ q)
    (hn : 441 + 2*q + q*(2*q+1) ≤ n) (hC : NormalCover C)
    (hm : multiples n 3 ∪ multiples n q ⊆ insert 0 (missed C)) :
    2 ≤ #(transitive C) := by
  by_contra! h
  obtain ⟨H,hH⟩ := transitive_nonempty ho hC
  have hmem (x : ℕ) (hx : 0 < x) (hlt : x < n) (hd : 3 ∣ x ∨ q ∣ x) :
      (x : ZMod n) ∈ missed C := by
    have hv : (x : ZMod n).val = x := ZMod.val_natCast_of_lt hlt
    have hnz : (x : ZMod n) ≠ 0 := by
      intro he
      rw [he,ZMod.val_zero] at hv
      omega
    exact (mem_insert.mp (hm (by simpa [multiples,hv] using hd))).resolve_left hnz
  have hrot (r : ℕ) (hr : 2 ≤ r) (hrn : 2*r+2 ≤ n) (hd : 3 ∣ r ∨ q ∣ r) :
      ∃ σ ∈ ambient H, ∃ S, Rotation σ S r := by
    have h1 := hmem r (by omega) (by omega) hd
    have h2 := hmem (2*r) (by omega) (by omega) (hd.imp (dvd_mul_of_dvd_right · _)
      (dvd_mul_of_dvd_right · _))
    have h3 : ((n - 2*r : ℕ) : ZMod n) ∈ missed C := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self,zero_sub]
      exact symmetric C _ h2
    obtain ⟨K,hK,σ,hσ,hparts⟩ := realize_three ho hC (by omega) h3 h1 h1
    have he := card_le_one.mp (show #(transitive C) ≤ 1 by omega) _ hK _ hH
    subst K
    exact ⟨σ,hσ,rotation hr hrn hparts⟩
  obtain ⟨σ,hσ,S,h3⟩ := hrot 3 (by decide) (by omega) (.inl (dvd_refl _))
  obtain ⟨τ,hτ,T,hq'⟩ := hrot q (by omega) (by omega) (.inr (dvd_refl _))
  obtain ⟨υ,hυ,U,h6⟩ := hrot 6 (by decide) (by omega) (.inl (by decide))
  obtain ⟨hHC,ht⟩ := mem_filter.mp hH
  have hp := Forced.primitive ht ho hq h5 (by omega) hσ hτ h3 hq'
  obtain ⟨hne,hc⟩ := h6.small ho (by omega)
  exact proper (hC.1 H hHC) (contains_alternating hp (by omega) hσ h3
    ((ambient H).pow_mem hυ U.card) hne hc)

/-- Missing sizes contained in the extremal union suffice for the exact
lower bound. Equality in the inclusion forces the second transitive member. -/
theorem union_lower (ho : Odd n) (hq : q.Prime) (h5 : 5 ≤ q) (h3 : 3 ∣ n)
    (hqn : q ∣ n) (hn : 441 + 2*q + q*(2*q+1) ≤ n) (hC : NormalCover C)
    (hm : missed C ⊆ multiples n 3 ∪ multiples n q) :
    n / 3 - n / (3*q) + 2 ≤ #C := by
  have hs : insert 0 (missed C) ⊆ multiples n 3 ∪ multiples n q :=
    insert_subset (by simp [multiples]) hm
  have hu := (two_factors_result h3 hqn Nat.prime_three hq (by omega)).2.2
  have hle : n / (3*q) ≤ n / 3 := by
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  have hcount := size C
  have hdiv := Nat.mul_div_cancel' h3
  have hi := card_insert_of_notMem (zero_not_mem C)
  by_cases he : multiples n 3 ∪ multiples n q ⊆ insert 0 (missed C)
  · have := two_transitive ho hq h5 hn hC he
    have := card_le_card hs
    omega
  · have := card_lt_card (show insert 0 (missed C) ⊂ multiples n 3 ∪ multiples n q from ⟨hs,he⟩)
    have := card_pos.mpr (transitive_nonempty ho hC)
    omega

end CoprimeThirds.CoverLower
