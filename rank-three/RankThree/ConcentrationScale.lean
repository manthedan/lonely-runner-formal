module

public import RankThree.ConcentrationBlocks

/-! Uniformly bounded positive weights of short projected zero sums. -/

public section
namespace RankThree
open Finset

variable {ι : Type} [DecidableEq ι] {p q A b : ℕ}
  {a : ι → ZMod p × ZMod p × ZMod (p*q)} {S : Finset ι}

/-- Too large a weight would give a zero sum by adjoining enough of the
disjoint blocks whose residue is u. -/
theorem small_weight (hp : 0 < p) (hq : 0 < q)
    (hfree : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0)
    {u : ZMod q} (hu : IsUnit u) {I : Finset ι} (hI : I ⊆ S) (hne : I.Nonempty)
    (hz : ∑ i ∈ I, project (a i) = 0)
    {C : Finset (Finset ι)} (hC : BlockPacking p (fun i => project (a i)) (S \ I) C)
    {M : ℕ} (hc : q ≤ (C.filter (blockResidue a · = u)).card + M) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ M ∧ blockResidue a I = s • u := by
  have : NeZero q := ⟨hq.ne'⟩
  let s := (blockResidue a I * u⁻¹).val
  have hs : s < q := ZMod.val_lt _
  have he : blockResidue a I = s • u := by
    rw [nsmul_eq_mul]
    unfold s
    rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
  refine ⟨s, ?_, ?_, he⟩
  · by_contra! h
    apply hfree I hI hne
    rw [← kernelInclusion_blockResidue hp hq I hz, he, show s = 0 by omega,
      zero_smul, map_zero]
  · by_contra! h
    obtain ⟨D, hD, hd⟩ := exists_subset_card_eq
      (s := C.filter (blockResidue a · = u)) (n := q-s) (by omega)
    have hpack := hC.restrict (hD.trans (filter_subset _ _))
    have hsum : ∑ t ∈ D, blockResidue a t = (q-s) • u := by
      rw [sum_congr rfl (show ∀ t ∈ D, blockResidue a t = u from
        fun t ht => (mem_filter.mp (hD ht)).2), sum_const, hd]
    have hzero : q • u = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    apply hfree (I ∪ D.biUnion id) (union_subset hI (hpack.covered.trans sdiff_subset))
      (hne.mono subset_union_left)
    rw [sum_union (disjoint_sdiff.mono_right hpack.covered),
      ← kernelInclusion_blockResidue hp hq I hz, ← hpack.sum_residues hp hq, ← map_add,
      he, hsum, ← add_smul, Nat.add_sub_of_le hs.le, hzero, map_zero]

/-- Section 2, equation (1), before multiplying the last coordinates by an
integer inverse of u. The unit is chosen once for the entire tuple. -/
theorem common_scale (hp : 0 < p) (hq : 0 < q) (hbig : 8*(A+b) ≤ q)
    (hAD : ∀ U : Finset ι, A*p ≤ U.card →
      ∃ t ⊆ U, t.card = p ∧ ∑ i ∈ t, project (a i) = 0)
    (hfree : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, a i ≠ 0) (hS : q*p ≤ S.card) :
    ∃ u : ZMod q, IsUnit u ∧ ∀ I ⊆ S, I.Nonempty → I.card ≤ b*p →
      ∑ i ∈ I, project (a i) = 0 →
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3*(A+b) ∧ blockResidue a I = s • u := by
  obtain ⟨u, hu, R, hR, hr, hru⟩ := scale_reserve hp hq hbig hAD hfree hS
  refine ⟨u, hu, ?_⟩
  intro I hI hne hlen hz
  obtain ⟨C, hC, _, _, hc⟩ := pack_with_scale hp hq hbig hAD hfree hS hR hr hru I hlen
  exact small_weight hp hq hfree hu hI hne hz hC hc

end RankThree
