module

public import RankThree.ConcentrationScale

/-! Every sufficiently long subtuple contains a block of the common scale.
This lets us pack just those blocks in the no-wrapping argument. -/

@[expose] public section
namespace RankThree
open Finset

variable {ι : Type} [DecidableEq ι] {p q A b : ℕ}
  {a : ι → ZMod p × ZMod p × ZMod (p*q)} {U : Finset ι}

theorem unit_block (hp : 0 < p) (hq : 0 < q) (hbig : 8*(A+b) ≤ q) (hb : 2*A ≤ b)
    (hAD : ∀ S : Finset ι, A*p ≤ S.card →
      ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, project (a i) = 0)
    (hfree : ∀ t ⊆ U, t.Nonempty → ∑ i ∈ t, a i ≠ 0) (hU : q*p ≤ U.card)
    {u : ZMod q} {R : Finset (Finset ι)}
    (hR : BlockPacking p (fun i => project (a i)) U R)
    (hr : R.card = 2*(A+b)) (hu : ∀ t ∈ R, blockResidue a t = u)
    (I : Finset ι) (hI : I ⊆ U) (hlen : 3*A*p ≤ I.card) :
    ∃ t ⊆ I, t.card = p ∧ (∑ i ∈ t, project (a i)) = 0 ∧ blockResidue a t = u := by
  obtain ⟨B, hB, hrem⟩ := pack_blocks hp _ hAD I
  have hs := hB.near_full (q := 3*A) (m := 0) (by simpa using hlen) hrem
  obtain ⟨T, hT, ht⟩ := exists_subset_card_eq (s := B) (n := 2*A) (by omega)
  have hP := (hB.restrict hT).enlarge hI
  have hcost : (T.biUnion id).card ≤ b*p := by
    rw [hP.covered_card, ht]
    exact Nat.mul_le_mul_right _ hb
  obtain ⟨C, hC, _, _, hc⟩ := pack_with_scale hp hq hbig hAD hfree hU hR hr hu _ hcost
  obtain ⟨D, hsub, hD, hd⟩ := (hP.join hC).extend hp hAD
  have hl := hD.near_full (q := q) (m := 0) (by simpa using hU) hd
  obtain ⟨g, _, hg⟩ := concentration hq (m := A) (by omega) _ _
    (hD.residues_free hp hq hfree) (by omega)
  have hgu : g = u := transfer_value _ hg (subset_union_right.trans hsub) (by omega)
  subst g
  have hn := transfer_count _ hg (subset_union_left.trans hsub)
  obtain ⟨t, h⟩ := card_pos.mp (show 0 < (T.filter (blockResidue a · = u)).card by omega)
  obtain ⟨hTt, he⟩ := mem_filter.mp h
  exact ⟨t, (hB.restrict hT).subset t hTt, hP.size t hTt, hP.zero t hTt, he⟩

/-- Only a unit modulo q is needed. Its integer representative need not
be invertible modulo p·q. -/
def normalizedLabel (a : ι → ZMod p × ZMod p × ZMod (p*q)) (u : ZMod q) (i : ι) :
    ZMod (p*q) :=
  (u⁻¹).val • (a i).2.2

omit [DecidableEq ι] in
theorem normalizedLabel_sum (hp : 0 < p) (hq : 0 < q) {u : ZMod q} (hu : IsUnit u)
    (I : Finset ι) (hz : ∑ i ∈ I, project (a i) = 0)
    (s : ℕ) (he : blockResidue a I = s • u) :
    ∑ i ∈ I, normalizedLabel a u i = ((p*s : ℕ) : ZMod (p*q)) := by
  have : NeZero q := ⟨hq.ne'⟩
  have hsu : (u⁻¹).val • blockResidue a I = (s : ZMod q) := by
    rw [he, smul_comm, nsmul_eq_mul (u⁻¹).val, ZMod.natCast_zmod_val,
      ZMod.inv_mul_of_unit _ hu, nsmul_eq_mul, mul_one]
  have h := congrArg (kernelInclusion p q) hsu
  rw [map_nsmul, kernelInclusion_blockResidue hp hq I hz, kernelInclusion_natCast] at h
  unfold normalizedLabel
  rw [sum_nsmul, ← Prod.snd_sum, ← Prod.snd_sum]
  exact congrArg (fun z => z.2.2) h

/-- Normalize the original labels while preserving zero-sum-freeness
on all nonempty projected zero sums. -/
theorem normalized_scale (hp : 0 < p) (hq : 0 < q) (hbig : 8*(A+b) ≤ q) (hb : 2*A ≤ b)
    (hAD : ∀ S : Finset ι, A*p ≤ S.card →
      ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, project (a i) = 0)
    (hfree : ∀ t ⊆ U, t.Nonempty → ∑ i ∈ t, a i ≠ 0) (hU : q*p ≤ U.card) :
    ∃ c : ι → ZMod (p*q),
      (∀ I ⊆ U, (∑ i ∈ I, project (a i)) = 0 → I.Nonempty → (∑ i ∈ I, c i) ≠ 0) ∧
      (∀ I ⊆ U, (∑ i ∈ I, project (a i)) = 0 → I.Nonempty → I.card ≤ b*p →
        ∃ s : ℕ, 1 ≤ s ∧ s ≤ 3*(A+b) ∧ (∑ i ∈ I, c i) = ↑(p*s)) ∧
      (∀ I ⊆ U, 3*A*p ≤ I.card →
        ∃ t ⊆ I, t.card = p ∧ (∑ i ∈ t, project (a i)) = 0 ∧ ∑ i ∈ t, c i = ↑p) := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u, hu, R, hR, hr, hru⟩ := scale_reserve hp hq hbig hAD hfree hU
  refine ⟨normalizedLabel a u, ?_, ?_, ?_⟩
  · intro I hI hz hne hzero
    let s := (blockResidue a I * u⁻¹).val
    have hs : s < q := ZMod.val_lt _
    have he : blockResidue a I = s • u := by
      rw [nsmul_eq_mul]
      unfold s
      rw [ZMod.natCast_zmod_val, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]
    rw [normalizedLabel_sum hp hq hu I hz s he, ZMod.natCast_eq_zero_iff] at hzero
    have hs0 := Nat.eq_zero_of_dvd_of_lt (Nat.dvd_of_mul_dvd_mul_left hp hzero) hs
    apply hfree I hI hne
    rw [← kernelInclusion_blockResidue hp hq I hz, he, hs0, zero_smul, map_zero]
  · intro I hI hz hne hlen
    obtain ⟨C, hC, _, _, hc⟩ := pack_with_scale hp hq hbig hAD hfree hU hR hr hru I hlen
    obtain ⟨s, hs, hs', he⟩ := small_weight hp hq hfree hu hI hne hz hC hc
    exact ⟨s, hs, hs', normalizedLabel_sum hp hq hu I hz s he⟩
  · intro I hI hlen
    obtain ⟨t, ht, hc, hz, he⟩ := unit_block hp hq hbig hb hAD hfree hU hR hr hru I hI hlen
    refine ⟨t, ht, hc, hz, ?_⟩
    simpa using normalizedLabel_sum hp hq hu t hz 1 (by simpa using he)

end RankThree
