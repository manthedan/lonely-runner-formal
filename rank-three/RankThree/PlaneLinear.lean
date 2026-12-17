module

public import RankThree.PlaneLinearCount

/-! Linearity of labels vanishing on plane zero sets. Reserve two independent
positions and any third position, and choose a critical block away from them.
The induced linear form is already determined by the independent pair. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [Fintype G] [AddCommGroup G]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

omit [DecidableEq ι] in
private theorem removed_outside (hd : finrank (ZMod p) G = 2) (y : ι → G) (E : Finset ι)
    (he : E.card ≤ 3) (he' : E.card ≤ 2 ∨ Set.InjOn y ↑E)
    (V : Submodule (ZMod p) G) (hv : finrank (ZMod p) V = 1) :
    (E.filter fun i => y i ∉ V).card ≤ p := by
  have hp := (Fact.out : p.Prime).two_le
  have hle := card_filter_le E (fun i => y i ∉ V)
  rcases he' with h | hi
  · omega
  by_cases hp' : p = 2
  · have hcard : (univ.filter fun x : G => x ∉ V).card = 2 := by
      rw [← Fintype.card_subtype, Fintype.card_subtype_compl (fun x => x ∈ V)]
      rw [Module.card_eq_pow_finrank (K := ZMod p) (V := G),
        Module.card_eq_pow_finrank (K := ZMod p) (V := V), hd, hv, ZMod.card, hp']
      decide
    have hsub : (E.filter fun i => y i ∉ V).card ≤ (univ.filter fun x : G => x ∉ V).card := by
      apply card_le_card_of_injOn y _ (hi.mono (coe_subset.mpr (filter_subset _ _)))
      intro i hie
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hie).2⟩
    omega
  omega

theorem plane_linear (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 3*p-1 ≤ S.card)
    (hline : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      (S.filter fun i => y i ∈ V).card ≤ 2*p-2 ∧ 2*p-1 ≤ (S.filter fun i => y i ∉ V).card)
    (v : ι → ZMod p) (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → ∑ i ∈ I, v i = 0) :
    ∃ a : G →ₗ[ZMod p] ZMod p, ∀ i ∈ S, v i = a (y i) := by
  have hp := (Fact.out : p.Prime).two_le
  have local_rule (E : Finset ι) (hE : E ⊆ S) (h3 : E.card ≤ 3)
      (hinj : E.card ≤ 2 ∨ Set.InjOn y ↑E) :
      ∃ a : G →ₗ[ZMod p] ZMod p, ∀ i ∈ E, v i = a (y i) := by
    have hout (V : Submodule (ZMod p) G) (hv : finrank (ZMod p) V = 1) :
        p-1 ≤ ((S \ E).filter fun i => y i ∉ V).card := by
      have h1 := (hline V hv).2
      have h2 := removed_outside hd y E h3 hinj V hv
      have hsub : S.filter (fun i => y i ∉ V) ⊆
          ((S \ E).filter fun i => y i ∉ V) ∪ (E.filter fun i => y i ∉ V) := by
        intro i hi
        obtain ⟨hi, hv⟩ := mem_filter.mp hi
        by_cases hh : i ∈ E
        · exact mem_union_right _ (mem_filter.mpr ⟨hh, hv⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi, hh⟩, hv⟩)
      have := (card_le_card hsub).trans (card_union_le _ _)
      omega
    obtain ⟨Q, hQ, hc, hn⟩ : ∃ Q ⊆ S \ E, Q.card = 2*p-2 ∧ signedCount p y Q ≠ 0 := by
      have hcard := card_sdiff_of_subset hE
      have hy' : ∀ i ∈ S \ E, y i ≠ 0 := fun i h => hy i (mem_sdiff.mp h).1
      by_cases hsize : 2*p-1 ≤ (S \ E).card
      · exact plane_critical hd (S \ E) y hy' hsize hout
      obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (S \ E).card by omega)
      let W := Submodule.span (ZMod p) {y j}
      have hw : finrank (ZMod p) W = 1 := finrank_span_singleton (hy' j hj)
      apply signedCount_split _ y hy' hd W hw _ (hout W hw)
      have hm : j ∈ (S \ E).filter (fun i => y i ∈ W) :=
        mem_filter.mpr ⟨hj, Submodule.mem_span_singleton_self _⟩
      have := card_pos.mpr (show ((S \ E).filter fun i => y i ∈ W).Nonempty from ⟨j,hm⟩)
      omega
    have hQS := hQ.trans sdiff_subset
    obtain ⟨l, hl⟩ := block_linear Q y v (by rw [hd, hc]; omega) hn
      (fun I hi => hz I (hi.trans hQS))
    refine ⟨l, fun i hi => hl _ _ ?_⟩
    intro I hI heq
    have hni : i ∉ I := fun hm => (mem_sdiff.mp (hQ (hI hm))).2 hi
    have hv := hz (insert i I) (insert_subset (hE hi) (hI.trans hQS))
      (by rw [sum_insert hni, add_comm, heq])
    rwa [sum_insert hni, add_comm] at hv
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < S.card by omega)
  let V := Submodule.span (ZMod p) {y r}
  have hv : finrank (ZMod p) V = 1 := finrank_span_singleton (hy r hr)
  obtain ⟨s, hs'⟩ := card_pos.mp
    ((show 0 < 2*p-1 by omega).trans_le (hline V hv).2)
  obtain ⟨hs', hne⟩ := mem_filter.mp hs'
  have hyne : y r ≠ y s := fun h => hne (h ▸ Submodule.mem_span_singleton_self _)
  have hne' : r ≠ s := fun h => hyne (congrArg y h)
  have hpair : ({r,s} : Finset ι) ⊆ S := insert_subset hr (singleton_subset_iff.mpr hs')
  have hcard := card_pair hne'
  obtain ⟨l, hl⟩ := local_rule _ hpair (by omega) (Or.inl (by omega))
  have hu (l' : G →ₗ[ZMod p] ZMod p) (hr' : v r = l' (y r)) (hs'' : v s = l' (y s)) : l' = l := by
    by_contra h
    have hk := plane_kernel hd (l'-l) (sub_ne_zero.mpr h)
    have hvk : V ≤ (l'-l).ker := by
      unfold V
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker,
        LinearMap.sub_apply, ← hr', ← hl r (by simp), sub_self]
    have heq : V = (l'-l).ker := Submodule.eq_of_le_of_finrank_le hvk (by omega)
    apply hne
    rw [heq, LinearMap.mem_ker, LinearMap.sub_apply, ← hs'', ← hl s (by simp), sub_self]
  refine ⟨l, fun i hi => ?_⟩
  have dup (j : ι) (hj : j ∈ S) (he : y i = y j) : v i = v j := by
    have hle : ({i,j} : Finset ι).card ≤ 2 := by simpa using card_insert_le i ({j} : Finset ι)
    obtain ⟨l', hl'⟩ := local_rule _ (insert_subset hi (singleton_subset_iff.mpr hj))
      (by omega) (Or.inl hle)
    rw [hl' i (by simp), hl' j (by simp), he]
  by_cases hir : y i = y r
  · rw [dup r hr hir, hl r (by simp), hir]
  by_cases his : y i = y s
  · rw [dup s hs' his, hl s (by simp), his]
  have hinj : Set.InjOn y ↑(insert i ({r,s} : Finset ι)) := by
    have hn : i ∉ ({r,s} : Set ι) := by
      simp [show i ≠ r from fun h => hir (congrArg y h), show i ≠ s from fun h => his (congrArg y h)]
    rw [coe_insert, coe_insert, coe_singleton, Set.injOn_insert hn, Set.injOn_pair, Set.image_pair]
    exact ⟨fun h => (hyne h).elim, by simp [hir, his]⟩
  have hc := card_insert_le i ({r,s} : Finset ι)
  obtain ⟨l', hl'⟩ := local_rule _ (insert_subset hi hpair) (by omega) (Or.inr hinj)
  rw [← hu l' (hl' r (by simp)) (hl' s (by simp))]
  exact hl' i (by simp)

end RankThree
