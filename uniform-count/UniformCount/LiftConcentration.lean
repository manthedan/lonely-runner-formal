module

public import UniformCount.Configurations

/-! Full rank with nonconstant lifts (Limits §6). No convergence assumption
is needed for the bound of 2m exceptional positions in a used class. -/

public section
namespace UniformCount
open Finset

theorem lift_concentration {I G V : Type} [DecidableEq I] [AddCommGroup G] [AddCommGroup V]
    {m q : ℕ} (hm : 1 ≤ m) (a : I → G) {ι : ZMod q →+ G} (π : G →+ V)
    (he : π.ker = ι.range) (A : Finset (ZMod q)) (hA : A.card < m)
    (ha : ∀ t : Finset I, t.Nonempty → ∀ c, ∑ i ∈ t, a i = ι c → c ∈ A)
    (C : Finset I) (v : V) (hv : ∀ i ∈ C, π (a i) = v)
    (s : Finset I) (hs : ∑ i ∈ s, π (a i) = 0)
    (hl : m < (s ∩ C).card) (hr : (s ∩ C).card + m ≤ C.card) :
    ∃ W ⊆ C, C.card ≤ W.card + 2*m ∧
      ∀ i ∈ W, ∀ j ∈ W, (m-1).factorial • a i = (m-1).factorial • a j := by
  let b := (m-1).factorial
  let P (e : Switch I) := ∃ i ∈ C, ∃ j ∈ C, e = ⟨{i},{j}⟩ ∧ b • a i ≠ b • a j
  have cost (e) (h : P e) : (e.used.image id).card ≤ 2 := by
    obtain ⟨i,_,j,_,rfl,_⟩ := h
    rw [image_id]
    exact (card_union_le _ _).trans (by simp)
  rcases Switch.hit_or_pack id P cost m with ⟨D,hD,hit⟩ | ⟨E,hd,hp⟩
  · rw [image_id] at hD
    refine ⟨C \ D,sdiff_subset,by have := card_le_card_sdiff_add_card (s := C) (t := D); omega,?_⟩
    intro i hi j hj
    obtain ⟨hi,hi'⟩ := mem_sdiff.mp hi
    obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
    by_contra hne
    exact hit _ ⟨i,hi,j,hj,rfl,hne⟩ (by simp [Switch.used,hi',hj'])
  let D := univ.biUnion fun j => (E j).used
  have hD : D.card ≤ m*2 := by
    apply card_biUnion_le_card_mul _ _ 2 (fun i _ => by simpa using cost _ (hp i)) |>.trans
    simp
  obtain ⟨T,hT,hc⟩ := exists_subset_card_eq
    (show (s ∩ C).card-m ≤ (C \ D).card by
      have := card_le_card_sdiff_add_card (s := C) (t := D)
      omega)
  have htc : T ⊆ C := hT.trans sdiff_subset
  have ne : T.Nonempty := card_pos.mp (by omega)
  have hdis (j) : Disjoint (s \ C ∪ T) (E j).used := by
    have sub : (E j).used ⊆ C := by
      obtain ⟨x,hx,y,hy,h,_⟩ := hp j
      rw [h]
      exact union_subset (singleton_subset_iff.mpr hx) (singleton_subset_iff.mpr hy)
    apply disjoint_union_left.mpr
    exact ⟨disjoint_sdiff.symm.mono_right sub, disjoint_left.mpr fun i hi hj =>
      (mem_sdiff.mp (hT hi)).2 (mem_biUnion.mpr ⟨j,mem_univ _,hj⟩)⟩
  apply (hA.not_ge (Switch.many_marks hm a he A ha E hd ?_ ?_ (s \ C ∪ T)
    (ne.mono subset_union_right) hdis ?_)).elim
  · intro j
    obtain ⟨x,hx,y,hy,h,_⟩ := hp j
    simp [h,Switch.delta,hv _ hx,hv _ hy]
  · intro j
    obtain ⟨x,_,y,_,h,hne⟩ := hp j
    simp only [h,Switch.delta,sum_singleton,smul_sub,ne_eq,sub_eq_zero]
    exact Ne.symm hne
  · have hlft (j) : π (∑ i ∈ (E j).left, a i) = v := by
      obtain ⟨x,hx,y,_,h,_⟩ := hp j
      simp [h,hv _ hx]
    have aux (U : Finset I) (h : U ⊆ C) : ∑ i ∈ U, π (a i) = U.card • v := by
      rw [sum_congr rfl (fun i hi => hv _ (h hi)), sum_const]
    rw [map_add, map_sum, map_sum, sum_union (disjoint_sdiff.symm.mono_right htc),
      aux T htc, sum_congr rfl (fun j _ => hlft j), sum_const, card_univ, Fintype.card_fin,
      add_assoc, ← add_smul, hc, Nat.sub_add_cancel hl.le, add_comm, ← aux _ inter_subset_right,
      sum_inter_add_sum_sdiff]
    exact hs

end UniformCount
