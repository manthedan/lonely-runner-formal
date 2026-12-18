module

public import UniformCount.LatticeRound
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith

/-! Filling with prescribed arms in Groups §2. The integer counts are
chosen before the pool. The argument works in either the vector or the
lifted group and for any preimage of the specified site. -/

public section
namespace UniformCount.Columns
open Finset Switch

variable {I J P G Λ : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [DecidableEq P] [AddCommGroup G] [AddCommGroup Λ]

theorem filler (tag : P → I) (S D L : Finset P) (hl : L ⊆ D) (_hd : D ⊆ S)
    (u : I → ℤ) (hs : ∀ i, D.card < u i ∧ u i + D.card ≤ counts tag S i) :
    ∃ F ⊆ S \ D, F.Nonempty ∧ counts tag (F ∪ L) = u := by
  classical
  let C i := (S \ D).filter fun p => tag p = i
  let d i := (u i - counts tag L i).toNat
  have hsize (i) : counts tag L i ≤ D.card := by
    unfold counts; exact_mod_cast (card_filter_le ..).trans (card_le_card hl)
  have hpos (i) : 0 < d i := by unfold d; have := hsize i; have := hs i; omega
  have supply (i) : d i ≤ (C i).card := by
    have sub : (S.filter fun p => tag p = i) ⊆ C i ∪ D := by unfold C; grind
    have h := (card_le_card sub).trans (card_union_le ..)
    have h' := (hs i).2
    unfold d counts at *
    omega
  have hdis : Pairwise (Function.onFun Disjoint C) := fun _ _ hij =>
    disjoint_left.mpr fun _ h h' => hij ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
  obtain ⟨E,_,he,hne,hval⟩ := allocate C hdis (fun (_ : Unit) i => d i) (by simpa)
  have sub : E () ⊆ S \ D := (he ()).trans (biUnion_subset.mpr (fun _ _ => filter_subset ..))
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨E (),sub,hne () ⟨i,hpos i⟩,?_⟩
  funext j
  let c (i : I) : ℤ := if i = j then 1 else 0
  have h := hval (fun p => c (tag p)) c (fun i p hp => congrArg c (mem_filter.mp hp).2) ()
  have hcnt : counts tag (E ()) j = (d j : ℤ) := by
    simpa [counts,c,← sum_filter,mul_ite] using h
  have hdis' : Disjoint (E ()) L := disjoint_sdiff.symm.mono sub hl
  have hsum : counts tag (E () ∪ L) j = counts tag (E ()) j + counts tag L j := by
    unfold counts
    rw [filter_union,card_union_of_disjoint (hdis'.mono (filter_subset ..) (filter_subset ..)),
      Nat.cast_add]
  rw [hsum,hcnt]
  have := hpos j
  unfold d at *
  omega

omit [DecidableEq I] [Nonempty I] in
theorem lift_pool [Fintype J] (a : P → G) (K : AddSubgroup G)
    (E : J → Switch P) (hd : Pairwise (fun i j => Disjoint (E i).used (E j).used))
    (cover : ∀ x ∈ K, ∃ T : Finset J, ∑ j ∈ T, delta a (E j) = x)
    (F : Finset P) (hne : F.Nonempty) (hf : ∀ i ∈ F, i ∉ univ.biUnion fun j => (E j).used)
    (g : G) (h : QuotientAddGroup.mk' K (∑ i ∈ F ∪ univ.biUnion (fun j => (E j).left), a i) =
      QuotientAddGroup.mk' K g) : ∃ T : Finset P, T.Nonempty ∧ ∑ i ∈ T, a i = g := by
  classical
  have hdis (j) : Disjoint F (E j).used := disjoint_left.mpr fun i hi hj =>
    (hf i hi) (mem_biUnion.mpr ⟨j,mem_univ j,hj⟩)
  have hl : (↑(univ : Finset J) : Set J).PairwiseDisjoint fun j => (E j).left :=
    fun _ _ _ _ hij => (hd hij).mono subset_union_left subset_union_left
  rw [sum_union ((disjoint_biUnion_right ..).mpr fun j _ => (hdis j).mono_right subset_union_left),
    sum_biUnion hl] at h
  let b := (∑ i ∈ F, a i) + ∑ j, ∑ i ∈ (E j).left, a i
  have hk : g-b ∈ K := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change QuotientAddGroup.mk' K (g-b) = 0
    rw [map_sub,sub_eq_zero]; exact h.symm
  obtain ⟨R,hR⟩ := cover _ hk
  obtain ⟨T,ht,he⟩ := realize a E hd F hne hdis R
  exact ⟨T,ht,he.trans (by rw [hR]; exact add_sub_cancel ..)⟩

theorem realize_site [Fintype J] (tag : P → I) (l : I → Λ) (a : P → G)
    (S : Finset P) (K : AddSubgroup G) (f : Λ →+ G ⧸ K)
    (h : ∀ p ∈ S, f (l (tag p)) = QuotientAddGroup.mk' K (a p))
    (E : J → Switch P) (hd : Pairwise (fun i j => Disjoint (E i).used (E j).used))
    (cover : ∀ x ∈ K, ∃ T : Finset J, ∑ j ∈ T, delta a (E j) = x)
    (u : I → ℤ) (g : G) (hg : f (eval l u) = QuotientAddGroup.mk' K g)
    (hpool : (univ.biUnion fun j => (E j).used) ⊆ S)
    (hslack : ∀ i, let d := (univ.biUnion fun j => (E j).used).card
      d < u i ∧ u i + d ≤ counts tag S i) :
    ∃ T : Finset P, T.Nonempty ∧ ∑ i ∈ T, a i = g := by
  classical
  let L := univ.biUnion fun j => (E j).left
  have hl : L ⊆ univ.biUnion fun j => (E j).used :=
    biUnion_mono fun _ _ => subset_union_left
  obtain ⟨F,hF,hne,hcnt⟩ := filler tag _ _ L hl hpool u hslack
  refine lift_pool a K E hd cover F hne (fun _ hi => (mem_sdiff.mp (hF hi)).2) g ?_
  have hs := union_subset (hF.trans sdiff_subset) (hl.trans hpool)
  rw [← hcnt,count_sum,map_sum,sum_congr rfl (fun i hi => h i (hs hi)),← map_sum] at hg
  exact hg

end UniformCount.Columns
