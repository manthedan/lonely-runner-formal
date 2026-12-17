module

public import CoprimeThirds.CoverLowerParts

/-! # The intransitive sizes of a normal cover

Choose the orbit of point zero for each intransitive member. Discard its
size and complementary size from the nonzero residues. This construction
works for arbitrary proper subgroups, including nonmaximal ones.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.CoverLower
open Equiv Finset MulAction
open scoped Classical

variable {n : ℕ} [NeZero n] {C : Finset (Subgroup (alternatingGroup (Fin n)))}
    {H : Subgroup (alternatingGroup (Fin n))}

def Trans (H : Subgroup (alternatingGroup (Fin n))) :=
  IsPretransitive (ambient H) (Fin n)

def transitive (C : Finset (Subgroup (alternatingGroup (Fin n)))) :=
  C.filter Trans

def points (H : Subgroup (alternatingGroup (Fin n))) : Finset (Fin n) :=
  (MulAction.orbit (ambient H) (0 : Fin n)).toFinset

lemma points_pos (H : Subgroup (alternatingGroup (Fin n))) : 0 < #(points H) := by
  exact card_pos.mpr ⟨0,Set.mem_toFinset.mpr (mem_orbit_self _)⟩

lemma points_lt (ht : ¬ Trans H) : #(points H) < n := by
  have h : points H ≠ univ := by
    intro hu
    apply ht
    rw [Trans,isPretransitive_iff_orbit_eq_univ (0 : Fin n)]
    have hh := coe_eq_univ.mpr hu
    rwa [points,Set.coe_toFinset] at hh
  simpa only [card_univ,Fintype.card_fin] using card_lt_card (ssubset_univ_iff.mpr h)

lemma orbit_parts {σ : Perm (Fin n)} (ht : ¬ Trans H) (hσ : σ ∈ ambient H) :
    ∃ a b : Multiset ℕ, σ.partition.parts = a+b ∧ a.sum = #(points H) ∧
      b.sum = n-#(points H) ∧ 0 < a.card ∧ 0 < b.card := by
  have hi (x : Fin n) : σ x ∈ points H ↔ x ∈ points H := by
    let g : ambient H := ⟨σ,hσ⟩
    rw [points,Set.mem_toFinset,Set.mem_toFinset]
    change g • x ∈ MulAction.orbit (ambient H) (0 : Fin n) ↔ _
    refine ⟨fun hx => ?_,mem_orbit_of_mem_orbit g⟩
    simpa using mem_orbit_of_mem_orbit g⁻¹ hx
  obtain ⟨a,b,he,ha,hb⟩ := split_parts hi
  refine ⟨a,b,he,ha,hb,?_,?_⟩
  · by_contra! h
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h),Multiset.sum_zero] at ha
    exact (points_pos H).ne ha
  · by_contra! h
    rw [Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h),Multiset.sum_zero] at hb
    have := points_lt ht
    omega

/-- A full cycle cannot respect the selected proper orbit. -/
lemma transitive_nonempty (ho : Odd n) (hC : NormalCover C) : (transitive C).Nonempty := by
  obtain ⟨H,hH,σ,hσ,hs⟩ := covered ho hC (s := {n}) (by simp)
    (by simpa using ho.pos) (by simp)
  refine ⟨H,mem_filter.mpr ⟨hH,?_⟩⟩
  by_contra ht
  obtain ⟨a,b,he,_,_,ha,hb⟩ := orbit_parts ht hσ
  have hk := congrArg Multiset.card (he.symm.trans hs)
  rw [Multiset.card_add,Multiset.card_singleton] at hk
  omega

def pair (H : Subgroup (alternatingGroup (Fin n))) : Finset (ZMod n) :=
  {↑(#(points H)), -↑(#(points H))}

def missed (C : Finset (Subgroup (alternatingGroup (Fin n)))) : Finset (ZMod n) :=
  univ \ insert 0 ((C.filter fun H => ¬ Trans H).biUnion pair)

lemma zero_not_mem (C : Finset (Subgroup (alternatingGroup (Fin n)))) : 0 ∉ missed C := by
  simp [missed]

lemma symmetric (C : Finset (Subgroup (alternatingGroup (Fin n)))) : Symmetric (missed C) := by
  intro x hx
  obtain ⟨_,h⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  intro hy
  apply h
  rcases mem_insert.mp hy with hzero|hy
  · exact mem_insert.mpr (.inl (neg_eq_zero.mp hzero))
  obtain ⟨H,hH,hp⟩ := mem_biUnion.mp hy
  refine mem_insert.mpr (.inr (mem_biUnion.mpr ⟨H,hH,?_⟩))
  simp only [pair,mem_insert,mem_singleton] at hp ⊢
  exact hp.elim (fun e => Or.inr (neg_eq_iff_eq_neg.mp e)) (fun e => Or.inl (neg_inj.mp e))

/-- Keep the number of transitive members explicit in the count. -/
lemma size (C : Finset (Subgroup (alternatingGroup (Fin n)))) :
    n + 2 * #(transitive C) ≤ #(missed C) + 2 * #C + 1 := by
  let D := C.filter fun H => ¬ Trans H
  have hp (H : Subgroup (alternatingGroup (Fin n))) : #(pair H) ≤ 2 := by
    exact (card_insert_le _ _).trans (by rw [card_singleton])
  have hU : #(D.biUnion pair) ≤ 2 * #D := by
    apply card_biUnion_le.trans
    simpa [mul_comm] using sum_le_sum (s := D) (fun H _ => hp H)
  have ht : #(transitive C) + #D = #C := card_filter_add_card_filter_not Trans
  have hi := card_insert_le (0 : ZMod n) (D.biUnion pair)
  have hc : #(missed C) + #(insert 0 (D.biUnion pair)) = n := by
    simpa only [missed,D,card_univ,ZMod.card] using card_sdiff_add_card_eq_card
      (subset_univ (insert 0 (D.biUnion pair)))
  omega

end CoprimeThirds.CoverLower
