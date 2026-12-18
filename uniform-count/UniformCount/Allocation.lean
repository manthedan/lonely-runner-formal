module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Allocate prescribed counts from disjoint classes. The embedding for
each class assigns a distinct position to every request for that class. -/

public section
namespace UniformCount
open Finset
variable {I J P : Type} [DecidableEq P] [Fintype I] [Fintype J]

theorem allocate (C : I → Finset P) (hd : Pairwise (Function.onFun Disjoint C))
    (d : J → I → ℕ) (hs : ∀ i, ∑ j, d j i ≤ (C i).card) :
    ∃ E : J → Finset P, Pairwise (Function.onFun Disjoint E) ∧
      (∀ j, E j ⊆ univ.biUnion C) ∧ (∀ j, (∃ i, 0 < d j i) → (E j).Nonempty) ∧
      ∀ {W : Type} [AddCommGroup W] (v : P → W) (c : I → W), (∀ i, ∀ p ∈ C i, v p = c i) →
        ∀ j, ∑ p ∈ E j, v p = ∑ i, d j i • c i := by
  classical
  have emb (i) : Nonempty ((Σ j, Fin (d j i)) ↪ C i) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_sigma] using hs i)
  let f (i) := (emb i).some
  let g (j : J) (i : I) : Fin (d j i) ↪ P :=
    ⟨fun t => (f i ⟨j,t⟩).val,fun x y h => by
      have he := (f i).injective (Subtype.ext h : f i ⟨j,x⟩ = f i ⟨j,y⟩)
      exact eq_of_heq (Sigma.mk.inj he).2⟩
  let R (j : J) (i : I) := univ.map (g j i)
  have sub (j i) : R j i ⊆ C i := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    exact (f i ⟨j,x⟩).property
  let E (j : J) := univ.biUnion (R j)
  refine ⟨E,?_,fun j => biUnion_subset.mpr fun i _ => (sub j i).trans
    (subset_biUnion_of_mem _ (mem_univ _)),?_,?_⟩
  · intro j k hjk
    refine (disjoint_biUnion_left ..).mpr fun i _ => (disjoint_biUnion_right ..).mpr fun l _ => ?_
    by_cases he : i = l
    · subst l
      apply disjoint_left.mpr
      intro p hp hq
      obtain ⟨x,_,rfl⟩ := mem_map.mp hp
      obtain ⟨y,_,h⟩ := mem_map.mp hq
      exact hjk (congrArg Sigma.fst ((f i).injective
        (Subtype.ext h.symm : f i ⟨j,x⟩ = f i ⟨k,y⟩)))
    exact (hd he).mono (sub j i) (sub k l)
  · rintro j ⟨i,hi⟩
    have h : (R j i).Nonempty := card_pos.mp (by simpa [R] using hi)
    exact h.mono (subset_biUnion_of_mem _ (mem_univ i))
  intro W _ v c hv j
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint (R j) :=
    fun i _ l _ hil => (hd hil).mono (sub j i) (sub j l)
  unfold E
  rw [sum_biUnion dis]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_congr rfl (fun p hp => hv i p (sub j i hp)),sum_const]
  simp [R]

end UniformCount
