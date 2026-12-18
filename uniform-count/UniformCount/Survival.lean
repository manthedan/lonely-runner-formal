module

public import UniformCount.Incidence
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A simultaneous, finite version of the survival assertion in Limits
(9). Work in unscaled lattice coordinates. One unit of capacity can be
removed arbitrarily, with at most one further position lost per type. -/

public section
namespace UniformCount.Columns
open Finset

variable {I G V Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  [AddCommGroup V] [AddCommGroup Λ] {n r q : ℕ}

theorem survival (hn : 0 < n) (a : Fin r → G) (ι : ZMod q →+ G) (π : G →+ V)
    (he : π.ker = ι.range) (A : Finset (ZMod q)) (δ : ℝ)
    (ha : ∀ U : Finset (Fin r), (r:ℝ)-U.card ≤ δ →
      ∀ c ∈ A, ∃ T ⊆ U, T.Nonempty ∧ ∑ p ∈ T, a p = ι c)
    (hfree : ∀ T : Finset (Fin r), T.Nonempty → ∑ p ∈ T, π (a p) = 0 → n < T.card)
    (S : Finset (Fin r)) (tag : Fin r → I) (l : I → Λ)
    (K : AddSubgroup G) (f : Λ →+ G ⧸ K)
    (hf : ∀ p ∈ S, f (l (tag p)) = QuotientAddGroup.mk' K (a p))
    (w : I → ℝ) (hw : ∀ i, (n:ℝ)*w i ≤ counts tag S i)
    (hmass : (r:ℝ) + n + Fintype.card I ≤ δ + n * ∑ i, w i)
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i < w i) (hcost : ∑ i, t i ≤ 1)
    (c : ZMod q) (hc : c ∈ A) :
    ∃ u : I → ℤ, (∀ i, 0 ≤ u i ∧ (u i:ℝ) < n*(w i-t i)) ∧
      n < ∑ i, u i ∧ f (eval l u) = QuotientAddGroup.mk' K (ι c) := by
  classical
  have hn' : (0:ℝ) < n := by positivity
  let d i := (n:ℝ)*(w i-t i)
  let C i := S.filter fun p => tag p = i
  have pick (i) : ∃ E ⊆ C i, ((E.card:ℝ) < d i) ∧ d i ≤ E.card+1 := by
    have hi : 0 < d i := mul_pos hn' (sub_pos.mpr (ht i).2)
    have h : d i ≤ (C i).card := by
      have h' : (n:ℝ)*w i ≤ (C i).card := by simpa [C,counts] using hw i
      exact (mul_le_mul_of_nonneg_left (sub_le_self _ (ht i).1) hn'.le).trans h'
    have hle := Nat.ceil_le.mpr h
    obtain ⟨E,hE,hsize⟩ := exists_subset_card_eq (show ⌈d i⌉₊-1 ≤ (C i).card by omega)
    refine ⟨E,hE,?_,?_⟩
    · by_contra! hbad
      have := Nat.ceil_le.mpr hbad
      have hpos : 0 < ⌈d i⌉₊ := Nat.ceil_pos.mpr hi
      omega
    · exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈d i⌉₊ ≤ E.card+1 by omega))
  choose E hE hlt hle using pick
  have dis : (↑(univ : Finset I) : Set I).PairwiseDisjoint E :=
    fun i _ j _ hij => disjoint_left.mpr fun p hp hp' =>
      hij ((mem_filter.mp (hE i hp)).2.symm.trans (mem_filter.mp (hE j hp')).2)
  let U := univ.biUnion E
  have hu : U ⊆ S := biUnion_subset.mpr fun i _ => (hE i).trans (filter_subset ..)
  have hsize : (r:ℝ)-U.card ≤ δ := by
    have hsum := sum_le_sum (s := univ) fun i _ => hle i
    simp only [d,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
      nsmul_eq_mul,mul_one] at hsum
    unfold U
    rw [card_biUnion dis,Nat.cast_sum]
    linarith [mul_le_mul_of_nonneg_left hcost hn'.le]
  obtain ⟨T,hT,hne,hmark⟩ := ha U hsize c hc
  have hzero : ∑ p ∈ T, π (a p) = 0 := by
    rw [← map_sum,hmark]
    exact AddMonoidHom.mem_ker.mp (he.symm ▸ (show ι c ∈ ι.range from ⟨_,rfl⟩))
  refine ⟨counts tag T,?_,?_,?_⟩
  · intro i
    have sub : (T.filter fun p => tag p = i) ⊆ E i := by
      intro p hp
      obtain ⟨hp,hi⟩ := mem_filter.mp hp
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp (hT hp)
      rwa [← hi,(mem_filter.mp (hE j hj)).2]
    refine ⟨Int.natCast_nonneg _,?_⟩
    rw [counts,Int.cast_natCast]
    exact (Nat.cast_le.mpr (card_le_card sub)).trans_lt (hlt i)
  · have hc' := card_eq_sum_card_fiberwise (s := T) (t := univ) (f := tag)
      (fun _ _ => mem_univ _)
    unfold counts
    rw [← Nat.cast_sum,← hc']
    exact_mod_cast hfree T hne hzero
  rw [count_sum,map_sum,sum_congr rfl (fun i hi => hf i (hu (hT hi))),← map_sum,hmark]

end UniformCount.Columns
