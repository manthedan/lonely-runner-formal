module

public import RankThree.CyclicCover
import Mathlib.Combinatorics.Additive.CauchyDavenport

/-! A cyclic approximation model for a prescribed set of target fibers. -/

@[expose] public section
namespace RankThree
open Finset
variable {ι : Type} {p e : ℕ}

structure TargetModel (S B C : Finset ι) (j : ι) (T : Finset (ZMod p))
    (a : ι → ZMod p) (c : ι → ZMod e) (b F : ZMod p → ZMod e) (M : ℤ) : Prop where
  zero : F 0 = 0
  step : ∀ t, ∃ z : ℤ, |z| ≤ 2*M ∧ (z : ZMod e) = F t + c j - F (t + a j)
  approx : ∀ U ⊆ S, Disjoint U C → ∃ z : ℤ, |z| ≤ 2*M ∧
    (z : ZMod e) = (∑ i ∈ U, c i) - F (∑ i ∈ U, a i)
  other : ∀ U ⊆ S, Disjoint U B → ∀ t ∈ T, ∃ z : ℤ, |z| ≤ M ∧
    (z : ZMod e) = (∑ i ∈ U, c i) + F (t - ∑ i ∈ U, a i) - b t

variable [Fact p.Prime]

open scoped Pointwise in
private theorem target_count (a : ι → ZMod p) (S : Finset ι) (ha : ∀ i ∈ S, a i ≠ 0)
    (T : Finset (ZMod p)) (hne : T.Nonempty) :
    ∃ D : Finset (ZMod p), min p (S.card + T.card) ≤ D.card ∧
      ∀ u ∈ D, ∃ U ⊆ S, ∃ t ∈ T, t - (∑ i ∈ U, a i) = u := by
  let X := S.powerset.image fun U => ∑ i ∈ U, a i
  have hx : X.Nonempty := ⟨0, mem_image.mpr ⟨∅, by simp, sum_empty⟩⟩
  have hc : min p (S.card + 1) ≤ X.card := cyclic_count a S ha
  refine ⟨T + -X, ?_, ?_⟩
  · have h := ZMod.cauchy_davenport (Fact.out : p.Prime) hne hx.neg
    rw [card_neg] at h
    have := card_pos.mpr hne
    omega
  · intro u hu
    obtain ⟨t, ht, x, hx, rfl⟩ := mem_add.mp hu
    obtain ⟨z, hz, rfl⟩ := mem_neg.mp hx
    obtain ⟨U, hU, rfl⟩ := mem_image.mp hz
    exact ⟨U, mem_powerset.mp hU, t, ht, sub_eq_add_neg _ _⟩

theorem target_almost_cover (a : ι → ZMod p) (S : Finset ι) (ha : ∀ i ∈ S, a i ≠ 0)
    (T : Finset (ZMod p)) (ht : p-1 ≤ S.card + T.card) (hne : T.Nonempty) :
    ∃ r : ZMod p, ∀ u : ZMod p, u ≠ r → ∃ U ⊆ S, ∃ t ∈ T, t - (∑ i ∈ U, a i) = u := by
  obtain ⟨D, hc, hd⟩ := target_count a S ha T hne
  have hsmall : Dᶜ.card ≤ 1 := by rw [card_compl, ZMod.card]; omega
  obtain ⟨r, hr⟩ : ∃ r, ∀ z ∈ Dᶜ, z = r := by
    rcases Dᶜ.eq_empty_or_nonempty with h | ⟨r, hr⟩
    · exact ⟨0, by simp [h]⟩
    · exact ⟨r, fun z hz => card_le_one.mp hsmall z hz r hr⟩
  exact ⟨r, fun u hu => hd u (notMem_compl.mp fun h => hu (hr u h))⟩

theorem target_cover (a : ι → ZMod p) (S : Finset ι) (ha : ∀ i ∈ S, a i ≠ 0)
    (T : Finset (ZMod p)) (ht : p ≤ S.card + T.card) (hne : T.Nonempty) :
    ∀ u : ZMod p, ∃ U ⊆ S, ∃ t ∈ T, t - (∑ i ∈ U, a i) = u := by
  obtain ⟨D, hc, hd⟩ := target_count a S ha T hne
  have hu := D.card_le_univ
  rw [ZMod.card] at hu
  have he : D = univ := eq_univ_of_card _ (by rw [ZMod.card]; omega)
  exact fun u => hd u (he.symm ▸ mem_univ _)

/-- Compare two representations of the same residue via a common completion
to a target in T. An unused position j provides the translation step. -/
theorem target_model {S : Finset ι} [DecidableEq ι] (T : Finset (ZMod p))
    (a : ι → ZMod p) (c : ι → ZMod e) (b : ZMod p → ZMod e) (M : ℤ)
    (ha : ∀ i ∈ S, a i ≠ 0) (hs : p+1 ≤ S.card) (ht : 2*p ≤ S.card + T.card)
    (hne : T.Nonempty)
    (h : ∀ I ⊆ S, (∑ i ∈ I, a i) ∈ T →
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = (∑ i ∈ I, c i) - b (∑ i ∈ I, a i)) :
    ∃ B C : Finset ι, ∃ j ∈ S, B ⊆ S ∧ C ⊆ S ∧ Disjoint B C ∧ B.card = p-1 ∧
      C.card + p = S.card ∧ ∃ F, TargetModel S B C j T a c b F M := by
  have hp := (Fact.out : p.Prime).pos
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨B, hB, hb⟩ := exists_subset_card_eq (s := S.erase j) (n := p-1)
    (by rw [card_erase_of_mem hj]; omega)
  let C := S.erase j \ B
  have hC : C ⊆ S := sdiff_subset.trans (erase_subset j S)
  have hBC : Disjoint B C := disjoint_sdiff
  have hc : C.card + p = S.card := by
    unfold C
    rw [card_sdiff_of_subset hB, card_erase_of_mem hj]
    omega
  have hjB : j ∉ B := fun h' => notMem_erase _ _ (hB h')
  have hjC : j ∉ C := fun h' => notMem_erase _ _ (mem_sdiff.mp h').1
  have hBS := hB.trans (erase_subset j S)
  have aux (u : ZMod p) : ∃ U ⊆ B, (∑ i ∈ U, a i) = u ∧ (u = 0 → U = ∅) := by
    by_cases hu : u = 0
    · exact ⟨∅, empty_subset _, by simp [hu]⟩
    obtain ⟨U, huB, he⟩ := cyclic_cover a B (fun i hi => ha i (hBS hi)) hb.ge u
    exact ⟨U, huB, he, fun e => (hu e).elim⟩
  choose R hR heR h0 using aux
  let F := fun u => ∑ i ∈ R u, c i
  have appr (U : Finset ι) (hu : U ⊆ S) (hd : Disjoint U C) :
      ∃ z : ℤ, |z| ≤ 2*M ∧ (z : ZMod e) = (∑ i ∈ U, c i) - F (∑ i ∈ U, a i) := by
    let u := ∑ i ∈ U, a i
    obtain ⟨V, hv, t, ht', he⟩ := target_cover a C
      (fun i hi => ha i (hC hi)) T (by omega) hne u
    have hd' := hd.mono_right hv
    have hd'' := hBC.mono (hR u) hv
    have e1 : ∑ i ∈ U ∪ V, a i = t := by
      rw [sum_union hd']
      exact (sub_eq_iff_eq_add.mp he).symm
    have e2 : ∑ i ∈ R u ∪ V, a i = t := by
      rw [sum_union hd'', heR]
      exact (sub_eq_iff_eq_add.mp he).symm
    obtain ⟨z, hz, ez⟩ := h (U ∪ V) (union_subset hu (hv.trans hC)) (e1.symm ▸ ht')
    obtain ⟨w, hw, ew⟩ := h (R u ∪ V) (union_subset ((hR u).trans hBS) (hv.trans hC))
      (e2.symm ▸ ht')
    refine ⟨z-w, (abs_sub _ _).trans (by omega), ?_⟩
    rw [Int.cast_sub, ez, ew, e1, e2, sub_sub_sub_cancel_right,
      sum_union hd', sum_union hd'', add_sub_add_right_eq_sub]
  refine ⟨B, C, j, hj, hBS, hC, hBC, hb, hc, F, by simp [F, h0 0 rfl], ?_, appr, ?_⟩
  · intro t
    have hn : j ∉ R t := fun h' => hjB (hR t h')
    have hd : Disjoint (insert j (R t)) C :=
      disjoint_insert_left.mpr ⟨hjC, hBC.mono_left (hR t)⟩
    obtain ⟨z, hz, he⟩ := appr _ (insert_subset hj ((hR t).trans hBS)) hd
    rw [sum_insert hn, sum_insert hn, heR, add_comm (a j), add_comm (c j)] at he
    exact ⟨z, hz, he⟩
  · intro U hu hd t ht'
    let u := t - ∑ i ∈ U, a i
    have hd' := hd.mono_right (hR u)
    have he : ∑ i ∈ U ∪ R u, a i = t := by
      rw [sum_union hd', heR]
      exact add_sub_cancel _ _
    obtain ⟨z, hz, ez⟩ := h (U ∪ R u) (union_subset hu ((hR u).trans hBS)) (he.symm ▸ ht')
    rw [he, sum_union hd'] at ez
    exact ⟨z, hz, ez⟩

end RankThree
