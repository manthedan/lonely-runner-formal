module

public import RankThree.Reserve
public import RankThree.Cocycle
import Mathlib.Tactic.Ring

/-! Comparing representatives from the three disjoint reserves. -/

public section
namespace RankThree.Reserves
open Finset

variable {p e : ℕ} [Fact p.Prime] {G ι : Type} [AddCommGroup G] [Module (ZMod p) G]
    {a : ι → G} {U S : Finset ι} {W : Submodule (ZMod p) G} {R : Fin 3 → Finset ι}

/-- Choose representatives on each reserve and precompose with a projection. -/
theorem representatives (h : Reserves a U W S R) :
    ∃ (P : G →ₗ[ZMod p] G) (T : Fin 3 → G → Finset ι), (∀ x ∈ W, P x = x) ∧
      (∀ j, T j 0 = ∅) ∧ (∀ j w, T j w ⊆ R j) ∧ ∀ j w, ∑ i ∈ T j w, a i = P w := by
  classical
  obtain ⟨V, hv⟩ := W.exists_isCompl
  let P := W.projection V hv
  have hf (j : Fin 3) (w : G) : ∃ t ⊆ R j, (∑ i ∈ t, a i) = P w ∧ (w = 0 → t = ∅) := by
    by_cases hw : w = 0
    · exact ⟨∅, empty_subset _, by simp [hw], fun _ => rfl⟩
    obtain ⟨t, ht, he⟩ := h.cover j _ (W.projectionOnto V hv w).property
    exact ⟨t, ht, he, fun hm => (hw hm).elim⟩
  choose T ht he hz using hf
  exact ⟨P, T, fun _ hx => Submodule.projection_apply_of_mem_left hv hx,
    fun j => hz j 0 rfl, ht, he⟩

variable [DecidableEq ι] {M : ℤ}

/-- Three blocks complete any relation between three projected values. -/
theorem triple (h : Reserves a U W S R) (c : ι → ZMod e)
    (hshort : ∀ t ⊆ S, t.card ≤ 27*p → (∑ i ∈ t, a i) = 0 →
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = ∑ i ∈ t, c i)
    (P : G →ₗ[ZMod p] G) (T : Fin 3 → G → Finset ι) (ht : ∀ j w, T j w ⊆ R j)
    (ha : ∀ j w, ∑ i ∈ T j w, a i = P w) :
    let F := fun j w => ∑ i ∈ T j w, c i
    ∀ u v, ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = F 0 u + F 1 v + F 2 (-(u+v)) := by
  intro F u v
  let t := T 0 u ∪ T 1 v ∪ T 2 (-(u+v))
  have h01 := (h.disjoint (show (0 : Fin 3) ≠ 1 by decide)).mono (ht 0 u) (ht 1 v)
  have h2 : Disjoint (T 0 u ∪ T 1 v) (T 2 (-(u+v))) :=
    disjoint_union_left.mpr ⟨(h.disjoint (by decide : (0 : Fin 3) ≠ 2)).mono
      (ht 0 u) (ht 2 _), (h.disjoint (by decide : (1 : Fin 3) ≠ 2)).mono (ht 1 v) (ht 2 _)⟩
  have hs (j w) := (ht j w).trans (h.contained j)
  have hc (j w) := (card_le_card (ht j w)).trans (h.size j)
  have hh : t.card ≤ 27*p := by
    unfold t
    rw [card_union_of_disjoint h2, card_union_of_disjoint h01]
    have := hc 0 u
    have := hc 1 v
    have := hc 2 (-(u+v))
    omega
  have he : ∑ i ∈ t, a i = 0 := by
    unfold t
    rw [sum_union h2, sum_union h01, ha, ha, ha]
    simp
  simpa only [t, sum_union h2, sum_union h01, F] using
    hshort t (union_subset (union_subset (hs _ _) (hs _ _)) (hs _ _)) hh he

omit [DecidableEq ι] in
/-- Four short zero sets bound the defect of the first representative. -/
theorem defect (F : Fin 3 → G → ZMod e) (hzero : ∀ j, F j 0 = 0)
    (hf : ∀ u v, ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = F 0 u + F 1 v + F 2 (-(u+v))) :
    ∀ x y, ∃ z : ℤ, |z| ≤ 4*M ∧ (z : ZMod e) = F 0 x + F 0 y - F 0 (x+y) := by
  intro x y
  obtain ⟨u, hu, eu⟩ := hf x y
  obtain ⟨v, hv, ev⟩ := hf (x+y) 0
  obtain ⟨w, hw, ew⟩ := hf y 0
  obtain ⟨d, hd, ed⟩ := hf 0 y
  simp only [hzero, add_zero, zero_add] at ev ew ed
  refine ⟨u-v+w-d, ?_, ?_⟩
  · simp only [abs_le] at hu hv hw hd ⊢
    omega
  · rw [Int.cast_sub, Int.cast_add, Int.cast_sub, eu, ev, ew, ed]
    ring

/-- The same homomorphism works for the first two reserves. -/
theorem character [Fintype G] (hp : p ∣ e) (he : 16*M < e)
    (F : Fin 3 → G → ZMod e) (hzero : ∀ j, F j 0 = 0)
    (hf : ∀ u v, ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod e) = F 0 u + F 1 v + F 2 (-(u+v))) :
    ∃ χ : G →+ ZMod e, ∀ j : Fin 3, j = 0 ∨ j = 1 → ∀ x,
      ∃ z : ℤ, |z| ≤ 6*M ∧ (z : ZMod e) = F j x - χ x := by
  have hG (x : G) : p • x = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  obtain ⟨χ, hχ⟩ := approximate_character hp (Fact.out : p.Prime).pos hG
    (by omega : 4*(4*M) < e) (F 0) (defect F hzero hf)
  refine ⟨χ, fun j hj x => ?_⟩
  obtain ⟨u, hu, eu⟩ := hχ x
  obtain ⟨w, hw, ew⟩ := hf x 0
  obtain ⟨d, hd, ed⟩ := hf 0 x
  simp only [hzero, add_zero, zero_add] at ew ed
  simp only [abs_le] at hu hw hd
  rcases hj with rfl | rfl
  · exact ⟨u, abs_le.mpr (by omega), eu⟩
  · refine ⟨u-w+d, abs_le.mpr (by omega), ?_⟩
    rw [Int.cast_add, Int.cast_sub, eu, ew, ed]
    ring

end RankThree.Reserves
