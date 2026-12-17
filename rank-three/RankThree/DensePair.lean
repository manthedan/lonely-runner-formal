module

public import RankThree.DensePairGrowth
public import RankThree.PlaneCover
import Mathlib.Tactic.Ring

/-! Two independent short reserves realize translates of one common dense
set. A third, unrestricted set of positions still covers the plane. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem Dense.common_shift {C : ℕ} (A B : Finset G)
    (ha : Fintype.card G ≤ C*A.card) (hb : Fintype.card G ≤ C*B.card) :
    ∃ t : G, Fintype.card G ≤ (C*C) * (A.filter fun a => a+t ∈ B).card := by
  let E (t : G) := A.filter fun a => a+t ∈ B
  have h : ∑ t, (E t).card = A.card * B.card := by
    have h1 (a : G) : ∑ t : G, (if a+t ∈ B then 1 else 0 : ℕ) = B.card := by
      rw [show (∑ t : G, (if a+t ∈ B then 1 else 0 : ℕ)) =
        ∑ t : G, (if t ∈ B then 1 else 0 : ℕ) from
          Equiv.sum_comp (Equiv.addLeft a) (fun t => if t ∈ B then (1 : ℕ) else 0)]
      rw [← card_filter]
      simp
    simp only [E, card_filter]
    rw [sum_comm]
    simp only [h1, sum_const, smul_eq_mul]
  obtain ⟨t, -, hmax⟩ := exists_max_image univ (fun t => (E t).card) univ_nonempty
  have hh := sum_le_card_nsmul univ (fun t => (E t).card) _ hmax
  rw [h, card_univ, smul_eq_mul] at hh
  refine ⟨t, Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := G))⟩
  calc
    _ ≤ (C*A.card) * (C*B.card) := Nat.mul_le_mul ha hb
    _ = (C*C) * (A.card * B.card) := by ring
    _ ≤ (C*C) * (Fintype.card G * (E t).card) := Nat.mul_le_mul_left _ hh
    _ = _ := mul_left_comm _ _ _

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

theorem dense_pair (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hout : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      2*p-1 ≤ (S.filter fun i => y i ∉ V).card) :
    ∃ X Y : Finset ι, ∃ E : Finset G, ∃ t : G, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧
      8*(X.card + Y.card) ≤ p ∧ Fintype.card G ≤ 10^30 * E.card ∧
      (∀ a ∈ E, ∃ I ⊆ X, ∑ i ∈ I, y i = a) ∧
      (∀ a ∈ E, ∃ I ⊆ Y, ∑ i ∈ I, y i = a+t) := by
  have hout' (V : Submodule (ZMod p) G) (hv : finrank (ZMod p) V = 1) :
      p ≤ (S.filter fun i => y i ∉ V).card := by
    have := hout V hv
    omega
  obtain ⟨X,hX,hx,ha⟩ := Dense.reserve hd S y hout' ∅ (by simp)
  obtain ⟨Y,hY,hy,hb⟩ := Dense.reserve hd S y hout' X (by omega)
  obtain ⟨t,ht⟩ := Dense.common_shift _ _ ha hb
  refine ⟨X, Y, (Dense.sums y X).filter fun a => a+t ∈ Dense.sums y Y, t,
    hX.trans sdiff_subset, hY.trans sdiff_subset, (subset_sdiff.mp hY).2.symm,
    by omega, ht, ?_, ?_⟩
  · exact fun a h => (Dense.mem_sums _ _ _).mp (mem_filter.mp h).1
  · exact fun a h => (Dense.mem_sums _ _ _).mp (mem_filter.mp h).2

omit [DecidableEq G] in
/-- Deleting up to p positions leaves every sum available. -/
theorem plane_cover_after (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 3*p-1 ≤ S.card)
    (hout : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      2*p-1 ≤ (S.filter fun i => y i ∉ V).card) (T : Finset ι) (ht : T.card ≤ p) :
    ∀ g : G, ∃ U ⊆ S \ T, ∑ i ∈ U, y i = g := by
  refine plane_cover hd _ y (fun i h => hy i (mem_sdiff.mp h).1) ?_ ?_
  · have h := card_le_card_sdiff_add_card (s := S) (t := T)
    omega
  · intro V hv
    have hsub : S.filter (fun i => y i ∉ V) \ T ⊆ (S \ T).filter (fun i => y i ∉ V) := by
      intro i hi
      obtain ⟨h,h'⟩ := mem_sdiff.mp hi
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp h).1, h'⟩, (mem_filter.mp h).2⟩
    have hh := (hout V hv).trans (card_le_card_sdiff_add_card (t := T))
    have := card_le_card hsub
    omega

end RankThree
