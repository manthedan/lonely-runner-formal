module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Translation boundaries and growth of fixed-cardinality sums. -/

public section

namespace RankThree
open Finset
variable {G ι : Type} [AddCommGroup G] [DecidableEq G]

private theorem boundary_add (Y : Finset G) (x z : G) :
    (Y.filter fun y => y + (x + z) ∉ Y).card ≤
      (Y.filter fun y => y + x ∉ Y).card + (Y.filter fun y => y + z ∉ Y).card := by
  let U := Y.filter fun y => y + (x + z) ∉ Y
  change U.card ≤ _
  rw [← card_filter_add_card_filter_not (s := U) (fun y => y + x ∈ Y), add_comm]
  apply Nat.add_le_add
  · exact card_le_card (fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩)
  · apply card_le_card_of_injOn (fun y => y + x) _ (add_left_injective x).injOn
    intro y hy
    obtain ⟨hu, hx⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨hx, by rw [add_assoc]; exact (mem_filter.mp hu).2⟩

theorem boundary_nsmul (Y : Finset G) (x : G) (n : ℕ) :
    (Y.filter fun y => y + n • x ∉ Y).card ≤ n * (Y.filter fun y => y + x ∉ Y).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact (boundary_add Y (n • x) x).trans (Nat.add_le_add_right ih _)

theorem boundary_sum (Y : Finset G) (s : Finset ι) (f : ι → G) :
    (Y.filter fun y => y + ∑ i ∈ s, f i ∉ Y).card ≤
      ∑ i ∈ s, (Y.filter fun y => y + f i ∉ Y).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (boundary_add Y _ _).trans (Nat.add_le_add_left ih _)

/-- If every shift in an injectively parametrized family preserves at least half
of the points, the number of parameters is at most twice the size of the set. -/
theorem many_shifts [Fintype ι] (Y : Finset G) (hY : Y.Nonempty) (f : ι → G)
    (hf : Function.Injective f)
    (h : ∀ i, 2 * (Y.filter fun y => y + f i ∉ Y).card ≤ Y.card) :
    Fintype.card ι ≤ 2 * Y.card := by
  apply Nat.le_of_mul_le_mul_right _ (card_pos.mpr hY)
  calc
    Fintype.card ι * Y.card = ∑ _i : ι, Y.card := by simp
    _ ≤ ∑ i : ι, 2 * (Y.filter fun y => y + f i ∈ Y).card := by
      apply sum_le_sum
      intro i _
      have := card_filter_add_card_filter_not (s := Y) (fun y => y + f i ∈ Y)
      specialize h i
      omega
    _ = 2 * ∑ y ∈ Y, (univ.filter fun i => y + f i ∈ Y).card := by
      simp only [card_filter, ← mul_sum]
      rw [sum_comm]
    _ ≤ 2 * ∑ _y ∈ Y, Y.card := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro y _
      exact card_le_card_of_injOn (fun i => y + f i) (fun _ hi => (mem_filter.mp hi).2)
        ((add_right_injective y).comp hf).injOn
    _ = 2 * Y.card * Y.card := by simp [mul_assoc]

variable [DecidableEq ι]

/-- Appending two fresh positions and choosing one of them realizes both translates. -/
theorem grow_pair (a : ι → G) (T : Finset ι) (k : ℕ) {i j : ι} (hi : i ∉ T) (hj : j ∉ T) :
    let Y := (T.powersetCard k).image (fun t => ∑ u ∈ t, a u)
    Y.card + (Y.filter fun y => y + (a i - a j) ∉ Y).card ≤
      (((insert i (insert j T)).powersetCard (k+1)).image (fun t => ∑ u ∈ t, a u)).card := by
  intro Y
  let B := Y.filter fun y => y + (a i - a j) ∉ Y
  have hdis : Disjoint (Y.image (· + a j)) (B.image (· + a i)) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, he⟩ := mem_image.mp hx'
    apply (mem_filter.mp hv).2
    rwa [← add_sub_assoc, he, add_sub_cancel_right]
  have ha (l : ι) (hl : l ∉ T) (hl' : l ∈ insert i (insert j T)) (x : G) (hx : x ∈ Y) :
      x + a l ∈ (((insert i (insert j T)).powersetCard (k+1)).image
        (fun t => ∑ u ∈ t, a u)) := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hx
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
    have ht' : l ∉ t := fun h => hl (hs h)
    refine mem_image.mpr ⟨insert l t, mem_powersetCard.mpr ⟨insert_subset hl' ?_, ?_⟩, ?_⟩
    · exact hs.trans ((subset_insert _ _).trans (subset_insert _ _))
    · rw [card_insert_of_notMem ht', hc]
    · rw [sum_insert ht', add_comm]
  change Y.card + B.card ≤ _
  rw [← card_image_of_injective Y (add_left_injective (a j)),
      ← card_image_of_injective B (add_left_injective (a i)), ← card_union_of_disjoint hdis]
  apply card_le_card
  intro x hx
  rcases mem_union.mp hx with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact ha j hj (by simp) u hu
  · obtain ⟨u, hu, rfl⟩ := mem_image.mp h
    exact ha i hi (by simp) u (mem_filter.mp hu).1

end RankThree
