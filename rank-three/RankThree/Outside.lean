module

public import RankThree.Reserve
public import RankThree.NoWrap
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination

/-! Complete each outside zero set using one reserve. Only the sum of its
adjusted labels is lifted. No lift of its individual terms is required. -/

public section
namespace RankThree
open Finset
variable {G ι : Type} [AddCommGroup G] [DecidableEq ι] {p q A L : ℕ}
  [Fact p.Prime] [Module (ZMod p) G] {y : ι → G} {U S : Finset ι}
  {W : Submodule (ZMod p) G} {R : Fin 3 → Finset ι}

omit [DecidableEq ι] in
theorem Reserves.sum_mem (h : Reserves y U W S R) {I : Finset ι} (hi : I ⊆ S) :
    ∑ i ∈ I, y i ∈ W :=
  W.sum_mem fun i h' => (h.inside i (h.subset (hi h'))).mp (hi h')

theorem outside_lift (h : Reserves y U W S R) (c : ι → ZMod (p*q)) (χ : G →+ ZMod (p*q))
    (x : ι → ℤ) (hx : ∀ i ∈ S, (x i : ZMod (p*q)) = c i - χ (y i))
    (hb : ∀ I ⊆ S, I.card ≤ (A+90)*p → |∑ i ∈ I, x i| ≤ ((14*L*p : ℕ) : ℤ))
    (hshort : ∀ I ⊆ U, I.card ≤ (2*A+200)*p → ∑ i ∈ I, y i = 0 →
      ∃ z : ℤ, |z| ≤ ((L*p : ℕ) : ℤ) ∧ (z : ZMod (p*q)) = ∑ i ∈ I, c i) :
    ∃ f : Finset ι → ℤ, f ∅ = 0 ∧ ∀ J ⊆ U \ S, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ ((15*L*p : ℕ) : ℤ) ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, (c i - χ (y i)) := by
  classical
  have aux (J : Finset ι) : ∃ z : ℤ, (J = ∅ → z = 0) ∧ (J ⊆ U \ S → ∑ i ∈ J, y i ∈ W →
      |z| ≤ ((15*L*p : ℕ) : ℤ) ∧ (z : ZMod (p*q)) = ∑ i ∈ J, (c i - χ (y i))) := by
    by_cases hj : J = ∅
    · exact ⟨0, by simp [hj]; positivity⟩
    by_cases hJ : J ⊆ U \ S ∧ ∑ i ∈ J, y i ∈ W
    · obtain ⟨I, hi, he⟩ := h.cover 0 _ (W.neg_mem hJ.2)
      have hs := hi.trans (h.contained _)
      have hd := disjoint_sdiff.mono hs hJ.1
      have hc := (card_le_card hi).trans (h.size _)
      have hjc := card_le_card hJ.1
      rw [card_sdiff_of_subset h.subset] at hjc
      have := h.exceptions
      obtain ⟨z, hz, hz'⟩ := hshort (I ∪ J)
        (union_subset (hs.trans h.subset) (hJ.1.trans sdiff_subset))
        (by rw [card_union_of_disjoint hd, Nat.add_mul]; omega)
        (by rw [sum_union hd, he, neg_add_cancel])
      refine ⟨z - ∑ i ∈ I, x i, by simp [hj], fun _ _ => ⟨?_, ?_⟩⟩
      · have hxb := hb I hs (by rw [Nat.add_mul]; omega)
        apply (abs_sub _ _).trans
        rw [Nat.mul_assoc] at hxb ⊢
        omega
      · rw [Int.cast_sub, hz', sum_union hd, Int.cast_sum, sum_congr rfl (fun i hi => hx i (hs hi)),
          sum_sub_distrib, sum_sub_distrib, ← map_sum, ← map_sum, he, map_neg]
        ring
    exact ⟨0, by simp, fun h1 h2 => False.elim (hJ ⟨h1, h2⟩)⟩
  choose f hf hf' using aux
  exact ⟨f, hf _ rfl, hf'⟩

end RankThree
