module

public import RankThree.CyclicCover
import Mathlib.Combinatorics.Additive.ErdosGinzburgZiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Control of the total variation of integer labels by their variation
on a single fiber. A block of length p and its complement both cover
the cyclic group. -/

public section
namespace RankThree
open Finset
variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime]

/-- For nonnegative weights, compare two sets in the same fiber differing
by an Erdős–Ginzburg–Ziv block. Then use only that block to represent
both the target and its complement. -/
theorem fiber_weight (a : ι → ZMod p) (S : Finset ι)
    (ha : ∀ i ∈ S, a i ≠ 0) (hs : 2*p-1 ≤ S.card) (x : ι → ℤ)
    (hx : ∀ i ∈ S, 0 ≤ x i) (t : ZMod p) (b M : ℤ) (_hm : 0 ≤ M)
    (h : ∀ U ⊆ S, ∑ i ∈ U, a i = t → |(∑ i ∈ U, x i) - b| ≤ M) :
    (∑ i ∈ S, x i) ≤ 6*M := by
  obtain ⟨B, hB, hc, hz⟩ := ZMod.erdos_ginzburg_ziv a hs
  have hlen : p-1 ≤ (S \ B).card := by
    rw [card_sdiff_of_subset hB, hc]
    omega
  obtain ⟨U, hU, he⟩ := cyclic_cover a (S \ B)
    (fun i hi => ha i (mem_sdiff.mp hi).1) hlen t
  obtain ⟨hu, hd⟩ := subset_sdiff.mp hU
  have hblock : ∑ i ∈ B, x i ≤ 2*M := by
    have h1 := abs_le.mp (h U hu he)
    have h2 := abs_le.mp (h (U ∪ B) (union_subset hu hB) (by rw [sum_union hd, he, hz, add_zero]))
    rw [sum_union hd] at h2
    omega
  have small (V : Finset ι) (hv : V ⊆ B) : ∑ i ∈ V, x i ≤ 2*M :=
    (sum_le_sum_of_subset_of_nonneg hv (fun i hi _ => hx i (hB hi))).trans hblock
  have cover := cyclic_cover a B (fun i hi => ha i (hB hi)) (by omega)
  obtain ⟨V, hv, ev⟩ := cover t
  have hb : b ≤ 3*M := by
    have := abs_le.mp (h V (hv.trans hB) ev)
    have := small V hv
    omega
  obtain ⟨W, hw, ew⟩ := cover ((∑ i ∈ S, a i) - t)
  have hw' := abs_le.mp (h (S \ W) sdiff_subset
    (by rw [sum_sdiff_eq_sub (hw.trans hB), ew, sub_sub_cancel]))
  rw [sum_sdiff_eq_sub (hw.trans hB)] at hw'
  have := small W hw
  omega

private theorem flip_sum {G : Type} [AddCommGroup G] (a : ι → G) (U N : Finset ι) :
    ∑ i ∈ (U \ N) ∪ (N \ U), a i =
      (∑ i ∈ U, if i ∈ N then -a i else a i) + ∑ i ∈ N, a i := by
  have hd : Disjoint (U \ N) (N \ U) := sdiff_disjoint.mono_right sdiff_subset
  rw [sum_union hd, ← sum_inter_add_sum_sdiff U N (fun i => if i ∈ N then -a i else a i),
    ← sum_inter_add_sum_sdiff N U a, inter_comm N U]
  rw [sum_congr (s₁ := U ∩ N) (f := fun i => if i ∈ N then -a i else a i)
      (g := fun i => -a i) rfl (fun i hi => ite_eq_left (mem_inter.mp hi).2),
    sum_congr (s₁ := U \ N) (f := fun i => if i ∈ N then -a i else a i)
      (g := a) rfl (fun i hi => ite_eq_right (mem_sdiff.mp hi).2), sum_neg_distrib]
  rw [add_comm (-(∑ i ∈ U ∩ N, a i)), add_assoc, ← add_assoc (-(∑ i ∈ U ∩ N, a i)),
    neg_add_cancel, zero_add]

/-- Flip the negative positions, translating the zero fiber to a fixed fiber
by symmetric difference. This gives a uniform bound for every subset. -/
theorem signed_weight (a : ι → ZMod p) (S : Finset ι)
    (ha : ∀ i ∈ S, a i ≠ 0) (hs : 2*p-1 ≤ S.card) (x : ι → ℤ)
    (M : ℤ) (hm : 0 ≤ M) (h : ∀ U ⊆ S, ∑ i ∈ U, a i = 0 → |∑ i ∈ U, x i| ≤ M) :
    ∀ U ⊆ S, |∑ i ∈ U, x i| ≤ 6*M := by
  let N := S.filter fun i => x i < 0
  let a' := fun i => if i ∈ N then -a i else a i
  have ha' (i) (hi : i ∈ S) : a' i ≠ 0 := by
    unfold a'
    split <;> simp [ha i hi]
  have htotal : ∑ i ∈ S, |x i| ≤ 6*M := by
    apply fiber_weight a' S ha' hs (fun i => |x i|) (fun i _ => abs_nonneg _)
      (-(∑ i ∈ N, a i)) (-(∑ i ∈ N, x i)) M hm
    intro U hu he
    have hh : ∑ i ∈ (U \ N) ∪ (N \ U), a i = 0 := by
      rw [flip_sum, show (∑ i ∈ U, if i ∈ N then -a i else a i) = _ from he, neg_add_cancel]
    have hv := h _ (union_subset (sdiff_subset.trans hu) (sdiff_subset.trans (filter_subset _ _))) hh
    rw [flip_sum] at hv
    rw [sub_neg_eq_add]
    have heq (i) (hi : i ∈ U) : |x i| = if i ∈ N then -x i else x i := by
      simp only [N, mem_filter, hu hi, true_and]
      split
      · exact abs_of_neg (by assumption)
      · exact abs_of_nonneg (by omega)
    rwa [sum_congr rfl heq]
  intro U hu
  exact (abs_sum_le_sum_abs x U).trans
    ((sum_le_sum_of_subset_of_nonneg hu (fun i _ _ => abs_nonneg _)).trans htotal)

end RankThree
