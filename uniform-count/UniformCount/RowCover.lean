module

public import UniformCount.RowFill
public import UniformCount.RowSamples
public import UniformCount.OptionalSums
import Mathlib.Tactic.Abel

/-! A covering pool yields a short vector zero. Switching may change
the number of positions, so charge all endpoints, on both sides. -/

public section
namespace UniformCount.Row
open Finset Switch
open scoped Classical

variable {I V : Type} [DecidableEq I] [AddCommGroup V] {B w n : ℕ}
  {y : I → ℤ} {S : Finset I} {T : Finset (Trial I)}

theorem switch_pool (ht : Valid y w B S T) (v : I → V)
    (H : AddSubgroup V) [DecidableEq H] (a : Trial I → H)
    (ha : ∀ e ∈ T, H.subtype (a e) = delta v e.2)
    (cover : ∀ x, x ∈ optional a T)
    (F : Finset I) (hne : F.Nonempty) (hf : F ⊆ rest S T)
    (h : (∑ i ∈ F, v i) + (∑ e ∈ T, ∑ i ∈ e.2.left, v i) ∈ H) :
    ∃ U ⊆ S, U.Nonempty ∧ ∑ i ∈ U, v i = 0 ∧ U.card ≤ F.card + T.card*(2*B+3) := by
  obtain ⟨R,hr,he⟩ := mem_image.mp (cover (-⟨_,h⟩))
  have hrt := mem_powerset.mp hr
  let arm (e : Trial I) := if e ∈ R then e.2.right else e.2.left
  have sub (e) : arm e ⊆ e.2.used := by
    unfold arm; split
    · exact subset_union_right
    exact subset_union_left
  have hd : (↑T : Set (Trial I)).PairwiseDisjoint arm :=
    fun e he f hf hne => (ht.2 he hf hne).mono (sub e) (sub f)
  have hs : T.biUnion arm ⊆ S :=
    biUnion_subset.mpr fun e h => (sub e).trans (ht.1 e h).2.1
  have hf' : Disjoint F (T.biUnion arm) := disjoint_left.mpr (by
    intro i hi hj
    obtain ⟨e,he,hj⟩ := mem_biUnion.mp hj
    exact (mem_sdiff.mp (hf hi)).2 (mem_biUnion.mpr ⟨e,he,sub e hj⟩))
  refine ⟨F ∪ T.biUnion arm,union_subset (hf.trans sdiff_subset) hs,hne.mono subset_union_left,?_,
    (card_union_le ..).trans (Nat.add_le_add_left
      (card_biUnion_le_card_mul _ _ _ (fun e he =>
        (card_le_card (sub e)).trans (ht.1 e he).2.2)) _)⟩
  have he' : (∑ e ∈ R, delta v e.2) =
      -((∑ i ∈ F, v i) + (∑ e ∈ T, ∑ i ∈ e.2.left, v i)) := by
    rw [sum_congr rfl (fun e he => (ha e (hrt he)).symm),← map_sum,he,map_neg]
    rfl
  rw [sum_union hf',sum_biUnion hd]
  suffices heq : (∑ e ∈ T, ∑ i ∈ arm e, v i) =
      (∑ e ∈ T, ∑ i ∈ e.2.left, v i) + ∑ e ∈ R, delta v e.2 by
    rw [heq,he']; abel
  conv_rhs => rhs; lhs; rw [← inter_eq_right.mpr hrt]
  rw [← sum_ite_mem,← sum_add_distrib]
  exact sum_congr rfl fun e _ => by by_cases h : e ∈ R <;> simp [arm,h,delta]

theorem cover_short (ht : Valid y w B S T) (v : I → V)
    (H : AddSubgroup V) [DecidableEq H] (a : Trial I → H)
    (ha : ∀ e ∈ T, H.subtype (a e) = delta v e.2)
    (cover : ∀ x, x ∈ optional a T) (b : V ⧸ H)
    (hc : Coherent y w (QuotientAddGroup.mk' H ∘ v) S b)
    (hw : 0 < w) (hw' : w ≤ B) (hn : n • b = 0)
    (hy : ∀ i ∈ S, (y i).natAbs ≤ B) (hmin : ∀ i ∈ S, 0 < y i → (w:ℤ) ≤ y i)
    {t : ℕ} (hl : T.card * (2*B+3) ≤ t) (htn : t+1 ≤ n)
    (hp : B+1 ≤ (fibre y (rest S T) w).card)
    (hneg : Thick y (rest S T) ((t+1)*B))
    (hsize : n + (2*B+1)*w + (B+1) ≤ ((rest S T).filter fun i => y i ≠ 0).card) :
    ∃ U ⊆ S, U.Nonempty ∧ ∑ i ∈ U, v i = 0 ∧ U.card ≤ n+(t+1)*B+B+1+t := by
  let d := ∑ e ∈ T, e.2.left.card
  have hd : d ≤ t := by
    apply (sum_le_card_nsmul T _ (2*B+3) (fun e he =>
      (card_le_card (show e.2.left ⊆ e.2.used from subset_union_left)).trans
        (ht.1 e he).2.2)).trans
    simpa [smul_eq_mul] using hl
  have hmul : (d+1)*w ≤ (t+1)*B := Nat.mul_le_mul (Nat.succ_le_succ hd) hw'
  obtain ⟨F,hF,hne,hsize',he⟩ := fill hc hw hw' (U := rest S T) sdiff_subset
    (fun i hi => hy _ (mem_sdiff.mp hi).1) (fun i hi => hmin _ (mem_sdiff.mp hi).1) hn d
    (by omega) hp (fun i hi _ => hmul.trans (hneg i hi)) hsize
  obtain ⟨U,hu,hu',hz,hc'⟩ := switch_pool ht v H a ha cover F hne hF (by
    let q := QuotientAddGroup.mk' H
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change q _ = 0
    rw [map_add,map_sum,map_sum]
    have step (e) (h : e ∈ T) : q (∑ i ∈ e.2.left, v i) = e.2.left.card • b := by
      rw [map_sum,sum_congr (f := fun i => q (v i)) rfl (fun i hi =>
        hc.1 i ((ht.1 e h).2.1 (mem_union_left _ hi)) ((ht.1 e h).1.left_pivot _ hi)),sum_const]
    rw [sum_congr rfl step,← sum_smul]
    exact he)
  exact ⟨U,hu,hu',hz,by omega⟩

end UniformCount.Row
