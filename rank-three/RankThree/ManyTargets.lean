module

public import RankThree.Fibers
public import RankThree.TargetLift
import Mathlib.Tactic.Ring

/-! Lifting on a large set of target fibers makes the separation exact. -/
public section
namespace RankThree
open Finset
variable {ι : Type} [DecidableEq ι] {p q : ℕ} [Fact p.Prime]
  {S T : Finset ι} {a : ι → ZMod p} {c : ι → ZMod (p*q)}
  {f : Finset ι → ℤ} {M : ℤ} {P : Finset ι → Prop} [DecidablePred P]

theorem Fibers.exact (h : Fibers S T P a c f M) (hm : 0 ≤ M)
    (he : 200*M < ((p*q : ℕ) : ℤ)) (ha : ∀ i ∈ S, a i ≠ 0)
    (hs : p+1 ≤ S.card) (ht : 2*p ≤ S.card + (targets T P a).card) (h0 : P ∅) :
    ∃ (x : ι → ℤ) (g : Finset ι → ℤ) (v : ι → ZMod (p*q)),
      (∀ J ⊆ T, P J → (g J : ZMod (p*q)) = ∑ i ∈ J, v i) ∧
      ∀ I ⊆ S, ∀ J ⊆ T, P J → (∑ i ∈ I, a i) = -(∑ i ∈ J, a i) →
        f (I ∪ J) = (∑ i ∈ I, x i) + g J := by
  obtain ⟨b, hb⟩ := h.target_labels
  obtain ⟨χ,x,H,hx,hH⟩ := target_lift (Nat.dvd_mul_right p q) hm he _ a c b ha hs ht
    (mem_targets.mpr ⟨∅,empty_subset _,h0,by simp⟩) hb
  choose U hu eu using h.cover
  let B (J : Finset ι) := U (-(∑ i ∈ J, a i))
  let g (J : Finset ι) := f (B J ∪ J) - ∑ i ∈ B J, x i
  have gh (J : Finset ι) (hj : J ⊆ T) (hp : P J) :
      (g J : ZMod (p*q)) = ∑ i ∈ J, (c i - χ (a i)) := by
    unfold g B
    rw [Int.cast_sub, (h.compat _ (hu _) J hj hp (eu _)).2, Int.cast_sum,
      sum_congr rfl (fun i hi => hx i (hu _ hi)), sum_sub_distrib, sum_sub_distrib,
      ← map_sum, ← map_sum, eu, map_neg]
    ring
  refine ⟨x,g,_,gh,?_⟩
  intro I hi J hj pj ej
  have ht' : -(∑ i ∈ J, a i) ∈ targets T P a := mem_targets.mpr ⟨J,hj,pj,rfl⟩
  have hi' := hH I hi (ej.symm ▸ ht')
  have hj' := hH (B J) (hu _) (by unfold B; rw [eu]; exact ht')
  rw [ej] at hi'
  have hB : ∑ i ∈ B J, a i = -(∑ i ∈ J, a i) := eu _
  rw [hB] at hj'
  obtain ⟨h1,e1⟩ := h.compat I hi J hj pj ej
  obtain ⟨h2,_⟩ := h.compat _ (hu _) J hj pj (eu _)
  rw [add_comm, ← sub_eq_iff_eq_add]
  apply sub_eq_zero.mp
  apply small_unique (M := 14*M) (e := p*q) (by omega) _ (by rw [abs_zero]; omega)
  · rw [Int.cast_sub, Int.cast_sub, Int.cast_zero, gh J hj pj, e1, Int.cast_sum,
      sum_congr rfl (fun i h => hx i (hi h)), sum_sub_distrib, sum_sub_distrib,
      ← map_sum, ← map_sum, ej, map_neg]
    ring
  · change |f (B J ∪ J)| ≤ M at h2
    unfold g
    simp only [abs_le] at hi' hj' h1 h2 ⊢
    omega

end RankThree
