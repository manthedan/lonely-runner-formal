module

public import CoprimeThirds.Weight

/-! # A bound for intersections with a prescribed set of prime tests

Conditioning on a shared prime removes its weight from both loads.
The residual load is at least the larger of the original reference load
and the prescribed gap. -/

@[expose] public section

namespace CoprimeThirds
open Finset

variable {α : Type} [DecidableEq α] {P : Finset ℕ} {U : Finset α} {E : ℕ → Finset α}

lemma Trials.shared (h : Trials P U E) (x : α) (Y : Finset α) (hy : Y ⊆ U)
    {m : ℝ} (hm : 0 < m) (hmax : ∀ p ∈ P, x ∈ E p → 1/(p:ℝ) ≤ m)
    (hload : ∀ y ∈ Y, m + load P E x ≤ load P E y)
    (hshare : ∀ y ∈ Y, ∃ p ∈ P, x ∈ E p ∧ y ∈ E p) :
    (Y.card : ℝ) * m ≤ U.card * (∑ p ∈ P, (1 / (p:ℝ))^2) * min (load P E x) m := by
  let S := P.filter fun p => x ∈ E p
  let V := ∑ p ∈ P, (1 / (p:ℝ))^2
  let t := max (load P E x) m
  have ht : 0 < t := hm.trans_le (le_max_right ..)
  have cover : Y ⊆ S.biUnion (fun p => Y ∩ E p) := by
    intro y hy
    obtain ⟨p,hp,hx,he⟩ := hshare y hy
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hx⟩,mem_inter.mpr ⟨hy,he⟩⟩
  have hcard : (Y.card : ℝ) ≤ ∑ p ∈ S, ((Y ∩ E p).card : ℝ) := by
    exact_mod_cast (card_le_card cover).trans card_biUnion_le
  have bound (p : ℕ) (hp : p ∈ S) :
      ((Y ∩ E p).card : ℝ) * t ≤ U.card * V * (1 / (p:ℝ)) := by
    obtain ⟨hp,hx⟩ := mem_filter.mp hp
    have hr (y : α) (hey : y ∈ Y ∩ E p) : t ≤ load (P.erase p) E y := by
      obtain ⟨hY,hpY⟩ := mem_inter.mp hey
      have hl := hload y hY
      have h₁ := load_erase hp E x
      rw [ite_eq_left hx] at h₁
      rw [load_erase hp E y, ite_eq_left hpY] at hl
      exact max_le (by linarith [hmax p hp hx])
        (by linarith [load_nonneg (P.erase p) E x])
    have hs : Y ∩ E p ⊆ U ∩ E p := inter_subset_inter hy Subset.rfl
    refine ((h.hit hp).markov _ hs hr).trans ?_
    rw [h.card_hit hp, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity))
      (by positivity)) (by positivity)
  have htot : (Y.card : ℝ) * t ≤ U.card * V * load P E x := by
    refine (mul_le_mul_of_nonneg_right hcard ht.le).trans ?_
    rw [sum_mul, load, ← sum_filter, mul_sum]
    exact sum_le_sum bound
  apply le_of_mul_le_mul_right _ ht
  rw [mul_right_comm (Y.card : ℝ), mul_assoc (_ * _), show t = max (load P E x) m from rfl,
    min_mul_max, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right htot hm.le

end CoprimeThirds
