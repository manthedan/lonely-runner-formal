module

public import CoprimeThirds.ShortBlock

/-!
# The cost contributed by the short row

A block reversal gives extra weight to the first entry. The negative
tail of the row pays for the last pair. When the positive part contains
at least three entries, monotonicity makes a single swap sufficient.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank.Short
open Finset

variable {p s j : ℕ} {h : Fin p → ℝ} {X : ℕ → ℝ} {w t : ℝ}

lemma pos_sum (hh : SignedRow h) : pos h = ∑ i ∈ range (cut h), entry h i := by
  rw [pos_eq]
  apply sum_bij (fun i _ => i.val)
  · intro i hi
    exact mem_range.mpr ((positive_iff hh.1 i).mp hi)
  · intro i _ j _ he
    exact Fin.ext he
  · intro i hi
    have hc := mem_range.mp hi
    exact ⟨⟨i,hc.trans_le (cut_le h)⟩,(positive_iff hh.1 _).mpr hc,rfl⟩
  · intro i _
    rw [entry,dite_eq_left i.isLt]

lemma neg_tail (hh : SignedRow h) (hj : j < p) :
    ((p:ℝ)-j)*(-entry h j) ≤ neg h := by
  let k : Fin p := ⟨j,hj⟩
  have h₁ : (∑ _i ∈ Ici k, -entry h j) ≤ ∑ i ∈ Ici k, max (-h i) 0 := by
    apply sum_le_sum
    intro i hi
    rw [entry,dite_eq_left hj]
    exact (neg_le_neg (hh.1 (mem_Ici.mp hi))).trans (le_max_left ..)
  rw [sum_const,Fin.card_Ici,nsmul_eq_mul,Nat.cast_sub k.isLt.le] at h₁
  exact h₁.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun _ _ _ => le_max_right ..))

lemma weighted (hp : 2 ≤ p) (h : Fin p → ℝ) (hw : 1 ≤ w) (hw' : w ≤ p - 1) :
    score p h ≤ w * (pos h - neg h / (p-1)) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hd : (p:ℝ)-1 ≠ 0 := by linarith
  rcases le_total 0 (pos h - neg h / (p-1)) with hz | hz
  · exact (min_le_right ..).trans (le_mul_of_one_le_left hz hw)
  · apply (min_le_left ..).trans
    rw [show ((p:ℝ)-1)*pos h - neg h = ((p:ℝ)-1) * (pos h - neg h/(p-1))
      by rw [mul_sub,mul_div_cancel₀ _ hd]]
    exact mul_le_mul_of_nonpos_right hw' hz

lemma priced (hp : 2 ≤ p) (hh : SignedRow h) (hj : j < p) (hc : cut h ≤ j)
    (hw : 1 ≤ w) (hw' : w ≤ p - 1) (ht : t * (p-1) ≤ w * (p-j)) :
    score p h ≤ w * pos h + t * entry h j := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p:ℝ)-1 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right ht (_root_.neg_nonneg.mpr (entry_nonpos hh hc))
  have h₂ := mul_le_mul_of_nonneg_left (neg_tail hh hj) (show 0 ≤ w by linarith)
  apply (weighted hp h hw hw').trans
  rw [mul_sub,← mul_div_assoc,sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ hd]
  linarith only [h₁,h₂]

lemma initial_three (hh : SignedRow h) (hj : 3 ≤ j) (hjp : j ≤ p) :
    (∑ i ∈ range j, entry h i) ≤ entry h 0 + entry h 2 + ((j:ℝ)-2) * entry h 1 := by
  have hbound : (∑ i ∈ range (j-3), entry h (3+i)) ≤
      ∑ _i ∈ range (j-3), entry h 1 :=
    sum_le_sum fun i hi => entry_le hh (by omega) (by have := mem_range.mp hi; omega)
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_sub hj] at hbound
  have he := sum_range_add (entry h) 3 (j-3)
  rw [Nat.add_sub_of_le hj] at he
  rw [he]
  norm_num [sum_range_succ] at hbound ⊢
  linarith only [hbound]

lemma cost_many (hp : 7 ≤ p) (hh : SignedRow h) (hc : 3 ≤ cut h) (hs : cut h ≤ s)
    (hx : BlockBound s h X) : score p h ≤ ∑ i ∈ range s, X i := by
  have h₁ := initial_three hh hc (cut_le h)
  rw [← pos_sum hh] at h₁
  have h₂ := hx.single (j := 2) (by omega) (by omega) (by omega)
  norm_num at h₂
  have hs' : (cut h:ℝ) ≤ s := by exact_mod_cast hs
  have h₃ := mul_le_mul_of_nonneg_right hs' (entry_pos hh (show 1 < cut h by omega)).le
  linarith only [h₁,h₂,h₃,score_le_pos (show 2 ≤ p by omega) h]

lemma cost_zero (hp : 7 ≤ p) (hh : SignedRow h) (hc : cut h = 0) (hs : s ≤ p)
    (hx : BlockBound s h X) : score p h ≤ ∑ i ∈ range s, X i := by
  have hpos : pos h = 0 := by rw [pos_sum hh,hc,sum_range_zero]
  have hb : score p h ≤ -neg h := by
    apply (min_le_left ..).trans
    rw [hpos,mul_zero,zero_sub]
  rcases hs.eq_or_lt with he | hl
  · subst s
    have hsum : -neg h = ∑ i ∈ range p, entry h i := by
      rw [← Fin.sum_univ_eq_sum_range]
      have he (i : Fin p) : entry h i.val = h i := by rw [entry,dite_eq_left i.isLt]
      simp_rw [he]
      rw [sum_parts,hpos,zero_sub]
    have hu := initial_three hh (show 3 ≤ p by omega) le_rfl
    have hv := hx.single (j := 2) (by omega) (by omega) (by omega)
    norm_num at hv
    linarith only [hb,hsum,hu,hv]
  · have hlt : (s:ℝ) + 1 ≤ p := by exact_mod_cast hl
    have hn := neg_tail hh (show 1 < p by omega)
    have hu := mul_le_mul_of_nonpos_right hlt (entry_nonpos hh (show cut h ≤ 1 by omega))
    norm_num at hn
    linarith only [hb,hn,hu,hx.plain]

end CoprimeThirds.Rank.Short
