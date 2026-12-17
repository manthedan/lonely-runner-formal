module

public import CoprimeThirds.RankLong

/-! # Small odd positive excesses
After packing the last j positive entries, each entry beyond the first
nonpositive one can pay for the same deficit at the next three depths.
The aggregate capacity of these tails is at least one.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

variable {p j : ℕ} {f g h : Fin p → ℝ}

lemma tail_gain {D : ℝ} (hD : 0 ≤ D)
    (hx : ∀ i : Fin p, cut f < i.val → D ≤ -f i) :
    ((p:ℝ) - cut f - 1) * D ≤ neg f := by
  by_cases h : cut f < p
  · let k : Fin p := ⟨cut f,h⟩
    let S := univ \ Iic k
    have hc : (S.card:ℝ) + ((cut f:ℝ) + 1) = p := by
      have hcard := card_sdiff_add_card_eq_card (subset_univ (Iic k))
      rw [card_univ,Fintype.card_fin,Fin.card_Iic] at hcard
      exact_mod_cast hcard
    have hle : ∑ _i ∈ S, D ≤ neg f := by
      apply (sum_le_sum (g := fun i => max (-f i) 0) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ S) (by intros; exact le_max_right ..))
      intro i hi
      have hki := lt_of_not_ge (fun hle => (mem_sdiff.mp hi).2 (mem_Iic.mpr hle))
      exact (hx i hki).trans (le_max_left ..)
    rw [sum_const,nsmul_eq_mul] at hle
    rwa [show (p:ℝ) - cut f - 1 = S.card by linarith]
  · have he : (p:ℝ) ≤ cut f := by exact_mod_cast (not_lt.mp h)
    exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hD).trans (neg_nonneg f)

private lemma next_depth (hf : SignedRow f) (hl : j+1 ≤ cut f) :
    pos f + (j:ℝ) + 1 ≤ cut f + (∑ i, f (depth (Nat.le_of_succ_le hl) i)) +
      f (depth hl (Fin.last j)) := by
  have hb := pos_depth_budget hf hl
  rw [Nat.cast_add,Nat.cast_one,Fin.sum_univ_castSucc,← add_assoc,← add_assoc] at hb
  exact hb

lemma odd_depths (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+2*j+1)
    (hj : j ≤ 2) (hl : j+1 ≤ cut f) (hm : j+1 ≤ cut g) (hn : j+1 ≤ cut h) :
    score p f + score p g + score p h ≤ p := by
  let a := depth hl (Fin.last j)
  let b := depth hm (Fin.last j)
  let c := depth hn (Fin.last j)
  let D := f a + g b + h c - 2
  have hf' := next_depth hf hl
  have hg' := next_depth hg hm
  have hh' := next_depth hh hn
  have he' : (cut f:ℝ) + cut g + cut h = (p:ℝ)+2*j+1 := by exact_mod_cast he
  have hreg := regular_depths ha (Nat.le_of_succ_le hl) (Nat.le_of_succ_le hm)
    (Nat.le_of_succ_le hn) (by intro t ht; omega)
  have hub : pos f + pos g + pos h ≤ (p:ℝ) + D := by
    dsimp only [D,a,b,c]
    linarith only [hf',hg',hh',he',hreg]
  have hp' : 2 ≤ p := by omega
  by_cases hD : D ≤ 0
  · linarith only [hub,hD,score_le_pos hp' f,score_le_pos hp' g,score_le_pos hp' h]
  have hd := (not_le.mp hD).le
  have hA : a.val+j+1 = cut f := by dsimp [a,depth]; omega
  have hB : b.val+j+1 = cut g := by dsimp [b,depth]; omega
  have hC : c.val+j+1 = cut h := by dsimp [c,depth]; omega
  have h₁ := tail_gain (f := f) hd (by
    intro i hi
    unfold D
    linarith only [ha i b c (by omega),(hf.2 a).2])
  have h₂ := tail_gain (f := g) hd (by
    intro i hi
    unfold D
    linarith only [ha a i c (by omega),(hg.2 b).2])
  have h₃ := tail_gain (f := h) hd (by
    intro i hi
    unfold D
    linarith only [ha a b i (by omega),(hh.2 c).2])
  have hp7 : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have ht : D ≤ (neg f + neg g + neg h)/((p:ℝ)-1) := by
    rw [le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    have hc : (p:ℝ)-1 ≤ ((p:ℝ)-cut f-1) + ((p:ℝ)-cut g-1) + ((p:ℝ)-cut h-1) := by
      linarith only [hp7,hj',he']
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hc hd]
  rw [add_div,add_div] at ht
  refine (add_le_add (add_le_add (min_le_right ..) (min_le_right ..)) (min_le_right ..)).trans ?_
  linarith only [hub,ht]

end CoprimeThirds.Rank
