module

public import CoprimeThirds.RankDeficit

/-! # Two units of excess
The two long partner rows split the cost of each offset after the
first evenly between depths zero and one. In the presence of a row
of length one, the other two rows instead use matching offsets and
depths, so that each depth is charged at most once.
-/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset

variable {p : ℕ} {f g h : Fin p → ℝ}

private lemma half_pair (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+2)
    (hb : 2 ≤ cut g) (hc : 2 ≤ cut h) :
    (p:ℝ) - cut f ≤ neg f + ((p:ℝ) - cut f + 1)/2 * (loss g + loss h) := by
  let l := p - cut f
  have hl : cut f + l ≤ p := by dsimp [l]; have := cut_le f; omega
  have he' : (l:ℝ) = (p:ℝ) - cut f := Nat.cast_sub (cut_le f)
  let u := loss g + loss h
  have hu : 0 ≤ u := add_nonneg (loss_nonneg hg) (loss_nonneg hh)
  have htest (i : Fin l) (j k : Fin 2) (ht : j.val+k.val ≤ i.val) :
      1 ≤ -f (offset hl i) + cost g (depth hb j) + cost h (depth hc k) := by
    have hx := ha (offset hl i) (depth hb j) (depth hc k) (by dsimp [offset,depth]; omega)
    unfold cost
    linarith only [hx]
  have h₁ (i : Fin l) (_ : i.val < 1) : 1 ≤ -f (offset hl i) + u := by
    have h := htest i 0 0 (by simp)
    unfold u
    linarith only [h,cost_two hg hb,cost_two hh hc,
      cost_nonneg hg (depth hb 1),cost_nonneg hh (depth hc 1)]
  have h₂ (i : Fin l) (hi : 1 ≤ i.val) : 1 ≤ -f (offset hl i) + u/2 := by
    have ht := htest i 1 0 (by simpa)
    have ht' := htest i 0 1 (by simpa)
    unfold u
    linarith only [ht,ht',cost_two hg hb,cost_two hh hc]
  have := offset_split hl (by linarith : u/2 ≤ u) h₁ h₂
  rw [Nat.cast_one,he'] at this
  unfold u at this
  linarith only [this]

private lemma matched (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+2) (hc : cut h = 1) :
    (p:ℝ) - cut f ≤ neg f + loss g + ((p:ℝ) - cut f)*loss h := by
  let l := p - cut f
  have hl : cut f + l ≤ p := by dsimp [l]; have := cut_le f; omega
  have hm : l ≤ cut g := by dsimp [l]; omega
  have hn : 1 ≤ cut h := by omega
  have htest (i : Fin l) : 1 ≤ -f (offset hl i) + cost g (depth hm i) + loss h := by
    have hx := ha (offset hl i) (depth hm i) (depth hn 0) (by dsimp [offset,depth]; omega)
    have hc' := cost_one hh hn
    unfold cost at hc' ⊢
    linarith only [hx,hc']
  have hsum := sum_le_sum (s := univ) (fun i _ => htest i)
  rw [sum_add_distrib,sum_add_distrib] at hsum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have he' : (l:ℝ) = (p:ℝ) - cut f := Nat.cast_sub (cut_le f)
  rw [← he']
  exact hsum.trans (add_le_add_left (add_le_add (offset_budget hl) (cost_sum hg hm)) _)

private lemma long_two (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+2)
    (ha' : 2 ≤ cut f) (hb : 2 ≤ cut g) (hc : 2 ≤ cut h) :
    score p f + score p g + score p h ≤ p := by
  apply deficit_bound (by omega) he
  have h₁ := half_pair hg hh ha he hb hc
  have h₂ := half_pair hh hf ha.rotate (by omega) hc ha'
  have h₃ := half_pair hf hg ha.rotate.rotate (by omega) ha' hb
  have he' : (cut f:ℝ) + cut g + cut h = (p:ℝ)+2 := by exact_mod_cast he
  have hF := mul_le_mul_of_nonneg_right
    (show (4:ℝ) ≤ cut g + (cut h:ℝ) by exact_mod_cast (show 4 ≤ cut g + cut h by omega))
    (loss_nonneg hf)
  have hG := mul_le_mul_of_nonneg_right
    (show (4:ℝ) ≤ cut h + (cut f:ℝ) by exact_mod_cast (show 4 ≤ cut h + cut f by omega))
    (loss_nonneg hg)
  have hH := mul_le_mul_of_nonneg_right
    (show (4:ℝ) ≤ cut f + (cut g:ℝ) by exact_mod_cast (show 4 ≤ cut f + cut g by omega))
    (loss_nonneg hh)
  norm_num
  linarith only [he',h₁,h₂,h₃,hF,hG,hH]

private lemma short_two (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+2)
    (ha' : 2 ≤ cut f) (hc : cut h = 1) :
    score p f + score p g + score p h ≤ p := by
  apply deficit_bound (by omega) he
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have h₂ := matched hf hh ha.swap (by omega) hc
  norm_num
  by_cases hb : 2 ≤ cut g
  · have h₁ := matched hg hh ha he hc
    have h₃ := half_pair hf hg ha.rotate.rotate (by omega) ha' hb
    rw [hc,Nat.cast_one] at h₃
    have he' : (cut f:ℝ) + cut g = (p:ℝ)+1 := by
      exact_mod_cast (show cut f + cut g = p+1 by omega)
    have heh := congrArg (fun x : ℝ => x * loss h) he'
    have hg' := mul_nonneg (by linarith : 0 ≤ (p:ℝ)-4)
      (add_nonneg (loss_nonneg hf) (loss_nonneg hg))
    linarith only [h₁,h₂,h₃,he',heh,hg']
  · have hb' : cut g = 1 := by have := cut_le f; omega
    have h₃ := matched hf hg ha.rotate.rotate (by omega) hb'
    rw [hb',Nat.cast_one] at h₂
    rw [hc,Nat.cast_one] at h₃
    linarith only [h₂,h₃,neg_nonneg f,
      mul_nonneg (by linarith : 0 ≤ (p:ℝ)-3) (loss_nonneg hf)]

private lemma one_short (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+2) (hc : cut h = 1) :
    score p f + score p g + score p h ≤ p := by
  by_cases h : 2 ≤ cut f
  · exact short_two hp hf hg hh ha he h hc
  · rw [add_comm (score p f)]
    exact short_two hp hg hf hh ha.swap (by omega) (by omega) hc

lemma two_depths (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+2)
    (ha' : 1 ≤ cut f) (hb : 1 ≤ cut g) (hc : 1 ≤ cut h) :
    score p f + score p g + score p h ≤ p := by
  by_cases h₁ : cut f = 1
  · linarith only [one_short hp hg hh hf ha.rotate (by omega) h₁]
  by_cases h₂ : cut g = 1
  · linarith only [one_short hp hh hf hg ha.rotate.rotate (by omega) h₂]
  by_cases h₃ : cut h = 1
  · exact one_short hp hf hg hh ha he h₃
  exact long_two hp hf hg hh ha he (by omega) (by omega) (by omega)

end CoprimeThirds.Rank
