module

public import CoprimeThirds.RankPacking

/-! # Deficit estimates for the short packings

Each positive entry pays the difference from one. Each nonpositive
entry pays its absolute value. The second budget is scaled by p−1
relative to the first.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {p l k : ℕ} {f g h : Fin p → ℝ}

def loss (f : Fin p → ℝ) : ℝ := cut f - pos f

def cost (f : Fin p → ℝ) (i : Fin p) : ℝ := 1 - f i

lemma cost_nonneg (hf : SignedRow f) (i : Fin p) : 0 ≤ cost f i := sub_nonneg.mpr (hf.2 i).2

lemma cost_mono (hf : SignedRow f) : Monotone (cost f) :=
  fun _ _ h => sub_le_sub_left (hf.1 h) _

lemma cost_sum (hf : SignedRow f) (hl : l ≤ cut f) :
    (∑ i, cost f (depth hl i)) ≤ loss f := by
  simp only [loss,cost,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  linarith only [pos_depth_budget hf hl]

lemma loss_nonneg (hf : SignedRow f) : 0 ≤ loss f := by
  simpa using cost_sum hf (Nat.zero_le _)

lemma cost_one (hf : SignedRow f) (hl : 1 ≤ cut f) :
    cost f (depth hl 0) ≤ loss f := by
  simpa using cost_sum hf hl

lemma cost_two (hf : SignedRow f) (hl : 2 ≤ cut f) :
    cost f (depth hl 0) + cost f (depth hl 1) ≤ loss f := by
  simpa only [Fin.sum_univ_two] using cost_sum hf hl

lemma cost_three (hf : SignedRow f) (hl : 3 ≤ cut f) :
    cost f (depth hl 0) + cost f (depth hl 1) + cost f (depth hl 2) ≤ loss f := by
  simpa only [Fin.sum_univ_three,add_assoc] using cost_sum hf hl

lemma deficit_bound (hp : 2 ≤ p)
    (he : cut f + cut g + cut h = p+k)
    (hcost : ((p:ℝ)-1)*k ≤ neg f + neg g + neg h +
      ((p:ℝ)-1)*(loss f + loss g + loss h)) :
    score p f + score p g + score p h ≤ p := by
  have he' : (cut f:ℝ) + cut g + cut h = (p:ℝ)+k := by exact_mod_cast he
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hc : (k:ℝ) - (loss f + loss g + loss h) ≤
      (neg f + neg g + neg h)/((p:ℝ)-1) := by
    rw [le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
    linarith only [hcost]
  rw [add_div,add_div] at hc
  unfold loss at hc
  refine (add_le_add (add_le_add (min_le_right ..) (min_le_right ..)) (min_le_right ..)).trans ?_
  linarith only [hc,he']

def offset (hl : cut f + l ≤ p) (i : Fin l) : Fin p :=
  ⟨cut f+i.val,by omega⟩

lemma offset_budget (hl : cut f + l ≤ p) :
    (∑ i, -f (offset hl i)) ≤ neg f := by
  have hi : Function.Injective (offset hl) := by
    intro i j h
    have he := congrArg Fin.val h
    dsimp only [offset] at he
    apply Fin.ext
    omega
  rw [← sum_image (f := fun j => -f j) hi.injOn]
  apply (sum_le_sum (g := fun i => max (-f i) 0) (by intros; exact le_max_left ..)).trans
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; exact le_max_right ..)

/-- If the first k offsets cost at most u and later offsets at most v,
the total bill is at most l v + k (u−v), even for l < k. -/
lemma offset_split (hl : cut f + l ≤ p) {u v : ℝ} (huv : v ≤ u)
    (hu : ∀ i : Fin l, i.val < k → 1 ≤ -f (offset hl i) + u)
    (hv : ∀ i : Fin l, k ≤ i.val → 1 ≤ -f (offset hl i) + v) :
    (l:ℝ) ≤ neg f + l*v + k*(u-v) := by
  let S := univ.filter (fun i : Fin l => i.val < k)
  have hc : #S ≤ k := by
    by_cases h : k < l
    · have he : S = Iio (⟨k,h⟩ : Fin l) := by ext; simp [S,Fin.lt_def]
      rw [he,Fin.card_Iio]
    · exact (card_le_univ S).trans (by rw [Fintype.card_fin]; omega)
  have ht : ∀ i : Fin l, 1 ≤ -f (offset hl i) + v + (if i.val < k then u-v else 0) := by
    intro i
    split
    next h => linarith only [hu i h]
    next h => simpa using hv i (not_lt.mp h)
  have hr := sum_le_sum (s := univ) (fun i _ => ht i)
  rw [sum_add_distrib,sum_add_distrib,← sum_filter] at hr
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hr
  exact hr.trans (add_le_add (add_le_add_left (offset_budget hl) _)
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sub_nonneg.mpr huv)))

lemma Admissible.rotate (ha : Admissible f g h) : Admissible g h f := by
  intro i j k hijk
  linarith only [ha k i j (by omega)]

lemma Admissible.swap (ha : Admissible f g h) : Admissible g f h := by
  intro i j k hijk
  linarith only [ha j i k (by omega)]

end CoprimeThirds.Rank
