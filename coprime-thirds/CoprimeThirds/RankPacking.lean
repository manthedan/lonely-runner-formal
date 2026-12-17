module

public import CoprimeThirds.RankPermutation
public import CoprimeThirds.RankScore

/-! # Counting positive ranks and packing the last positive entries -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {p l : ℕ} {f g h : Fin p → ℝ}

def positive (f : Fin p → ℝ) := univ.filter fun i => 0 < f i

def cut (f : Fin p → ℝ) := #(positive f)

lemma cut_le (f : Fin p → ℝ) : cut f ≤ p := by
  simpa only [cut,card_univ,Fintype.card_fin] using card_le_card (subset_univ (positive f))

lemma positive_iff (hf : Antitone f) (i : Fin p) : i ∈ positive f ↔ i.val < cut f := by
  constructor
  · intro hi
    have hs : Iic i ⊆ positive f := by
      intro j hj
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le (hf (mem_Iic.mp hj))⟩
    simpa only [cut,Fin.card_Iic,Nat.lt_iff_add_one_le] using card_le_card hs
  · intro hi
    by_contra hx
    have hs : positive f ⊆ Iio i := by
      intro j hj
      apply mem_Iio.mpr
      by_contra! h
      exact hx (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.trans_le (hf h)⟩)
    exact hi.not_ge (by rw [← Fin.card_Iio]; exact card_le_card hs)

lemma pos_eq (f : Fin p → ℝ) : pos f = ∑ i ∈ positive f, f i := by
  rw [pos,positive,sum_filter]
  apply sum_congr rfl
  intro i _
  split
  next h => exact max_eq_left h.le
  next h => exact max_eq_right (not_lt.mp h)

lemma score_le_pos (hp : 2 ≤ p) (f : Fin p → ℝ) : score p f ≤ pos f := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp
  exact (min_le_right ..).trans (sub_le_self _ (div_nonneg (neg_nonneg f) (by linarith)))

lemma score_le_cut (hp : 2 ≤ p) (hf : SignedRow f) : score p f ≤ cut f := by
  apply (score_le_pos hp f).trans
  rw [pos_eq,cut]
  simpa using sum_le_card_nsmul (positive f) f 1 (fun i _ => (hf.2 i).2)

lemma sparse_cuts (hp : 2 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (hc : cut f + cut g + cut h ≤ p) : score p f + score p g + score p h ≤ p := by
  apply (add_le_add (add_le_add (score_le_cut hp hf) (score_le_cut hp hg))
    (score_le_cut hp hh)).trans
  exact_mod_cast hc

/-- Select the last l positive entries in order from the cut backwards. -/
def depth (hl : l ≤ cut f) (i : Fin l) : Fin p :=
  ⟨cut f - 1 - i.val,by have := cut_le f; omega⟩

lemma depth_inj (hl : l ≤ cut f) : Function.Injective (depth hl) := by
  intro i j h
  have he := congrArg Fin.val h
  dsimp only [depth] at he
  apply Fin.ext
  omega

lemma pos_depth_budget (hf : SignedRow f) (hl : l ≤ cut f) :
    pos f + l ≤ cut f + ∑ i, f (depth hl i) := by
  let S := univ.image (depth hl)
  have hs : S ⊆ positive f := by
    intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    rw [positive_iff hf.1]
    dsimp only [depth]
    omega
  have hc : ((positive f \ S).card:ℝ) + l = cut f := by
    have h := card_sdiff_add_card_eq_card hs
    rw [show #S = l by unfold S; rw [card_image_of_injective _ (depth_inj hl),
      card_univ,Fintype.card_fin]] at h
    exact_mod_cast h
  have he : pos f = (∑ i ∈ positive f \ S, f i) + ∑ i, f (depth hl i) := by
    rw [pos_eq,← sum_sdiff hs,show (∑ i ∈ S, f i) = _ from sum_image (depth_inj hl).injOn]
  have hu := sum_le_card_nsmul (positive f \ S) f 1 (fun i _ => (hf.2 i).2)
  rw [nsmul_eq_mul,mul_one] at hu
  linarith only [hc,he,hu]

lemma depth_budget (hp : 2 ≤ p) (hf : SignedRow f) (hl : l ≤ cut f) :
    score p f + l ≤ cut f + ∑ i, f (depth hl i) :=
  (add_le_add_left (score_le_pos hp f) _).trans (pos_depth_budget hf hl)

lemma depth_test (ha : Admissible f g h)
    (hl : l ≤ cut f) (hm : l ≤ cut g) (hn : l ≤ cut h)
    (i j k : Fin l) (he : p + 3 + i.val + j.val + k.val ≤ cut f + cut g + cut h) :
    f (depth hl i) + g (depth hm j) + h (depth hn k) ≤ 1 := by
  apply ha
  dsimp only [depth]
  omega

/-- The balanced permutation construction also works for even lengths,
at the cost of allowing the rank sums to differ by one. -/
lemma nearly_balanced (l : ℕ) :
    ∃ s t : Equiv.Perm (Fin l), ∀ i, 2 * (i.val + (s i).val + (t i).val) + 2 ≤ 3*l := by
  rcases Nat.even_or_odd l with he | ho
  · let m := l/2
    have hl : l = 2*m := by rw [Nat.even_iff] at he; dsimp [m]; omega
    let f : Fin l → Fin l := fun i =>
      ⟨if i.val < m then i.val+m else i.val-m,by split <;> omega⟩
    let g : Fin l → Fin l := fun i =>
      ⟨if i.val < m then 2*m-2-2*i.val else 4*m-1-2*i.val,by split <;> omega⟩
    have hf : Function.Injective f := by
      intro i j h
      have hh := congrArg Fin.val h
      dsimp only [f] at hh
      apply Fin.ext
      split_ifs at hh <;> omega
    have hg : Function.Injective g := by
      intro i j h
      have hh := congrArg Fin.val h
      dsimp only [g] at hh
      apply Fin.ext
      split_ifs at hh <;> omega
    refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,rfl⟩),
      Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,rfl⟩),?_⟩
    intro i
    change 2 * (i.val + (f i).val + (g i).val) + 2 ≤ 3*l
    dsimp only [f,g]
    split <;> omega
  · obtain ⟨s,t,h⟩ := balanced ho
    refine ⟨s,t,fun i => ?_⟩
    rw [h]
    rw [Nat.odd_iff] at ho
    omega

end CoprimeThirds.Rank
