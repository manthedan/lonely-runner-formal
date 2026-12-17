module

public import CoprimeThirds.RankPacking

/-! # Residual capacity in the short-row packing

After using the last s positive entries, the unused part of the
score budget includes all negative penalties. If an earlier positive
entry is available, its deficit from one is also available.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank.Exceptional
open Finset

variable {p s : ℕ} {f g h : Fin p → ℝ}

def at3 (hp : 7 ≤ p) (i : Fin 3) : Fin p := ⟨i.val, by omega⟩

def residual (hs : s ≤ cut f) :=
  (cut f : ℝ) - s + (∑ i, f (depth hs i)) - score p f

def spare (hs : s < cut f) : Fin p := ⟨cut f - 1 - s, by have := cut_le f; omega⟩

lemma residual_nonneg (hp : 7 ≤ p) (hf : SignedRow f) (hs : s ≤ cut f) :
    0 ≤ residual hs := by
  unfold residual
  linarith only [depth_budget (by omega : 2 ≤ p) hf hs]

lemma penalty (hp : 7 ≤ p) (hf : SignedRow f) (hs : s ≤ cut f) :
    neg f ≤ (p - 1 : ℝ) * residual hs := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have ht : 0 < (p - 1 : ℝ) := by linarith
  have h : score p f ≤ pos f - neg f/(p-1) := min_le_right ..
  rw [le_sub_comm,div_le_iff₀ ht] at h
  unfold residual
  linarith only [h,mul_le_mul_of_nonneg_left (pos_depth_budget hf hs) ht.le]

lemma spare_penalty (hp : 7 ≤ p) (hf : SignedRow f) (hs : s ≤ cut f)
    (hl : s < cut f) :
    neg f + (p-1 : ℝ) * (1 - f (spare hl)) ≤ (p - 1 : ℝ) * residual hs := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have ht : 0 < (p - 1 : ℝ) := by linarith
  have h : score p f ≤ pos f - neg f/(p-1) := min_le_right ..
  rw [le_sub_comm,div_le_iff₀ ht] at h
  have hh := pos_depth_budget hf (show s+1 ≤ cut f from hl)
  rw [Fin.sum_univ_castSucc,Nat.cast_add,Nat.cast_one] at hh
  change pos f + (s + 1 : ℝ) ≤ (cut f : ℝ) +
    ((∑ i, f (depth hs i)) + f (spare hl)) at hh
  unfold residual
  linarith only [h,mul_le_mul_of_nonneg_left hh ht.le]

lemma neg_two (f : Fin p → ℝ) {x y : Fin p} (hxy : x ≠ y) :
    -(f x) - f y ≤ neg f := by
  have h : (∑ i ∈ ({x,y} : Finset (Fin p)), max (-f i) 0) ≤ neg f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right ..)
  rw [sum_insert (by simp [hxy]),sum_singleton] at h
  linarith only [h,le_max_left (-f x) 0,le_max_left (-f y) 0]

lemma neg_three (f : Fin p → ℝ) {x y z : Fin p} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    -(f x) - f y - f z ≤ neg f := by
  have h : (∑ i ∈ ({x,y,z} : Finset (Fin p)), max (-f i) 0) ≤ neg f :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right ..)
  rw [sum_insert (by simp [hxy,hxz]),sum_insert (by simp [hyz]),sum_singleton] at h
  linarith only [h,le_max_left (-f x) 0,le_max_left (-f y) 0,le_max_left (-f z) 0]

lemma pos_one (hp : 7 ≤ p) (hh : SignedRow h) (hc : cut h = 1) :
    pos h = h (at3 hp 0) := by
  have he : positive h = {at3 hp 0} := by
    ext i
    rw [positive_iff hh.1,hc,mem_singleton,Fin.ext_iff]
    norm_num [at3]
  rw [pos_eq,he,sum_singleton]

lemma pos_two (hp : 7 ≤ p) (hh : SignedRow h) (hc : cut h = 2) :
    pos h = h (at3 hp 0) + h (at3 hp 1) := by
  have he : positive h = {at3 hp 0,at3 hp 1} := by
    ext i
    rw [positive_iff hh.1,hc,mem_insert,mem_singleton,Fin.ext_iff,Fin.ext_iff]
    norm_num [at3]
    omega
  rw [pos_eq,he,sum_insert (by simp [Fin.ext_iff,at3]),sum_singleton]

lemma third_cost (hp : 7 ≤ p) (hh : SignedRow h) :
    (p-2 : ℝ) * (score p h - pos h - h (at3 hp 2)) ≤ pos h := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hn : (p-2 : ℝ) * (-h (at3 hp 2)) ≤ neg h := by
    let S := Ici (at3 hp 2)
    have hS : #S = p - 2 := by simp [S,Fin.card_Ici,at3]
    have h₁ : (∑ _ ∈ S, -h (at3 hp 2)) ≤ neg h := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ S)
        (f := fun i => max (-h i) 0) (fun _ _ _ => le_max_right ..))
      exact sum_le_sum fun i hi => (neg_le_neg (hh.1 (mem_Ici.mp hi))).trans (le_max_left ..)
    rwa [sum_const,nsmul_eq_mul,hS,Nat.cast_sub (by omega),Nat.cast_ofNat] at h₁
  have hs : (p-2 : ℝ) * score p h ≤ (p-1 : ℝ) * pos h - neg h := by
    rcases le_total (score p h) 0 with h₀|h₀
    · have h₁ : score p h ≤ (p-1 : ℝ)*pos h - neg h := min_le_left ..
      nlinarith only [h₁,mul_nonpos_of_nonneg_of_nonpos
        (by linarith : (0:ℝ) ≤ p-3) h₀]
    have h₁ : score p h ≤ pos h - neg h/(p-1) := min_le_right ..
    rw [le_sub_comm,div_le_iff₀ (by linarith : (0:ℝ) < p-1)] at h₁
    linarith only [h₀,h₁]
  linarith only [hs,hn]

lemma combine (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : s ≤ cut f) (hb : s ≤ cut g) (he : cut f + cut g = p+s)
    (hbase : (∑ i, f (depth ha i)) + (∑ i, g (depth hb i)) +
      pos h + h (at3 hp 2) ≤ s)
    (hextra : 3 * pos h ≤ 2 * (p-1 : ℝ) * (residual ha + residual hb)) :
    score p f + score p g + score p h ≤ p := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hd := add_nonneg (residual_nonneg hp hf ha) (residual_nonneg hp hg hb)
  have h₁ : score p h - pos h - h (at3 hp 2) ≤ residual ha + residual hb := by
    apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < p-2)
    linarith only [third_cost hp hh, hextra, mul_le_mul_of_nonneg_right
      (by linarith : 2*(p-1 : ℝ) ≤ 3*(p-2)) hd]
  have h₂ : (cut f : ℝ) + cut g = (p:ℝ)+s := by exact_mod_cast he
  unfold residual at h₁
  linarith only [h₁,h₂,hbase]

end CoprimeThirds.Rank.Exceptional
