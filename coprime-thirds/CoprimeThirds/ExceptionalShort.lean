module

public import CoprimeThirds.ExceptionalBudget

/-! # Short rows with one more pair than positive third entries

The first packing swaps two pairs. To pay for the last fraction of
the positive third entries, the unused positive rank of the first row
is paired with two or three nonpositive ranks of the second. When
neither row has three such ranks the two orientations are averaged.
-/

@[expose] public section
namespace CoprimeThirds.Rank
namespace Exceptional
open Finset

variable {p s : ℕ} {f g h : Fin p → ℝ}

private lemma available (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g)
    (ha : s ≤ cut f) (hb : s ≤ cut g) (hl : s < cut f) :
    3*(1 - f (spare hl)) + neg f + neg g ≤
      (p-1 : ℝ) * (residual ha + residual hb) := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [spare_penalty hp hf ha hl,penalty hp hg hb,
    mul_le_mul_of_nonneg_right (by linarith : (3:ℝ) ≤ p-1)
      (sub_nonneg.mpr (hf.2 (spare hl)).2)]

lemma fund_one (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ht : Admissible f g h) (ha : 2 ≤ cut f) (hb : 2 ≤ cut g)
    (he : cut f + cut g = p+2) (hc : cut h = 1) (hfg : cut g ≤ cut f) :
    3 * pos h ≤ 2 * (p-1 : ℝ) * (residual ha + residual hb) := by
  have hl : 2 < cut f := by omega
  let y : Fin p := ⟨cut g + 1,by omega⟩
  let z : Fin p := ⟨cut g + 2,by omega⟩
  have hy := ht (spare hl) y (at3 hp 0) (by simp [spare,y,at3]; omega)
  have hz := ht (spare hl) z (at3 hp 0) (by simp [spare,z,at3]; omega)
  have hn := neg_two g (x := y) (y := z) (by simp [y,z])
  linarith only [hy,hz,hn,available hp hf hg ha hb hl,neg_nonneg f,
    pos_one hp hh hc,pos_nonneg h,(hf.2 (spare hl)).2]

lemma fund_two_long (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ht : Admissible f g h) (ha : 3 ≤ cut f) (hb : 3 ≤ cut g)
    (he : cut f + cut g = p+3) (hc : cut h = 2) (h6 : 6 ≤ cut f) :
    3 * pos h ≤ 2 * (p-1 : ℝ) * (residual ha + residual hb) := by
  have hl : 3 < cut f := by omega
  let x : Fin p := ⟨cut g,by omega⟩
  let y : Fin p := ⟨cut g + 1,by omega⟩
  let z : Fin p := ⟨cut g + 2,by omega⟩
  have hx := ht (spare hl) x (at3 hp 1) (by simp [spare,x,at3]; omega)
  have hy := ht (spare hl) y (at3 hp 0) (by simp [spare,y,at3]; omega)
  have hz := ht (spare hl) z (at3 hp 0) (by simp [spare,z,at3]; omega)
  have hn := neg_three g (x := x) (y := y) (z := z)
    (by simp [x,y]) (by simp [y,z]) (by simp [x,z])
  have hle : h (at3 hp 1) ≤ h (at3 hp 0) := hh.1 (by simp [at3,Fin.le_def])
  linarith only [hx,hy,hz,hn,hle,available hp hf hg ha hb hl,neg_nonneg f,pos_two hp hh hc]

private lemma half_fund (hp : 7 ≤ p) (hf : SignedRow f) (hh : SignedRow h)
    (ht : Admissible f g h) (ha : 3 ≤ cut f)
    (he : cut f + cut g = p+3) (hc : cut h = 2) (h5 : 5 ≤ cut f) :
    pos h + neg f ≤ (p-1 : ℝ)*residual ha + neg g := by
  have hl : 3 < cut f := by omega
  let x : Fin p := ⟨cut g,by omega⟩
  let y : Fin p := ⟨cut g + 1,by omega⟩
  have hx := ht (spare hl) x (at3 hp 1) (by simp [spare,x,at3]; omega)
  have hy := ht (spare hl) y (at3 hp 0) (by simp [spare,y,at3]; omega)
  have hn := neg_two g (x := x) (y := y) (by simp [x,y])
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  linarith only [hx,hy,hn,spare_penalty hp hf ha hl,pos_two hp hh hc,
    mul_le_mul_of_nonneg_right (by linarith : (2:ℝ) ≤ p-1)
      (sub_nonneg.mpr (hf.2 (spare hl)).2)]

lemma fund_two (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ht : Admissible f g h) (ha : 3 ≤ cut f) (hb : 3 ≤ cut g)
    (he : cut f + cut g = p+3) (hc : cut h = 2) (hfg : cut g ≤ cut f) :
    3 * pos h ≤ 2 * (p-1 : ℝ) * (residual ha + residual hb) := by
  by_cases h6 : 6 ≤ cut f
  · exact fund_two_long hp hf hg hh ht ha hb he hc h6
  have ht' : Admissible g f h := by
    intro i j k hk
    rw [add_comm (g i)]
    exact ht _ _ _ (by omega)
  linarith only [half_fund hp hf hh ht ha he hc (by omega),
    half_fund hp hg hh ht' hb (by omega) hc (by omega),pos_nonneg h]

lemma exceptional_one (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ht : Admissible f g h) (he : cut f + cut g = p+2)
    (hc : cut h = 1) (hfg : cut g ≤ cut f) : score p f + score p g + score p h ≤ p := by
  have ha : 2 ≤ cut f := by have := cut_le g; omega
  have hb : 2 ≤ cut g := by have := cut_le f; omega
  refine combine hp hf hg hh ha hb he ?_ (fund_one hp hf hg hh ht ha hb he hc hfg)
  have h₀ := ht (depth ha 0) (depth hb 0) (at3 hp 0) (by norm_num [depth,at3]; omega)
  have h₂ := ht (depth ha 1) (depth hb 1) (at3 hp 2) (by norm_num [depth,at3]; omega)
  rw [Fin.sum_univ_two,Fin.sum_univ_two,pos_one hp hh hc,Nat.cast_ofNat]
  linarith only [h₀,h₂]

lemma exceptional_two (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ht : Admissible f g h) (he : cut f + cut g = p+3)
    (hc : cut h = 2) (hfg : cut g ≤ cut f) : score p f + score p g + score p h ≤ p := by
  have ha : 3 ≤ cut f := by have := cut_le g; omega
  have hb : 3 ≤ cut g := by have := cut_le f; omega
  refine combine hp hf hg hh ha hb he ?_ (fund_two hp hf hg hh ht ha hb he hc hfg)
  have h₀ := ht (depth ha 0) (depth hb 1) (at3 hp 0) (by norm_num [depth,at3]; omega)
  have h₂ := ht (depth ha 1) (depth hb 2) (at3 hp 2) (by norm_num [depth,at3]; omega)
  have h₁ := ht (depth ha 2) (depth hb 0) (at3 hp 1) (by norm_num [depth,at3]; omega)
  rw [Fin.sum_univ_three,Fin.sum_univ_three,pos_two hp hh hc,Nat.cast_ofNat]
  linarith only [h₀,h₁,h₂]

end Exceptional

theorem exceptional_short {p : ℕ} {f g h : Fin p → ℝ} (hp : 7 ≤ p)
    (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h) (ht : Admissible f g h)
    (hfg : cut g ≤ cut f) (he : cut f + cut g = p + cut h + 1)
    (hc : cut h = 1 ∨ cut h = 2) :
    score p f + score p g + score p h ≤ p := by
  rcases hc with hc|hc
  · exact Exceptional.exceptional_one hp hf hg hh ht (by omega) hc hfg
  exact Exceptional.exceptional_two hp hf hg hh ht (by omega) hc hfg

end CoprimeThirds.Rank
