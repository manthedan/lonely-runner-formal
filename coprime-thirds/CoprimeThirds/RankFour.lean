module

public import CoprimeThirds.RankDeficit

/-! # Four units of excess

Use one or two steps back from the cut, according to whether a
nonpositive entry lies in the first two slots or later. If there
are only two positive slots the further step stops at index zero.
Monotonicity permits unused capacity at depth one to cover any
overflow at depth two.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {p : ℕ} {f g h : Fin p → ℝ}

private def back (hb : 2 ≤ cut f) (j : ℕ) : Fin p :=
  ⟨cut f - 1 - j,by have := cut_le f; omega⟩

private def bill (hb : 2 ≤ cut f) (j : ℕ) := cost f (back hb j)

private lemma back_le (hf : SignedRow f) (hb : 2 ≤ cut f) : bill hb 2 ≤ bill hb 1 := by
  apply cost_mono hf
  rw [Fin.le_def]
  dsimp [back]
  omega

private lemma four_capacity (hp : 7 ≤ p) (hf : SignedRow f) (hb : 2 ≤ cut f)
    {m : ℕ} (hm : m+5 ≤ p+cut f) :
    ((p:ℝ)-1)*bill hb 0 + 2*bill hb 1 + m*bill hb 2 + 4*(bill hb 1 - bill hb 2) ≤
      ((p:ℝ)-1)*loss f := by
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 ≤ (p:ℝ)-1 := by linarith
  have hn : 0 ≤ bill hb 2 := cost_nonneg hf _
  by_cases hc : cut f = 2
  · have he : bill hb 2 = bill hb 1 := by
      have h : back hb 2 = back hb 1 := by ext; dsimp [back]; omega
      rw [bill,bill,h]
    have hx : (m:ℝ) + 3 ≤ p := by exact_mod_cast (show m + 3 ≤ p by omega)
    have h₁ : bill hb 0 + bill hb 1 ≤ loss f := cost_two hf hb
    rw [he] at hn ⊢
    linarith only [mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_left h₁ hp0]
  · have hx : (m:ℝ) + 5 ≤ 2*p := by
      exact_mod_cast (show m + 5 ≤ 2*p by have := cut_le f; omega)
    have h₁ : bill hb 0 + bill hb 1 + bill hb 2 ≤ loss f := cost_three hf (by omega)
    have ht := mul_nonneg (by linarith : 0 ≤ (p:ℝ)-7) (sub_nonneg.mpr (back_le hf hb))
    linarith only [mul_le_mul_of_nonneg_right hx hn,mul_le_mul_of_nonneg_left h₁ hp0,ht,hn]

private lemma four_tail (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+4)
    (hb : 2 ≤ cut g) (hc : 2 ≤ cut h) {l : ℕ} (hl : cut f + l ≤ p) :
    (l:ℝ) ≤ neg f + l*(bill hb 2 + bill hc 2) +
      2*(bill hb 1 + bill hc 1 - (bill hb 2 + bill hc 2)) := by
  have ht (i : Fin l) (j : ℕ) (hj : j+j ≤ 2+i.val) :
      1 ≤ -f (offset hl i) + (bill hb j + bill hc j) := by
    have hx := ha (offset hl i) (back hb j) (back hc j) (by dsimp [offset,back]; omega)
    unfold bill cost
    linarith only [hx]
  simpa only [Nat.cast_ofNat] using offset_split (k := 2) hl
    (add_le_add (back_le hg hb) (back_le hh hc)) (fun i _ => ht i 1 (by omega))
    (fun i hi => ht i 2 (by omega))

private lemma four_front (hp : 7 ≤ p)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+4)
    (ha' : 2 ≤ cut f) (hb : 2 ≤ cut g) (hc : 2 ≤ cut h) :
    2*((p:ℝ)+1) ≤ ((p:ℝ)-1)*(bill ha' 0 + bill hb 0 + bill hc 0) +
      2*(bill ha' 1 + bill hb 1 + bill hc 1) := by
  have ht (i j k : ℕ) (hijk : i+j+k ≤ 1) :
      2 ≤ bill ha' i + bill hb j + bill hc k := by
    have hx := ha (back ha' i) (back hb j) (back hc k) (by dsimp [back]; omega)
    unfold bill cost
    linarith only [hx]
  have hp' : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hx := mul_le_mul_of_nonneg_left (ht 0 0 0 (by decide))
    (by linarith : 0 ≤ (p:ℝ)-5)
  linarith only [hx,ht 1 0 0 (by decide),ht 0 1 0 (by decide),ht 0 0 1 (by decide)]

private lemma four_rows (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+4)
    (ha' : 2 ≤ cut f) (hb : 2 ≤ cut g) (hc : 2 ≤ cut h)
    (hb' : cut g < p) (hc' : cut h < p) :
    score p f + score p g + score p h ≤ p := by
  apply deficit_bound (by omega) he
  let x := p - cut f
  let y := p - cut g - 1
  let z := p - cut h - 1
  have ha'' := cut_le f
  have hx : cut f + x = p := by unfold x; omega
  have hy : cut g + y + 1 = p := by unfold y; omega
  have hz : cut h + z + 1 = p := by unfold z; omega
  have hs : (x:ℝ) + y + z + 6 = 2*p := by
    exact_mod_cast (show x+y+z+6 = 2*p by omega)
  have h₀ := four_front hp ha he ha' hb hc
  have h₁ := four_tail hg hh ha he hb hc hx.le
  have h₂ := four_tail hh hf ha.rotate (by omega) hc ha' (l := y) (by omega)
  have h₃ := four_tail hf hg ha.rotate.rotate (by omega) ha' hb (l := z) (by omega)
  have h₄ := four_capacity hp hf ha' (m := y+z) (by omega)
  have h₅ := four_capacity hp hg hb (m := z+x) (by omega)
  have h₆ := four_capacity hp hh hc (m := x+y) (by omega)
  rw [Nat.cast_add] at h₄ h₅ h₆
  rw [Nat.cast_ofNat]
  linarith only [hs,h₀,h₁,h₂,h₃,h₄,h₅,h₆]

lemma four_depths (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+4)
    (ha' : 2 ≤ cut f) (hb : 2 ≤ cut g) (hc : 2 ≤ cut h) :
    score p f + score p g + score p h ≤ p := by
  by_cases hb' : cut g < p
  · by_cases hc' : cut h < p
    · exact four_rows hp hf hg hh ha he ha' hb hc hb' hc'
    · linarith only [four_rows hp hh hf hg ha.rotate.rotate (by omega)
        hc ha' hb (by omega) hb']
  · linarith only [four_rows hp hg hh hf ha.rotate (by omega) hb hc ha' (by omega) (by omega)]

end CoprimeThirds.Rank
