module

public import CoprimeThirds.ShortCost

/-!
# The short positive row

For one positive entry take a full rotation or two half rotations.
For two positive entries round the block length upwards. Its extra
coefficient falls on the larger entry, so no averaging of permutations
is necessary.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {p s : ℕ} {f g h : Fin p → ℝ} {X : ℕ → ℝ}

namespace Short

lemma cost_one (hp : 7 ≤ p) (hh : SignedRow h) (hc : cut h = 1) (hs : 3 ≤ s)
    (hs' : s ≤ p) (hx : BlockBound s h X) : score p h ≤ ∑ i ∈ range s, X i := by
  have hpos : pos h = entry h 0 := by simp [pos_sum hh,hc]
  have h₃ : (3:ℝ) ≤ s := by exact_mod_cast hs
  have h₇ : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hsp : (s:ℝ) ≤ p := by exact_mod_cast hs'
  by_cases hsmall : s+2 ≤ p
  · have hu : (s:ℝ) + 2 ≤ p := by exact_mod_cast hsmall
    have ht : 1 * ((p:ℝ)-1) ≤ ((s:ℝ)-1) * ((p:ℝ)-s) := by
      nlinarith only [h₇,mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hu)]
    have hv := priced (by omega) hh (show s < p by omega) (by omega)
      (by linarith) (by linarith) ht
    rw [hpos,one_mul] at hv
    simpa using hv.trans (by simpa using hx.single (j := s) (by omega) (by omega) le_rfl :
      ((s:ℝ)-1) * entry h 0 + entry h s ≤ ∑ i ∈ range s, X i)
  · let a := (s+1)/2
    have ha : 2 * (a:ℝ) ≤ (p:ℝ) + 1 := by
      exact_mod_cast (show 2*a ≤ p+1 by dsimp [a]; omega)
    have hu : (6:ℝ) ≤ s := by exact_mod_cast (show 6 ≤ s by omega)
    have hap : a < p := by dsimp [a]; omega
    have ht : 2 * ((p:ℝ)-1) ≤ ((s:ℝ)-2) * ((p:ℝ)-a) := by
      nlinarith only [h₇,ha,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr
        (show (a:ℝ) ≤ p by linarith))]
    have hv := priced (by omega) hh hap (by dsimp [a]; omega) (by linarith) (by linarith) ht
    rw [hpos] at hv
    exact hv.trans (hx.double (j := s-a) hh (by omega) (by dsimp [a]; omega) hap (by omega))

lemma cost_two (hp : 7 ≤ p) (hh : SignedRow h) (hc : cut h = 2) (hs : 4 ≤ s)
    (hs' : s ≤ p) (hx : BlockBound s h X) : score p h ≤ ∑ i ∈ range s, X i := by
  have hpos : pos h = entry h 0 + entry h 1 := by simp [pos_sum hh,hc,sum_range_succ]
  let a := s/2 + 1
  let w := ((s:ℝ)-1)/2
  have hap : a < p := by dsimp [a]; omega
  have has : a ≤ s := by dsimp [a]; omega
  have h₇ : (7:ℝ) ≤ p := by exact_mod_cast hp
  have hsp : (s:ℝ) ≤ p := by exact_mod_cast hs'
  have hw : 3/2 ≤ w := by
    have : (4:ℝ) ≤ s := by exact_mod_cast hs
    dsimp [w]
    linarith
  have hw' : 2*w ≤ p - 1 := by dsimp [w]; linarith
  have ha₁ : (s:ℝ)+1 ≤ 2*a := by exact_mod_cast (show s+1 ≤ 2*a by dsimp [a]; omega)
  have ha₂ : 2*(a:ℝ) ≤ s+2 := by exact_mod_cast (show 2*a ≤ s+2 by dsimp [a]; omega)
  have he : 2*w = (s:ℝ)-1 := by dsimp [w]; ring
  have ht : 1 * ((p:ℝ)-1) ≤ w * ((p:ℝ)-a) := by
    have ha : (a:ℝ) ≤ w + 3/2 := by linarith
    have hu : 0 ≤ (p:ℝ) - 3 - w := by linarith
    nlinarith only [h₇, mul_nonneg (sub_nonneg.mpr hw) hu,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ w by linarith)]
  have hv := priced (by omega) hh hap (by dsimp [a]; omega) (by linarith) (by linarith) ht
  rw [hpos,one_mul] at hv
  have hdiff := mul_le_mul_of_nonneg_left
    (entry_le hh (show 0 ≤ 1 by omega) (by omega)) (show 0 ≤ (a:ℝ)-1-w by linarith)
  have hsingle := hx.single (j := a) (by dsimp [a]; omega) hap has
  linarith only [hv,hdiff,hsingle,congrArg (· * entry h 1) he]

end Short

/-- All short-row cases except the two adjacent small cuts (s,c)=(2,1)
and (3,2). The first two rows need not be ordered. -/
theorem short_rows (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g = p+s)
    (hs : cut h < s) (hc : cut h = 0 ∨ 3 ≤ cut h ∨ cut h + 2 ≤ s) :
    score p f + score p g + score p h ≤ p := by
  obtain ⟨X,hx,hb⟩ := Short.pair_budget (by omega) hf hg ha he
  have hsp : s ≤ p := by have := cut_le f; have := cut_le g; omega
  apply le_trans _ hb
  apply add_le_add_right
  rcases (show cut h = 0 ∨ cut h = 1 ∨ cut h = 2 ∨ 3 ≤ cut h by omega) with h|h|h|h
  · exact Short.cost_zero hp hh h hsp hx
  · exact Short.cost_one hp hh h (by omega) hsp hx
  · exact Short.cost_two hp hh h (by omega) hsp hx
  · exact Short.cost_many hp hh h hs.le hx

end CoprimeThirds.Rank
