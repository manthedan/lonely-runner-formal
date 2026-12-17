module

public import EvenCubes.ApplyGood
public import EvenCubes.UpperHalf
public import EvenCubes.Conditional
public import EvenCubes.Exclusion

/-! # From short-interval density to exclusion

Fix the total cutoff before applying conditional density, so that a
single choice of parameters handles every possible row modulus. Test
nondivisibility by three in the chosen direction, just as for the other
primes. Reflection preserves this condition when three divides the degree.
-/

@[expose] public section
namespace EvenCubes
open Finset Counts Screen

private theorem oriented_exclusion {n L : ℕ} {A B : Finset ℕ} {κ h : ℝ}
    (hd : Directed n L A B κ h) (hen : Even n)
    (exclude : ∀ t : ℕ, κ*n ≤ t → t ≤ n → ∀ m : ℕ, κ*n ≤ m →
      Ready n L t A κ m → Odd m → ¬3 ∣ m → ¬Reciprocal.good L m) :
    Excludes n L A B h := by
  intro a b hab hbn hlen
  obtain ⟨t,ht,ht',hf|hr⟩ := hd a b hab hbn hlen
  · left
    intro y hy hi ho h3
    obtain ⟨hm,hw⟩ := hf y hy hi
    exact exclude t ht ht' y hm hw (Nat.odd_iff.mpr ho) h3
  · right
    intro y hy hi ho h3
    obtain ⟨hm,hw⟩ := hr y hy hi
    have hlt := (mem_Ico.mp hi).2
    rw [Nat.even_iff] at hen
    exact exclude t ht ht' (n-y) hm hw (Nat.odd_iff.mpr (by omega)) h3

/-- The conclusion of §3, with the common exceptional set and interval
orientation needed when the candidate midpoints are counted. -/
theorem exclusion_of_conditional (dir : Directions) (cond : ConditionalDensity) :
    Exclusion := by
  intro ε ξ hε hξ L₀
  obtain ⟨κ,hκ,h,hh,K,hK⟩ := dir ε hε
  let L := max L₀ K
  obtain ⟨hL,hd⟩ := hK L (le_max_right ..)
  obtain ⟨δ₁,hδ₁,N₁,h₁⟩ := hd ξ hξ
  let M := period L 1
  obtain ⟨r,hr,hb⟩ := cond ε hε M
  obtain ⟨η,hη,N₂,h₂⟩ := exclude_profile r κ hr hκ M
  obtain ⟨δ₃,hδ₃,N₃,h₃⟩ := hb η hη
  obtain ⟨N,hN⟩ := exists_nat_gt (3*M/(κ*κ))
  refine ⟨L,le_max_left ..,h,hh,min δ₁ δ₃,lt_min hδ₁ hδ₃,
    max (max N₁ N₂) (max N₃ N),?_⟩
  intro n hn hen A hA hsize hs
  obtain ⟨B,hB,hdir⟩ := h₁ n (by omega) A hA hsize
    (hs.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))
  have locals := h₃ n (by omega) hen A hA hsize
    (hs.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)))
  have profile := h₂ n (by omega) hen A hA
  have hK' : 3 * (M:ℝ) ≤ κ * (κ*n) := by
    rw [← mul_assoc, mul_comm _ (n:ℝ)]
    exact (div_le_iff₀ (by positivity : 0 < κ*κ)).mp (hN.le.trans
      (Nat.cast_le.mpr (show N ≤ n by omega)))
  refine ⟨B,hB,oriented_exclusion hdir hen ?_⟩
  intro t ht htn m hm hw ho h3 hg
  obtain ⟨_,Z,w,hz⟩ := hw
  let g := m.gcd M
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ w.total
  let : NeZero g := ⟨hg0.ne'⟩
  have hgM : g ∣ M := Nat.gcd_dvd_right ..
  have hgm : g ∣ m := Nat.gcd_dvd_left ..
  have hbound : g ≤ M := Nat.le_of_dvd (pos L 1) hgM
  have hodd := Odd.of_dvd_nat ho hgm
  have h3g : ¬ 3 ∣ g := fun h => h3 (h.trans hgm)
  have hbudget : 3 * (g:ℝ) ≤ κ*t :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hbound) (by norm_num : (0:ℝ) ≤ 3)).trans
      (hK'.trans (mul_le_mul_of_nonneg_left ht hκ.le))
  have hmean : (g:ℝ)/3 < ∑ i : ZMod g, localF t m A Z κ i := by
    linarith [w.mean (g:=g),mul_pos hκ (Nat.cast_pos.mpr hg0 : (0:ℝ)<g)]
  have hbig := profile g hbound hodd h3g (locals g hbound hodd h3g)
    m hm (w.le.trans htn) ho hgm Z w.sub w.sym (localF t m A Z κ)
    (window_profile w hz hL ho h3 hg rfl hbudget) hmean (window_rows w hgm hbudget)
  exact hbig.not_ge (good_reciprocals hg hgM hgm)

end EvenCubes
