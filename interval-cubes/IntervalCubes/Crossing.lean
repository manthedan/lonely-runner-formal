module

public import IntervalCubes.CrossPhase

/-! The outer links force a pair in the middle link at a forbidden
residue. Its possible exceptions are outnumbered by the candidates. -/

@[expose] public section

namespace IntervalCubes
open Finset

variable {A : Finset ℕ} {K : ℝ} {T H : ℕ} {M : Finset ℕ}

namespace Cross

private lemma failures {i j k : ℕ} {X U V Z : Finset ℕ}
    (hX : ∀ v ∈ X, 1 ≤ v ∧ v < j ∧ v ∉ V ∧ v ∈ Z ∧ j - v ∈ U) :
    #X ≤ #(Z \ link A k) + #(U \ link A i) + #(link A j \ V) := by
  let B := (U \ link A i).image fun w => j - w
  have h : X ⊆ (Z \ link A k) ∪ B ∪ (link A j \ V) := by
    intro v hv
    obtain ⟨h1,h2,h3,h4,h5⟩ := hX v hv
    by_cases hk : v ∈ link A k
    · by_cases hi : j - v ∈ link A i
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨h1,h2⟩,
          (mem_filter.mp hk).2.1,(mem_filter.mp hi).2.1⟩,h3⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨j - v,
          mem_sdiff.mpr ⟨h5,hi⟩, Nat.sub_sub_self h2.le⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h4,hk⟩))
  have h1 := (card_le_card h).trans (card_union_le _ _)
  have h2 := card_union_le (Z \ link A k) B
  have h3 : #B ≤ #(U \ link A i) := card_image_le
  omega

private lemma quota {η q : ℝ} (W : Window A K T H M) (hq : 0 ≤ q)
    (hs : 3 * K * q < 1600000 * η * T) : 200 * q < η * T := by
  linarith only [hs,hq,mul_le_mul_of_nonneg_right W.big hq]

end Cross

open IntervalCubes.Cross in
/-- Contradiction from three suitably spaced frequencies. -/
theorem crossing (W : Window A K T H M) (d u : ℕ → ℕ)
    (D : ∀ m ∈ M, Model A K m (d m) (u m))
    {i j k : ℕ} (hi : i ∈ M) (hj : j ∈ M) (hk : k ∈ M)
    (hs : Spacing K T d u i j k) : False := by
  let η := (freq d u k - freq d u i) * T / 1600000
  have ht : (0 : ℝ) < T := by linarith [W.top,W.big]
  have hd := sub_pos.mpr (hs.left.trans hs.right)
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := by unfold η; linarith [hs.width]
  have sep (m : ℕ) (hm : m ∈ [i,j,k]) :
      3 * K * ((m / d m : ℕ) : ℝ) < 1600000 * η * T := by
    unfold η
    linarith only [hs.sep m hm]
  obtain ⟨X,hx,hx'⟩ := candidates W hj (D j hj) hη hη' (sep j (by simp))
  have hc := failures (A := A) (i := i) (k := k) (X := X) (fun v hv => by
    obtain ⟨hv1,hv2,hv3,hv4⟩ := hx' v hv
    exact crossing_arcs W D hi hj hk hs hv1 hv2 hv3 hv4)
  have hc' : (#X : ℝ) ≤ (#(band k (d k) (u k) \ link A k) : ℝ) +
      #(band i (d i) (u i) \ link A i) + #(link A j \ band j (d j) (u j)) := by
    exact_mod_cast hc
  have hq (m : ℕ) (hm : m ∈ [i,j,k]) := quota W (Nat.cast_nonneg _) (sep m hm)
  linarith only [hc',hx,hq i (by simp),hq j (by simp),hq k (by simp),
    (D i hi).holes,(D k hk).holes,(D j hj).loss,(D j hj).large, W.big]

end IntervalCubes
