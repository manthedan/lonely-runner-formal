module

public import EvenCubes.UpperHalfIntervals

/-! # Upper half of a projected profile

Charge the even entries of each row to the odd entries of the opposite
row. The rows on which the upper half is positive are closed under negation.
This makes it possible to sum the two contributions before applying the
conditional density estimate. -/

@[expose] public section
namespace EvenCubes.UpperHalf
open Finset Counts

variable {g n m : ℕ} [NeZero g] {V S : Finset (ZMod g)} {A Z : Finset ℕ}
  {f : ZMod g → ℝ} {h ξ : ℝ}

omit [NeZero g] in
private theorem reflect_row (ho : Odd m) (hd : g ∣ m) (hz : Z ⊆ link m A)
    (i : ZMod g) :
    count Z i ≤ (#(entries A 0 m i) : ℝ) + #(entries A 0 m (-i)) := by
  have hsub : row Z i ⊆ entries A 0 m i ∪ (entries A 0 m (-i)).image (m-·) := by
    intro x hx
    obtain ⟨hzx,hxi⟩ := mem_row.mp hx
    obtain ⟨⟨hx,hxm⟩,ha,hr⟩ := mem_link.mp (hz hzx)
    by_cases h : x % 2 = 1
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,hxm⟩,ha,h,hxi⟩)
    rw [Nat.odd_iff] at ho
    refine mem_union_right _ (mem_image.mpr
      ⟨m-x,mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.zero_le _,by omega⟩,hr,by omega,?_⟩,
        Nat.sub_sub_self hxm.le⟩)
    rw [Nat.cast_sub hxm.le,(ZMod.natCast_eq_zero_iff ..).mpr hd,hxi,zero_sub]
  unfold count
  exact_mod_cast (card_le_card hsub).trans
    ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

omit [NeZero g] in
private theorem reflected_total (ho : Odd m) (hd : g ∣ m) (hz : Z ⊆ link m A)
    (hv : ∀ i, i ∈ V ↔ -i ∈ V)
    (hw : ∀ i, f i * (↑(m/g : ℕ) : ℝ) ≤ count Z i) :
    (∑ i ∈ V, f i) * m ≤ total A 0 m V := by
  have hr (i : ZMod g) (_ : i ∈ V) :
      f i * m ≤ g * (#(entries A 0 m i) : ℝ) + g * (#(entries A 0 m (-i)) : ℝ) := by
    have h' := mul_le_mul_of_nonneg_left ((hw i).trans (reflect_row ho hd hz i))
      (by positivity : (0:ℝ) ≤ g)
    rw [mul_left_comm,← Nat.cast_mul,Nat.mul_div_cancel' hd,mul_add] at h'
    exact h'
  have hs := sum_le_sum hr
  have he : (∑ i ∈ V, g * (#(entries A 0 m i) : ℝ)) =
      ∑ i ∈ V, g * (#(entries A 0 m (-i)) : ℝ) :=
    sum_bijective (fun i => -i) neg_bijective hv (fun i _ => by rw [neg_neg])
  rw [← sum_mul,sum_add_distrib,← he] at hs
  refine hs.trans_eq ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem upper_half (hg : Odd g) (hb : LocalBound n A g h ξ) (hξ : 1 ≤ ξ*n)
    (hh : 0 < h) {k : ℕ} (hcap : m ≤ k * ⌊h*n⌋₊) (hm : m ≤ n) (hm0 : 0 < m)
    (herr : (k:ℝ) * (g * (2 * (g:ℝ) * (ξ*n))) ≤ 1/10000 * g * m)
    (ho : Odd m) (hd : g ∣ m) (hz : Z ⊆ link m A)
    (P : Projected (project g n) S f)
    (hs : (#((units g n).filter fun i => 0 < f i) : ℝ) ≤ cap g * g)
    (hw : ∀ i, f i * (↑(m/g : ℕ) : ℝ) ≤ count Z i) :
    (∑ i ∈ units g n, max (f i - 1/2) 0) ≤
      ((rate g - 1/2) * cap g + (1-rate g) * loss g n + 1/10000) * g := by
  let W := (units g n).filter fun i => 1/2 < f i
  have hv : W ⊆ units g n := filter_subset ..
  have hn (i : ZMod g) : i ∈ W ↔ -i ∈ W := by
    simp only [W,mem_filter,mem_units,map_neg,P.symm]
    exact and_congr ⟨fun h => h.neg,fun h => by simpa only [neg_neg] using h.neg⟩ Iff.rfl
  have hsize : (#W : ℝ) ≤ cap g * g := by
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hs
    intro i hi
    obtain ⟨hu,hf⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hu,by linarith⟩
  have hu := (reflected_total ho hd hz hn hw).trans (total_bound hg hb hξ hh hv hcap hm)
  have hsum : ∑ i ∈ W, f i ≤ coeff n W + 1/10000 * g := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
    rw [add_mul]
    exact hu.trans (add_le_add_right herr _)
  have he : (∑ i ∈ units g n, max (f i - 1/2) 0) = ∑ i ∈ W, (f i - 1/2) := by
    unfold W
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    split
    · exact max_eq_left (by linarith)
    · exact max_eq_right (by linarith)
  rw [he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  unfold coeff at hsum
  have hr : 0 ≤ rate g - 1/2 := by unfold rate; split <;> norm_num
  linarith only [hsum,mul_le_mul_of_nonneg_left hsize hr]

end EvenCubes.UpperHalf
