module

public import EvenCubes.OrientLinks

/-! # A common direction for each short interval (§1)

Use the endpoints `b` and `n-a`. After reflecting the second prefix,
the overlap of the two sets of holes costs at most the interval length.
One endpoint therefore has a positive excess large enough for every
occupied total in the interval.
-/

@[expose] public section

namespace EvenCubes.Screen

open Finset Counts

variable {A B : Finset ℕ} {n a b m t L : ℕ} {κ : ℝ}

private theorem two_prefixes (ha : Symmetric n A) (hab : a ≤ b) (hb : b ≤ n) :
    #(holes b A) + #(holes (n-a) A) ≤ #(holes n A) + (b-a) := by
  let R := (holes (n-a) A).image (n - ·)
  have hc : #R = #(holes (n-a) A) := by
    refine card_image_of_injOn ?_
    intro x hx y hy h
    have := (mem_holes.mp hx).1
    have := (mem_holes.mp hy).1
    dsimp at h
    omega
  have hr (y : ℕ) (hy : y ∈ R) : y ∈ holes n A ∧ a ≤ y := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨⟨h0,hlt⟩,hx⟩ := mem_holes.mp hx
    exact ⟨(holes_symm ha x (mem_holes.mpr ⟨by omega,hx⟩)).2.2, by omega⟩
  have hu : holes b A ∪ R ⊆ holes n A := by
    refine union_subset ?_ (fun y hy => (hr y hy).1)
    intro x hx
    obtain ⟨⟨h0,hlt⟩,hx⟩ := mem_holes.mp hx
    exact mem_holes.mpr ⟨⟨h0,hlt.trans_le hb⟩,hx⟩
  have hi : holes b A ∩ R ⊆ Ico a b := by
    intro y hy
    obtain ⟨h,h'⟩ := mem_inter.mp hy
    exact mem_Ico.mpr ⟨(hr y h').2, (mem_holes.mp h).1.2⟩
  rw [← hc, ← card_union_add_card_inter, ← Nat.card_Ico]
  exact Nat.add_le_add (card_le_card hu) (card_le_card hi)

private theorem choose_side (ha : Symmetric n A)
    (hd : (2 / 3 + 100 * κ) * n ≤ #A) (hab : a ≤ b) (hb : b ≤ n)
    (hshort : (b:ℝ) - a ≤ min κ (κ^2) * n) :
    (#(holes b A) : ℝ) + 10 * κ * n ≤ (b : ℝ) / 3 ∨
    (#(holes (n-a) A) : ℝ) + 10 * κ * n ≤ ((n-a : ℕ) : ℝ) / 3 := by
  have hs : A ⊆ Ioo 0 n := fun x hx => mem_Ioo.mpr ⟨(ha _ hx).1,(ha _ hx).2.1⟩
  have htotal : #(holes n A) + #A ≤ n := by
    rw [holes,card_sdiff_add_card_eq_card hs,Nat.card_Ioo]
    omega
  have hc : (#(holes n A) : ℝ) + #A ≤ n := by exact_mod_cast htotal
  have hh := Nat.cast_le (α := ℝ) |>.mpr (two_prefixes ha hab hb)
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub hab] at hh
  have hlen := hshort.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n))
  rw [Nat.cast_sub (hab.trans hb)]
  have hle : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
  by_contra! h
  linarith

private theorem endpoint_large (he : (#(holes t A) : ℝ) + 10 * κ * n ≤ (t : ℝ) / 3) :
    κ*n ≤ t := by
  linarith [Nat.cast_nonneg (α := ℝ) #(holes t A), Nat.cast_nonneg (α := ℝ) t]

private theorem ready_at (ha : Symmetric n A) (hk : 0 < κ)
    (he : (#(holes t A) : ℝ) + 10 * κ * n ≤ (t : ℝ) / 3) (ht : t ≤ n)
    (hm : m ∈ A) (hle : m ≤ t) (hnear : (t:ℝ) - m ≤ min κ (κ^2) * n)
    (hr : Removable n L A κ m) : κ*n ≤ m ∧ Ready n L t A κ m := by
  have hlen := hnear.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg n))
  have hm' : κ*n ≤ m := by
    linarith [Nat.cast_nonneg (α := ℝ) #(holes t A), Nat.cast_nonneg (α := ℝ) t]
  obtain ⟨Z,hz,hs,hl,hc⟩ := hr hm'
  refine ⟨hm',hm,Z,⟨hk,(ha _ hm).1,hle,?_,?_,hz,hs,
    hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) hk.le)⟩,hc⟩
  · have h := hnear.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg n))
    linarith only [h, mul_le_mul_of_nonneg_left (endpoint_large he) hk.le]
  · linarith only [he, mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hk.le]

private theorem direct (ha : Symmetric n A) (hk : 0 < κ)
    (hd : (2 / 3 + 100 * κ) * n ≤ #A)
    (hr : ∀ y ∈ A \ B, Removable n L A κ y ∧ Removable n L A κ (n-y)) :
    Directed n L A B κ (min κ (κ^2)) := by
  intro a b hab hb hshort
  rcases choose_side ha hd hab hb hshort with he|he
  · refine ⟨b,endpoint_large he,hb,Or.inl ?_⟩
    intro y hy h
    obtain ⟨hay,hyb⟩ := mem_Ico.mp h
    exact ready_at ha hk he hb (mem_sdiff.mp hy).1 hyb.le
      ((sub_le_sub_left (Nat.cast_le.mpr hay) _).trans hshort) (hr y hy).1
  · refine ⟨n-a,endpoint_large he,Nat.sub_le ..,Or.inr ?_⟩
    intro y hy h
    obtain ⟨hay,hyb⟩ := mem_Ico.mp h
    refine ready_at ha hk he (Nat.sub_le ..) (ha y (mem_sdiff.mp hy).1).2.2
      (Nat.sub_le_sub_left hay n) ?_ (hr y hy).2
    rw [Nat.cast_sub (hab.trans hb), Nat.cast_sub (hyb.le.trans hb)]
    linarith only [hshort, (Nat.cast_le.mpr hyb.le : (y : ℝ) ≤ b)]

/-- The shared orientation and exceptional set of §1. -/
theorem directions : Directions := by
  intro ε hε
  let κ := ε/100
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨B,hclean⟩ := removable_links hk
  obtain ⟨N,hN⟩ := exists_nat_gt (1/κ)
  refine ⟨κ,hk,min κ (κ^2),by positivity,max B N,?_⟩
  intro L hL
  obtain ⟨hb,hn⟩ := max_le_iff.mp hL
  refine ⟨?_,?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hk).mp (hN.le.trans (Nat.cast_le.mpr hn))
  intro ξ hξ
  obtain ⟨δ,hδ,h⟩ := hclean L hb ξ hξ
  refine ⟨δ,hδ,1,?_⟩
  intro n hn A ha hd hs
  obtain ⟨E,he,hr⟩ := h n hn A ha hs
  exact ⟨E,he,direct ha hk (by rwa [show 100 * κ = ε by unfold κ; ring]) hr⟩

end EvenCubes.Screen
