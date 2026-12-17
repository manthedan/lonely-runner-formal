module

public import EvenCubes.Progression
public import EvenCubes.Conditional

/-! # Short intervals in either direction

Only the odd residue and its signed translate change on reflection.
An interval [a,c) reflects to [n-c+1,n-a+1) on positive representatives. -/

@[expose] public section
namespace EvenCubes.Screen
open Finset

variable {n L b : ℕ} {κ h ξ : ℝ} {A B : Finset ℕ}

private theorem discard {S : Finset ℕ} {x : ℝ}
    (he : 2*(period L b : ℝ) + #B ≤ ξ*n)
    (hs : (#(S \ B) : ℝ) ≤ x + 2*period L b) :
    (#S : ℝ) ≤ x + ξ*n := by
  have hc : #S ≤ #(S \ B) + #B := by have := le_card_sdiff B S; omega
  have hc' := Nat.cast_le (α:=ℝ) |>.mpr hc
  push_cast at hc'
  linarith

theorem Directed.local_bound (D : Directed n L A B κ h) (hn : Even n)
    (hb : Odd b) (hκ : 0 < κ) (hL : 1 ≤ κ*L)
    (hbud : ((period L b:ℝ)+6)*period L b ≤ κ*(κ*n))
    (he : 2*(period L b : ℝ) + #B ≤ ξ*n) : LocalBound n A b h ξ := by
  intro a c hac hcn hshort
  obtain ⟨t,ht,_,hd⟩ := D a c hac hcn hshort
  have hbt := hbud.trans (mul_le_mul_of_nonneg_left ht hκ.le)
  rcases hd with hd|hd
  · refine ⟨0,Or.inl rfl,?_⟩
    intro i hi
    rw [sub_zero] at hi
    apply discard he
    apply oriented hκ hL hb hbt hac i hi
    intro m hm
    obtain ⟨hm,hB⟩ := mem_sdiff.mp hm
    obtain ⟨h,ha,ho,heq⟩ := mem_filter.mp hm
    exact ⟨h,(hd m (mem_sdiff.mpr ⟨ha,hB⟩) h).2,Nat.odd_iff.mpr ho,heq⟩
  · refine ⟨n,Or.inr rfl,?_⟩
    intro i hi
    apply discard he
    let S := ((Ico a c).filter fun y => y ∈ A ∧ y % 2 = 1 ∧ (y : ZMod b) = i) \ B
    have bounds (y : ℕ) (hy : y ∈ S) : a ≤ y ∧ y < c :=
      mem_Ico.mp (mem_filter.mp (mem_sdiff.mp hy).1).1
    have inj : Set.InjOn (n-·) (S : Set ℕ) := by
      intro x hx y hy heq
      have := bounds x hx
      have := bounds y hy
      dsimp at heq
      omega
    rw [← card_image_of_injOn inj]
    have hu : IsUnit ((n:ZMod b)-i) := by simpa using hi.neg
    have eq : (((n-a+1 : ℕ) : ℝ) - ((n-c+1 : ℕ) : ℝ)) = (c:ℝ)-a := by
      rw [Nat.cast_add,Nat.cast_add,Nat.cast_sub (hac.trans hcn),Nat.cast_sub hcn]
      ring
    rw [← eq]
    apply oriented hκ hL hb hbt (show n-c+1 ≤ n-a+1 by omega) _ hu
    intro m hm
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hm
    obtain ⟨hy,hB⟩ := mem_sdiff.mp hy
    obtain ⟨h,ha,ho,heq⟩ := mem_filter.mp hy
    have := mem_Ico.mp h
    refine ⟨mem_Ico.mpr (by omega),(hd y (mem_sdiff.mpr ⟨ha,hB⟩) h).2,?_,?_⟩
    · rw [Nat.odd_iff]
      rw [Nat.even_iff] at hn
      omega
    · rw [Nat.cast_sub (by omega : y ≤ n),heq]

end EvenCubes.Screen
