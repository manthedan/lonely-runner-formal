module

public import UniformCount.Layers
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Four vertices in one layer form a parallelogram. The affine
dependence has all coefficients of the same absolute value. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Tetra

variable {M : AddSubgroup XYZ} {V : Finset XYZ} {W : Width M V}
  {d : ℤ} {v : Quad} {p x y z q : XYZ}

theorem off_plane (f : XYZ →+ ℤ) (hx : f x = 0) (hy : f y = 0) (hz : f z ≠ 0)
    (hn : ¬Parallel x y) : triple x y z ≠ 0 := by
  intro e
  obtain ⟨a,b,he⟩ := resolve_two hn e
  have h : (f z:ℝ) = a*f x+b*f y := by
    rw [← dot_form f z,← dot_form f x,← dot_form f y]
    push_cast
    simp only [he,mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  simp [hx,hy,hz] at h

theorem inj_four (xy : x ≠ y) (xz : x ≠ z) (xp : x ≠ p) (yz : y ≠ z) (yp : y ≠ p)
    (zp : z ≠ p) : Function.Injective ![x,y,z,p] := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [xy,xz,xp,yz,yp,zp,xy.symm,xz.symm,xp.symm,yz.symm,yp.symm,zp.symm]

theorem Width.diagonal (H : Bare M V) (hv : ∀ i, v i ∈ W.layer d) (hi : Function.Injective v)
    (hq : W.h q ≠ d) :
    v 0+v 1 = v 2+v 3 ∨ v 0+v 2 = v 1+v 3 ∨ v 1+v 2 = v 0+v 3 := by
  have hmem i := (W.mem_layer.mp (hv i)).1
  have h i := (W.mem_layer.mp (hv i)).2
  have e := congrArg W.h (Tetra.expansion v q)
  simp only [map_sum,map_zsmul,h,smul_eq_mul,← sum_mul,num_sum] at e
  have zero : vol v = 0 := by
    by_contra hne
    exact hq (mul_left_cancel₀ hne e.symm)
  have ne : num v q 2 ≠ 0 := by
    rw [← Tetra.replace]
    simpa [vol,SiteFrame.det,edges,Function.update] using
      off_plane W.h (x := v 0-v 3) (y := v 1-v 3) (z := q-v 3) (by simp [h])
        (by simp [h]) (by simpa [h] using sub_ne_zero.mpr hq) (H.not_parallel hmem hi)
  let a := num v q
  have hs : ∑ i, a i = 0 := (num_sum v q).trans zero
  have he : ∑ i, a i • v i = 0 := by unfold a; rw [Tetra.expansion,zero,zero_smul]
  have dvd := H.divide hmem hi hs he
  have s i : a i = a 2 ∨ a i = -a 2 := by
    have hne : a i ≠ 0 := fun h => ne (zero_dvd_iff.mp (h ▸ dvd i 2))
    have le (j k) (hk : a k ≠ 0) : |a j| ≤ |a k| :=
      Int.le_of_dvd (abs_pos.mpr hk) ((abs_dvd_abs ..).mpr (dvd j k))
    exact abs_eq_abs.mp ((le i 2 ne).antisymm (le 2 i hne))
  rw [Fin.sum_univ_four] at hs he
  have pos : a 2 ≠ 0 := ne
  rcases s 0 with h0|h0 <;> rcases s 1 with h1|h1 <;> rcases s 3 with h3|h3 <;>
    try omega
  all_goals rw [h0,h1,h3] at he
  · right; left
    apply (smul_right_inj pos).mp
    apply sub_eq_zero.mp
    convert he using 1; module
  · right; right
    apply (smul_right_inj pos).mp
    apply sub_eq_zero.mp
    convert he using 1; module
  left
  apply (smul_right_inj pos).mp
  apply sub_eq_zero.mp
  convert congrArg Neg.neg he using 1 <;> module

theorem Width.square (H : Bare M V) (hc : (W.layer d).card = 4) (hp : p ∈ W.layer d)
    (hq : W.h q ≠ d) :
    ∃ x y, x ≠ p ∧ y ≠ p ∧ x ≠ y ∧ W.layer d = {p,x,y,x+y-p} := by
  let S := (W.layer d).erase p
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp (show S.card = 3 by
    unfold S; rw [card_erase_of_mem hp,hc])
  have mem : ∀ x ∈ S, x ≠ p ∧ x ∈ W.layer d := fun _ h => mem_erase.mp h
  obtain ⟨xp,hx⟩ := mem x (by simp [e])
  obtain ⟨yp,hy⟩ := mem y (by simp [e])
  obtain ⟨zp,hz⟩ := mem z (by simp [e])
  have eq : W.layer d = {p,x,y,z} := by rw [← e]; exact (insert_erase hp).symm
  have hh := W.diagonal H (v := ![x,y,z,p]) (by
    intro i; fin_cases i; exact hx; exact hy; exact hz; exact hp) (inj_four xy xz xp yz yp zp) hq
  change x+y = z+p ∨ x+z = y+p ∨ y+z = x+p at hh
  rcases hh with h|h|h
  · exact ⟨x,y,xp,yp,xy,by rw [h,add_sub_cancel_right,eq]⟩
  · exact ⟨x,z,xp,zp,xz,by rw [h,add_sub_cancel_right,eq,pair_comm y z]⟩
  exact ⟨y,z,yp,zp,yz,by rw [h,add_sub_cancel_right,eq,insert_comm x y,pair_comm x z]⟩

end UniformCount.Columns
