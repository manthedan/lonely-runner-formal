module

public import UniformCount.WidthOne
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! Each of the two layers contains four points. Within one layer
three distinct points cannot be collinear, and the fourth completes a
parallelogram. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Tetra

variable {M : AddSubgroup XYZ} {V : Finset XYZ}

theorem dot_form (f : XYZ →+ ℤ) (x : XYZ) : (∑ l, f (unit l)*x l) = f x := by
  have he : ∑ l, x l • unit l = x := by ext; simp [unit,Pi.single_apply]
  conv_rhs => rw [← he,map_sum]
  exact sum_congr rfl fun i _ => by rw [map_zsmul,smul_eq_mul,mul_comm]

namespace Width
variable (W : Width M V)

def layer (d : ℤ) := V.filter (fun x => W.h x = d)

@[simp] theorem mem_layer {d x} : x ∈ W.layer d ↔ x ∈ V ∧ W.h x = d := mem_filter

theorem size (H : Bare M V) (d) : (W.layer d).card ≤ 4 := by
  classical
  by_cases nh : (W.layer d).Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp nh]
  obtain ⟨p,hp⟩ := nh
  let y (i : W.layer d) := i.val-p
  let n l := W.h (unit l)
  obtain ⟨z,_,hz⟩ := W.top
  have hn : n ≠ 0 := by
    intro e
    have h : ∑ l, n l*z l = W.h z := dot_form W.h z
    simp [e,hz,W.pos.ne] at h
  have hp' := W.mem_layer.mp hp
  obtain ⟨g,_,hg⟩ := colors_plane (y := y) n hn (fun i => by
    rw [dot_form]
    simp only [y,map_sub,(W.mem_layer.mp i.property).2,hp'.2,sub_self])
  let t (i : W.layer d) : W.layer d → ℤ := Pi.single i 1
  have et i : eval y (t i) = y i := by simp [t,eval,Pi.single_apply]
  have inj : Function.Injective (g ∘ t) := by
    intro i j e
    obtain ⟨u,hu⟩ := hg _ _ e
    have eq : eval y u+eval y u = (i.val-p)+(j.val-p) := by
      funext l; simpa only [two_mul,et,y,Pi.add_apply] using hu l
    have hm : eval y u ∈ M := by
      change ∑ i, u i • y i ∈ M
      exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _
        (sub_mem (H.mem _ (W.mem_layer.mp i.property).1) (H.mem _ hp'.1)) _)
    apply Subtype.ext
    apply H.mid (W.mem_layer.mp i.property).1 (W.mem_layer.mp j.property).1
      (add_mem hm (H.mem _ hp'.1))
    rw [add_add_add_comm,eq]; abel
  simpa [ParityVector,ZMod.card] using Fintype.card_le_of_injective _ inj

theorem sizes (H : Bare M V) (hc : V.card = 8) :
    (W.layer 0).card = 4 ∧ (W.layer W.D).card = 4 := by
  have eq : W.layer 0 ∪ W.layer W.D = V := by
    ext x; simp only [mem_union,mem_layer,← and_or_left]
    exact and_iff_left_of_imp (W.levels x)
  have h := card_union_le (W.layer 0) (W.layer W.D)
  rw [eq,hc] at h
  have := W.size H 0
  have h' := W.size H W.D
  omega

end Width

namespace Bare

variable {v : Quad} {a : Coeff} (H : Bare M V)
include H

theorem divide (hv : ∀ i, v i ∈ V) (hi : Function.Injective v)
    (hs : ∑ i, a i = 0) (he : ∑ i, a i • v i = 0) (i j : Fin 4) : a i ∣ a j := by
  have d (D : ℤ) (hp : 0 < D) (hd : D ∣ a i) : D ∣ a j := by
    apply (balance_grid H hv hi hp).zero (a := a) _ hd
    exact ⟨by rw [hs]; exact dvd_zero _,0,zero_mem _,by rw [he,smul_zero]⟩
  by_cases e : a i = 0
  · by_cases h : a j = 0
    · rw [h]; exact dvd_zero _
    have h' := Int.le_of_dvd (abs_pos.mpr h)
      ((dvd_abs _ _).mpr (d (|a j|+1) (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos) (by rw [e]; exact dvd_zero _)))
    omega
  exact ((abs_dvd _ _).mp (d _ (abs_pos.mpr e) (abs_dvd_self _)))

theorem not_parallel (hv : ∀ i, v i ∈ V) (hi : Function.Injective v) :
    ¬Parallel (v 0-v 3) (v 1-v 3) := by
  intro h
  let x := v 0-v 3
  let y := v 1-v 3
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (show x ≠ 0 from sub_ne_zero.mpr (hi.ne (by decide)))
  have eq : x l • y = y l • x := by
    funext m
    rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm (y l)]
    exact h l m
  let a : Coeff := ![-y l,x l,0,y l-x l]
  have he : ∑ i, a i • v i = 0 := by
    rw [Fin.sum_univ_four]
    simp only [a,Matrix.cons_val,zero_smul]
    unfold x y at eq
    unfold x y
    convert sub_eq_zero.mpr eq using 1
    module
  have d := H.divide hv hi (a := a) (by simp [a,Fin.sum_univ_four]) he 2 1
  exact hl (zero_dvd_iff.mp d)

end Bare
end UniformCount.Columns
