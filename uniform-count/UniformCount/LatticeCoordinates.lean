module

public import UniformCount.PlaneVolume
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Work in coordinates intrinsic to an arbitrary subgroup of ℤ^k.
If the rank drops, pad the coordinates by zeros. Every integral site
in the real span of the new generators belongs to the padded lattice. -/

public section
namespace UniformCount.Columns
open Finset Module

variable {k : ℕ} {I : Type} [Fintype I]

theorem coordinates (M : AddSubgroup (Fin k → ℤ)) :
    ∃ (e : M →+ (Fin k → ℤ)) (g : (Fin k → ℤ) →+ M), Function.LeftInverse g e := by
  classical
  let L := M.toIntSubmodule
  let r := finrank ℤ L
  have hr : r ≤ k := L.finrank_le.trans (by simp)
  let b := (Module.finBasis ℤ L).equivFun
  let u := Fin.castLEEmb hr
  let f : (Fin r → ℤ) →+ (Fin k → ℤ) :=
    { toFun := fun x j => if h : ∃ i, u i = j then x h.choose else 0
      map_zero' := by ext; simp
      map_add' := by intro x y; ext; simp only [Pi.add_apply]; split <;> simp }
  let p : (Fin k → ℤ) →+ (Fin r → ℤ) :=
    { toFun := fun x i => x (u i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hp (x) : p (f x) = x := by
    funext i
    have h : ∃ j, u j = u i := ⟨i,rfl⟩
    simp only [p,f,AddMonoidHom.coe_mk,ZeroHom.coe_mk,dite_eq_left h,u.injective h.choose_spec]
  refine ⟨f.comp b.toAddEquiv.toAddMonoidHom,b.symm.toAddEquiv.toAddMonoidHom.comp p,?_⟩
  intro x
  change b.symm (p (f (b x))) = x
  rw [hp]; exact b.symm_apply_apply x

theorem transport {J : Type} (f : (Fin k → ℤ) →+ (J → ℤ))
    (v : I → Fin k → ℤ) (t : I → ℝ) (x : Fin k → ℤ)
    (hx : ∀ j, ∑ i, t i * v i j = (x j:ℝ)) (j : J) :
    ∑ i, t i * f (v i) j = (f x j : ℝ) := by
  let a := Pi.basisFun ℤ (Fin k)
  have eq (z : Fin k → ℤ) : (f z j : ℝ) = ∑ l, (z l:ℝ) * f (a l) j := by
    have hz : ∑ l, z l • a l = z := a.sum_repr z
    conv_lhs => rw [← hz,map_sum]
    simp only [map_zsmul,Finset.sum_apply,Pi.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_id]
  rw [eq x]
  simp_rw [show ∀ i, (f (v i) j : ℝ) = _ from fun i => eq (v i),mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,hx]

theorem intrinsic (y : I → Fin k → ℤ) :
    ∃ (v : I → Fin k → ℤ) (f : (Fin k → ℤ) →+ (Fin k → ℤ)), (∀ i, f (v i) = y i) ∧
      ∀ t : I → ℝ, ∀ x : Fin k → ℤ, (∀ j, ∑ i, t i * v i j = (x j:ℝ)) → x ∈ (eval v).range := by
  let M := (eval y).range
  obtain ⟨l,hl⟩ := restrict_columns y
  obtain ⟨e,g,hg⟩ := coordinates M
  let v (i) := e (l i)
  have dec (i) : g (v i) = l i := hg _
  refine ⟨v,M.subtype.comp g,fun i => by rw [AddMonoidHom.comp_apply,dec]; exact hl _,?_⟩
  intro t x hx
  have fixx : e (g x) = x := by
    funext j
    have h := transport (e.comp g) v t x hx j
    simp only [AddMonoidHom.comp_apply,dec] at h
    exact_mod_cast h.symm.trans (hx j)
  obtain ⟨z,hz⟩ := (eval y).rangeRestrict_surjective (g x)
  have he : eval l z = g x := by
    apply Subtype.ext
    change M.subtype (∑ i, z i • l i) = _
    rw [map_sum]
    simp_rw [map_zsmul,AddSubgroup.subtype_apply,hl]
    exact congrArg Subtype.val hz
  refine ⟨z,?_⟩
  change ∑ i, z i • e (l i) = x
  simp_rw [← map_zsmul,← map_sum]
  exact (congrArg e he).trans fixx

end UniformCount.Columns
