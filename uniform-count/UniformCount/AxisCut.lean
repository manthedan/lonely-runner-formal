module

public import UniformCount.CheapDiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! A plane through the projection axis either contains the counts of
the axis or meets every cone face in at most one of its directions.
This dichotomy will control both mass and kernel lines. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {w t u F : I → ℝ} {i j : I}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {p r : Point}

theorem interior_of_cuts (ht : ∀ i, 0 ≤ t i)
    (h : ∀ F, Cut y F → (∀ i, 0 < t i → F i = 0) → False) : InteriorCounts y t := by
  let w i := t i+1
  obtain ⟨s,hs,he⟩ : OpenCounts y w t := by
    by_contra hn
    obtain ⟨F,hf,hh⟩ := separate_edge (fun i => by linarith [ht i])
      (fun i => ⟨ht i,lt_add_one (t i)⟩) hn
    exact h F hf fun i hi => (mem_filter.mp ((hf.confined ht hh).mem hi)).2
  exact ⟨s-t,fun i hi => by rw [Pi.sub_apply,hi,sub_zero]; exact (hs i).1,
    fun l => by simp [sub_mul,sum_sub_distrib,he]⟩

namespace AxisBasis
variable (B : AxisBasis y)

theorem nonzero : eval y B.e ≠ 0 := by
  intro e
  have he : B.basis 0 = 0 := e
  exact B.ne (by simp [SiteFrame.det,he,triple_formula])

theorem determinant (i j) :
    triple (y i) (y j) (eval y B.e) = Center.det (B.v i) (B.v j)*SiteFrame.det B.basis := by
  have rep (i) : y i = B.u i 0 • B.basis 0+B.u i 1 • B.basis 1+B.u i 2 • B.basis 2 := by
    simpa [basis,Fin.sum_univ_succ,add_assoc] using (B.rep i).symm
  change triple (y i) (y j) (B.basis 0) = _
  rw [rep i,rep j]
  simp only [SiteFrame.det,triple_formula,Pi.add_apply,Pi.smul_apply,
    Center.det,v]
  simp only [zsmul_eq_mul,Int.cast_id]
  ring

theorem together (h : Center.Frame p r) (hi : i ∈ B.plane p) (hj : j ∈ B.plane p) :
    triple (y i) (y j) (eval y B.e) = 0 := by
  rw [B.determinant,h.parallel ((B.mem_plane ..).mp hj),Center.det_mul,Center.det_swap (B.v i) p,
    (B.mem_plane ..).mp hi,neg_zero,mul_zero,zero_mul]

theorem apart (h : Center.Frame p r) (hi : i ∈ B.plane p) (hj : j ∉ B.plane p)
    (hne : B.v i ≠ 0) : triple (y i) (y j) (eval y B.e) ≠ 0 := by
  have ne : Center.det (B.v i) r ≠ 0 := fun e => hne
    (by rw [h.parallel ((B.mem_plane ..).mp hi),e,zero_smul])
  rw [B.determinant,Center.det_swap,h.parallel ((B.mem_plane ..).mp hi),Center.det_mul,
    Center.det_swap (B.v j)]
  exact mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero ne
    (neg_ne_zero.mpr fun e => hj ((B.mem_plane ..).mpr e)))) B.ne

theorem vanish (hn : ∀ i, 0 ≤ t i) (ht : ∀ l, ∑ i, t i*y i l = (eval y B.e l:ℝ)) (h : Center.Frame p r)
    (ht' : ¬Confined (B.plane p) t) (hf : Cut y F) (hi : i ∈ B.plane p)
    (hne : B.v i ≠ 0) (hz : F i = 0) (he : ∑ m, t m*F m = 0) : False := by
  classical
  unfold Confined at ht'; push Not at ht'
  obtain ⟨j,hj,hj'⟩ := ht'
  have hj0 := (mem_filter.mp ((hf.confined hn he).mem
    ((hn j).lt_of_ne (Ne.symm hj')))).2
  apply hf.ne
  funext m
  obtain ⟨a,b,d,hd⟩ := resolve_three (B.apart h hi hj hne) (y m)
  let s l := (if l = i then a else 0)+(if l = j then b else 0)+d*t l
  have eq := hf.law.congr (t := Pi.single m 1) (u := s) (fun l => by
    simp [Pi.single_apply,s,ite_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ht,hd l])
  simpa [Pi.single_apply,s,ite_mul,add_mul,mul_assoc,sum_add_distrib,← mul_sum,hz,hj0,he] using eq

theorem two_vanish (hn : ∀ i, 0 ≤ t i) (ht : ∀ l, ∑ i, t i*y i l = (eval y B.e l:ℝ)) (h : Center.Frame p r)
    (ht' : ¬Confined (B.plane p) t) (hf : Cut y F) (hi : i ∈ B.plane p)
    (hj : j ∈ B.plane p) (hne : B.v i ≠ 0) (hi' : F i = 0) (hj' : F j = 0)
    (ha : ¬Parallel (y i) (y j)) : False := by
  classical
  obtain ⟨a,b,he⟩ := resolve_two ha (B.together h hi hj)
  apply B.vanish hn ht h ht' hf hi hne hi'
  rw [hf.law.congr (u := tri i j i a b 0) (fun l => by rw [ht,he,tri_sum,zero_mul,add_zero]),
    tri_sum,hi',hj']
  ring

theorem axis_positive (H : Tight y w c A) (ht : Cheap y w t B.e) (hi : B.v i = 0) :
    (1:ℝ) ≤ B.u i 0 := by
  classical
  suffices h : 0 < B.u i 0 by exact_mod_cast (show 1 ≤ B.u i 0 by omega)
  by_contra! hn
  have h : (B.u i 0:ℝ) ≤ 0 := by exact_mod_cast hn
  let s m := (if m = i then (1:ℝ) else 0) - B.u i 0*t m
  have hs m : 0 ≤ s m := by
    have a := mul_nonpos_of_nonpos_of_nonneg h (ht.fit m).1
    unfold s; split <;> linarith
  apply H.pointed hs (sum_pos' (fun m _ => hs m) ⟨i,mem_univ _,by
    simp only [s,ite_true]; linarith [mul_nonpos_of_nonpos_of_nonneg h (ht.fit i).1]⟩)
  intro l
  simp [s,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum,ht.value,ite_mul,B.collinear hi]


theorem only_axis (ha : Apart y) (hi : B.v i = 0) (hj : B.v j = 0) : i = j := by
  by_contra hne
  apply ha i j hne
  intro l m
  rw [B.collinear hi,B.collinear hj]
  simp; ring

end AxisBasis
end UniformCount.Columns
