module

public import UniformCount.BoundarySites
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Reflection at half the sum of any four supported sites. Repeated
inputs reduce to a midpoint. For distinct inputs at least one is interior. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame

variable {I : Type} [Fintype I] {y : I → XYZ} {w t u : I → ℝ} {z b : I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace Tight
variable (H : Tight y w c A)
include H

theorem open_witness (h : OpenCounts y w t)
    (e : ∀ l, ∑ m, t m*y m l = (eval y z l:ℝ)) :
    ∃ s, Witness y w s z ∧ ∀ m, 0 < s m := by
  obtain ⟨s,hs,he⟩ := h
  obtain ⟨i,_,_⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ m, w m ≠ 0 by linarith [H.mass])
  exact ⟨s,⟨fun m => ⟨(hs m).1.le,fun _ => (hs m).2,fun f => ((hs m).1.ne' f).elim⟩,
    sum_pos (fun m _ => (hs m).1) ⟨i,mem_univ _⟩,fun l => (he l).trans (e l)⟩,fun m => (hs m).1⟩

theorem midpoint {x x' : XYZ} (hx : Site y w x) (hx' : Site y w x')
    (he : x+x' = eval y z+eval y z) : Site y w (eval y z) := by
  obtain ⟨t,d,ht,rfl⟩ := hx
  obtain ⟨u,g,hu,rfl⟩ := hx'
  by_cases hn : eval y d = eval y g
  · rw [← hn,← two_smul ℤ,← two_smul ℤ] at he
    exact ⟨t,d,ht,(smul_right_inj (by decide : (2:ℤ) ≠ 0)).mp he⟩
  have ho : OpenCounts y w (fun m => (t m+u m)/2) := by
    have le i := (ht.lift (fun m => (H.hw m).1)).1 i
    have le' i := (hu.lift (fun m => (H.hw m).1)).1 i
    exact H.mixed ht hu hn (fun i => by constructor <;> linarith [le i,le' i])
      (fun i h => by linarith [le' i]) (fun i h => by linarith [le i])
  obtain ⟨s,hs,_⟩ := H.open_witness (z := z) ho (by
    intro l
    simp only [div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,ht.2.2,hu.2.2]
    have hh := congrArg (Int.cast (R := ℝ)) (congrFun he l)
    simp only [Pi.add_apply,Int.cast_add] at hh
    linarith)
  exact ⟨s,z,hs,rfl⟩

theorem one_open {T : Fin 4 → I → ℝ} {Z : Fin 4 → I → ℤ}
    (ht : ∀ i, Witness y w (T i) (Z i)) (hd : Function.Injective (fun i => eval y (Z i))) :
    ∃ i, OpenCounts y w (T i) := by
  classical
  by_contra! h
  choose F hf he using fun i => separate_edge (fun m => (H.hw m).1)
    ((ht i).lift (fun m => (H.hw m).1)).1 (h i)
  exact H.boundary_card (fun i => ⟨ht i,hf i,he i⟩) hd

theorem reflect_distinct {Z : Fin 4 → I → ℤ} {T : Fin 4 → I → ℝ}
    (ht : ∀ i, Witness y w (T i) (Z i)) (hd : Function.Injective (fun i => eval y (Z i)))
    (e : ∑ i, eval y (Z i) = eval y z+eval y z) :
    ∃ i, Site y w (eval y z-eval y (Z i)) := by
  obtain ⟨k,hk⟩ := H.one_open ht hd
  obtain ⟨s,hs,hp⟩ := H.open_witness hk (ht k).2.2
  let U := Function.update T k s
  have hu i : Witness y w (U i) (Z i) := by
    by_cases hi : i = k
    · subst i; simpa [U] using hs
    simpa [U,Function.update_of_ne hi] using ht i
  let B (i j : Fin 4) : ℝ := 1/2 - if i = j then 1 else 0
  have hr : Reflection.Rows B (1/2) := by
    refine ⟨by norm_num,fun i => ?_,fun i => ?_,fun i j h => by simp [B,h]⟩
    · norm_num [B,sum_sub_distrib]
    norm_num [B]
  obtain ⟨i,hi⟩ := H.reflect hr hu (base := k) (by simpa [U] using hp) hd
  have eq l : ∑ m, Reflection.row B (fun j => U j m) i*y m l = (eval y (z-Z i) l:ℝ) := by
    simp only [Reflection.row,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [← mul_sum,fun j => (hu j).2.2 l]
    have hh := congrArg (Int.cast (R := ℝ)) (congrFun e l)
    simp only [Finset.sum_apply,Int.cast_sum,Pi.add_apply,Int.cast_add] at hh
    simp only [B,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq,mem_univ,
      ite_true,← mul_sum,map_sub,Pi.sub_apply,Int.cast_sub]
    linarith
  obtain ⟨v,hv,_⟩ := H.open_witness hi eq
  exact ⟨i,v,_,hv,map_sub ..⟩

end Tight


theorem Tight.half_four (H : Tight y w c A) {x : Fin 4 → XYZ}
    (hx : ∀ i, Site y w (x i)) (e : ∑ i, x i = eval y z+eval y z) :
    ∃ i, Site y w (eval y z-x i) := by
  classical
  by_cases hd : Function.Injective x
  · choose T Z ht he using hx
    simp_rw [← he] at e ⊢
    exact H.reflect_distinct ht (by simpa only [he] using hd) e
  unfold Function.Injective at hd
  push Not at hd
  obtain ⟨i,j,hij,hn⟩ := hd
  have aux : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4, i ∉ ({j,k,l} : Finset _) ∧
      j ∉ ({k,l} : Finset _) ∧ k ≠ l ∧ univ = ({i,j,k,l} : Finset _) := by decide
  obtain ⟨k,l,hi,hj,hkl,hu⟩ := aux i j hn
  rw [hu,sum_insert hi,sum_insert hj,Finset.sum_pair hkl,hij] at e
  refine ⟨i,?_⟩
  obtain ⟨_,b,_,hb⟩ := hx j
  rw [hij,← hb,← map_sub]
  apply H.midpoint (hx k) (hx l)
  rw [map_sub,hb]
  apply add_left_cancel (a := x j+x j)
  calc
    _ = eval y z+eval y z := by rwa [add_assoc]
    _ = _ := by abel

end UniformCount.Columns
