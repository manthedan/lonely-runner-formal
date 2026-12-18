module

public import UniformCount.FaceMinimum
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! In a plane, every independent pair exposes the entire sublist.
Project away one coordinate and take parity in the image lattice. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ}

theorem plane_exposed {i j : I} (h : ¬Parallel (y i) (y j))
    (hp : ∀ k, triple (y i) (y j) (y k) = 0) : ExposedPair y i j := by
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (normal_ne h)
  let c : XYZ := Pi.single l 1
  have hd : triple (y i) (y j) c ≠ 0 := by
    simpa [triple,c,Pi.single_apply,mul_ite] using (show normal (y i) (y j) l ≠ 0 from hl)
  let x : XYZ := -(∑ k, y k)
  have hz : triple (y i) (y j) x = 0 := by
    simp only [triple,x,Pi.neg_apply,Finset.sum_apply,mul_neg,mul_sum,sum_neg_distrib]
    unfold triple at hp
    rw [sum_comm,sum_eq_zero (fun k _ => hp k),neg_zero]
  obtain ⟨r,s,t,he⟩ := resolve_three hd x
  have ht : t = 0 := by
    have hsum := congrArg (Int.cast (R := ℝ)) hz
    simp only [triple,Int.cast_sum,Int.cast_mul,Int.cast_zero,he,mul_add,sum_add_distrib] at hsum
    have zero (a : XYZ) (ha : triple (y i) (y j) a = 0) (r : ℝ) :
        ∑ k, (normal (y i) (y j) k:ℝ)*(r*a k) = 0 := by
      simp_rw [mul_left_comm _ r,← mul_sum]
      have heq : ∑ k, (normal (y i) (y j) k:ℝ)*a k = 0 := by unfold triple at ha; exact_mod_cast ha
      rw [heq,mul_zero]
    rw [zero _ (hp i),zero _ (hp j),zero_add,zero_add] at hsum
    simp_rw [mul_left_comm _ t,← mul_sum] at hsum
    apply (mul_eq_zero.mp hsum).resolve_right
    unfold triple at hd; exact_mod_cast hd
  exact expose (c := i) (d := j) (A := r) (B := s) (C := 0) (D := 0)
    (fun k => by simpa [ht,x] using he k) le_rfl le_rfl

theorem ExposedPair.available {i j : I} (h : ExposedPair y i j) {z : I → ℤ}
    (he : ∀ l, 2 * eval y z l = y i l + y j l) : Available y (eval y z) := by
  obtain ⟨u,hu,hu'⟩ := h
  refine ⟨z,u,rfl,fun k => ⟨(hu k).le,fun e => ((hu k).ne' e).elim⟩,fun l => ?_⟩
  have h : 2*(eval y z l:ℝ) = y i l+(y j l:ℝ) := by exact_mod_cast he l
  rw [hu']; linarith

theorem plane_parities {a : XYZ} (ha : a ≠ 0) (hp : ∀ i, ∑ l, a l*y i l = 0) :
    ∃ g : I → Fin 2 → ZMod 2, ∀ i j, g i = g j →
      ∃ z : I → ℤ, ∀ l, 2 * eval y z l = y i l + y j l := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ha
  let v (i : I) (l : Fin 2) := y i (k.succAbove l)
  obtain ⟨g,hg⟩ := intrinsic_parities v
  refine ⟨g,fun i j h => ?_⟩
  obtain ⟨z,hz⟩ := hg i j h
  have eq (l) (hl : l ≠ k) : 2 * eval y z l = y i l + y j l := by
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hl
    simpa only [eval_apply,v] using hz u
  refine ⟨z,fun l => ?_⟩
  by_cases he : l = k
  · subst l
    have hval : ∑ l, a l * eval y z l = 0 := by
      simp_rw [eval_apply,mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      simp_rw [mul_left_comm _ (z i),← mul_sum,hp,mul_zero]
    apply mul_left_cancel₀ (show a k ≠ 0 from hk)
    apply sub_eq_zero.mp
    calc
      _ = ∑ l, (a l*(2*eval y z l) - a l*(y i l+y j l)) :=
        (sum_eq_single_of_mem k (mem_univ _) fun l _ hl => by rw [eq l hl,sub_self]).symm
      _ = 0 := by
        simp_rw [mul_left_comm _ (2:ℤ),mul_add,sum_sub_distrib,sum_add_distrib,← mul_sum,hval,hp]
        norm_num
  exact eq l he

theorem Rigid.plane_bound (hr : Rigid y) (ha : Apart y)
    (hp : ∀ i j k, triple (y i) (y j) (y k) = 0) : Fintype.card I ≤ 4 := by
  by_cases hn : Nontrivial I
  · obtain ⟨i,j,hij⟩ := exists_pair_ne I
    obtain ⟨g,hg⟩ := plane_parities (y := y) (normal_ne (ha i j hij)) (hp i j)
    have hi : Function.Injective g := by
      intro i j e
      by_contra hne
      obtain ⟨z,hz⟩ := hg i j e
      exact hr i j hne _ ((plane_exposed (ha i j hne) (hp i j)).available hz) hz
    simpa [Fintype.card_fun,ZMod.card] using Fintype.card_le_of_injective g hi
  have : Subsingleton I := not_nontrivial_iff_subsingleton.mp hn
  exact (Fintype.card_le_one_iff_subsingleton.mpr this).trans (by decide)

end UniformCount.Columns
