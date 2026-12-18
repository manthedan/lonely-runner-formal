module

public import UniformCount.FaceIncidence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Three distinct supported sites on the boundary are linearly independent.
The degree-one moment then supplies a fourth site. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {A : Finset (ZMod q)} {S T : Finset I}

theorem affine_moment (y : I → XYZ) (w : I → ℝ) (hm : 4 < ∑ i, w i)
    {x : XYZ} (n : XYZ) (hx : ∑ l, n l*x l ≠ 0) :
    ∃ t z, Witness y w t z ∧ ∑ l, n l*(eval y z l-x l) ≠ 0 := by
  let P : MvPolynomial (Fin 3) ℤ :=
    ∑ l, MvPolynomial.C (n l) * (MvPolynomial.X l + MvPolynomial.C (-x l))
  have hP : P.totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro l _
    apply (MvPolynomial.totalDegree_mul ..).trans
    rw [MvPolynomial.totalDegree_C,zero_add]
    exact (MvPolynomial.totalDegree_add ..).trans (by rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]; decide)
  have he v : MvPolynomial.eval v P = ∑ l, n l*(v l-x l) := by simp [P,sub_eq_add_neg]
  obtain ⟨t,z,ht,hz⟩ := polynomial_witness y w P (by rw [he]; simpa using hx)
    (by have : (P.totalDegree:ℝ) ≤ 1 := by exact_mod_cast hP
        linarith)
  exact ⟨t,z,ht,by rwa [he] at hz⟩

theorem Respects.sites {v F : I → ℝ} {d : I → ℤ} (hf : Respects y F)
    (ht : Witness y w t z) (hu : Witness y w u b) (hv : Witness y w v d)
    {r s : ℝ} (e : ∀ l, (eval y d l:ℝ) = r*eval y z l+s*eval y b l) :
    ∑ m, v m*F m = r*∑ m, t m*F m+s*∑ m, u m*F m := by
  have hh := hf (fun m => v m-(r*t m+s*u m)) (by
    simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum,
      ht.2.2,hu.2.2,hv.2.2,e,sub_self,implies_true])
  simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum,sub_eq_zero] at hh
  exact hh

namespace Tight
variable (H : Tight y w c A) {F G K v : I → ℝ} {d : I → ℤ}
include H

theorem above (h : Edge y w t z F) (hu : Witness y w u b) (hne : eval y z ≠ eval y b) :
    0 < ∑ m, u m*F m :=
  (sum_nonneg (fun m _ => mul_nonneg (hu.1 m).1 (h.cut.pos m))).lt_of_ne fun e =>
    hne ((H.edge_value h hu).mp e.symm)

theorem distinct_edges (h : Edge y w t z F) (h' : Edge y w u b G)
    (hne : eval y z ≠ eval y b) : ¬Parallel (eval y z) (eval y b) := by
  intro he
  have nz : eval y z ≠ 0 := by
    intro e
    have hh := h'.cut.law.two h'.wit h.wit (r := 0) (by simp [e])
    rw [zero_mul] at hh
    exact (H.above h' h.wit hne.symm).ne' hh
  obtain ⟨l,hl⟩ := Function.ne_iff.mp nz
  have h0 : (eval y z l:ℝ) ≠ 0 := by exact_mod_cast (show eval y z l ≠ 0 from hl)
  have eq (m) : (eval y b m:ℝ) = ((eval y b l:ℝ)/eval y z l)*eval y z m := by
    field_simp
    have h' : (eval y z l:ℝ)*eval y b m = eval y z m*(eval y b l:ℝ) := by exact_mod_cast he l m
    linarith
  exact (H.above h h'.wit hne).ne' (by rw [h.cut.law.two h.wit h'.wit eq,h.zero,mul_zero])

theorem edge_frame (h : Edge y w t z F) (h' : Edge y w u b G) (h'' : Edge y w v d K)
    (h1 : eval y z ≠ eval y b) (h2 : eval y z ≠ eval y d) (h3 : eval y b ≠ eval y d) :
    triple (eval y z) (eval y b) (eval y d) ≠ 0 := by
  intro e
  obtain ⟨r,s,eq⟩ := resolve_two (H.distinct_edges h h' h1) e
  have hh (L : I → ℝ) (hl : Respects y L) := hl.sites h.wit h'.wit h''.wit eq
  have hr := H.above h' h''.wit h3
  have hs := H.above h h''.wit h2
  rw [hh _ h'.cut.law,h'.zero,mul_zero,add_zero] at hr
  rw [hh _ h.cut.law,h.zero,mul_zero,zero_add] at hs
  have hp := pos_of_mul_pos_left hr (H.above h' h.wit h1.symm).le
  have hq := pos_of_mul_pos_left hs (H.above h h'.wit h1).le
  have he := h''.zero
  rw [hh _ h''.cut.law] at he
  exact (add_pos (mul_pos hp (H.above h'' h.wit h2.symm))
    (mul_pos hq (H.above h'' h'.wit h3.symm))).ne' he

theorem fourth_site (h : Edge y w t z F) (h' : Edge y w u b G) (h'' : Edge y w v d K)
    (h1 : eval y z ≠ eval y b) (h2 : eval y z ≠ eval y d) (h3 : eval y b ≠ eval y d) :
    ∃ s g, Witness y w s g ∧ eval y z ≠ eval y g ∧ eval y b ≠ eval y g ∧ eval y d ≠ eval y g := by
  have det := H.edge_frame h h' h'' h1 h2 h3
  let x := eval y z
  let f := eval y b-x
  let g := eval y d-x
  have e : triple f g x = triple (eval y z) (eval y b) (eval y d) := by
    simp only [triple_formula,f,g,x,Pi.sub_apply]; ring
  obtain ⟨s,l,hs,hl⟩ := affine_moment y w H.mass (x := x) (normal f g) (show triple f g x ≠ 0 by rwa [e])
  change triple f g (eval y l-x) ≠ 0 at hl
  refine ⟨s,l,hs,fun h => hl ?_,fun h => hl ?_,fun h => hl ?_⟩
  · rw [← h]; simp [triple,x]
  · rw [← h]; change triple f g f = 0; rw [triple_formula]; ring
  rw [← h]; change triple f g g = 0; rw [triple_formula]; ring

end Tight

end UniformCount.Columns
