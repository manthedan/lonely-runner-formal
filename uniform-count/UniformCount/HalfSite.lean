module

public import UniformCount.PlaneParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! At total weight above seven, the vertex condition forces an
unsupported lattice point obtained with one or two half counts. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

theorem Vertex.cheap_half (h : Vertex y) (hi : Function.Injective y) (hn : ∀ i, y i ≠ 0)
    (hw : ∀ i, 0 < w i ∧ w i ≤ 1) (hm : 7 < ∑ i, w i) :
    ∃ (b : I → ℤ) (t : I → ℝ), (∀ i, (t i = 0 ∨ t i = 1/2) ∧ t i < w i) ∧
      0 < ∑ i, t i ∧ HullPoint y b t ∧ ¬Available y (eval y b) := by
  classical
  have len := sum_le_sum (s := univ) fun i _ => (hw i).2
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at len
  have hc : Fintype.card I = 8 := by
    have hh : 7 < Fintype.card I := by exact_mod_cast hm.trans_le len
    have := h.eight hi hn
    omega
  have single (i) (b) (he : eval y b + eval y b = y i) (hp : 1/2 < w i) :
      ∃ (b : I → ℤ) (t : I → ℝ), (∀ i, (t i = 0 ∨ t i = 1/2) ∧ t i < w i) ∧
        0 < ∑ i, t i ∧ HullPoint y b t ∧ ¬Available y (eval y b) := by
    have hh (l) : (eval y b l:ℝ) = 1/2*y i l := by
      have hv : (eval y b l:ℝ) + eval y b l = y i l := by
        exact_mod_cast (show eval y b l + eval y b l = y i l from congrFun he l)
      linarith
    refine ⟨b,fun j => if j = i then 1/2 else 0,?_,by norm_num,
      ⟨fun j => by dsimp only; split <;> norm_num,by norm_num,fun l => by simp [ite_mul,hh]⟩,?_⟩
    · intro j
      by_cases e : j = i
      · subst j; simp; simpa using hp
      simp [e,(hw j).1]
    exact fun ha => h.no_scale (hn i) ha (by norm_num : (0:ℝ) < 1/2) (by norm_num) hh
  obtain ⟨i,b,hb⟩ := (h.count hi hn).2 hc
  by_cases he : 1/2 < w i
  · exact single i b hb he
  have heavy (j) (hj : j ≠ i) : 1/2 < w j := by
    have diff := single_le_sum (s := univ.erase i) (f := fun l => 1-w l)
      (fun l _ => sub_nonneg.mpr (hw l).2) (mem_erase.mpr ⟨hj,mem_univ _⟩)
    have tot := sum_erase_add _ (fun l => 1-w l) (mem_univ i)
    conv_rhs at tot => rw [sum_sub_distrib,sum_const,card_univ,hc,nsmul_eq_mul,mul_one]
    rw [Nat.cast_ofNat] at tot
    linarith
  obtain ⟨j,k,hjk,c,hc'⟩ := h.eight_pair hi hn hc
  by_cases ej : j = i
  · subst j
    apply single k (c-b) _ (heavy k hjk.symm)
    rw [map_sub,sub_add_sub_comm,hc',hb]; abel
  by_cases ek : k = i
  · subst k
    apply single j (c-b) _ (heavy j hjk)
    rw [map_sub,sub_add_sub_comm,hc',hb]; abel
  let t (l : I) : ℝ := (if l = j then 1/2 else 0)+(if l = k then 1/2 else 0)
  have ht (l) : (t l = 0 ∨ t l = 1/2) ∧ t l < w l := by
    by_cases a : l = j
    · subst l; simp [t,hjk]; simpa using heavy j ej
    by_cases d : l = k
    · subst l; simp [t,hjk.symm]; simpa using heavy k ek
    simp [t,a,d,(hw l).1]
  have sum : ∑ l, t l = 1 := by norm_num [t,sum_add_distrib]
  have hv : HullPoint y c t := by
    refine ⟨fun l => by unfold t; split_ifs <;> norm_num,sum.le,fun l => ?_⟩
    have hh : (eval y c l:ℝ)+eval y c l = y j l+(y k l:ℝ) := by
      exact_mod_cast (show eval y c l + eval y c l = y j l + y k l from congrFun hc' l)
    simp only [t,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    linarith
  refine ⟨c,t,ht,by rw [sum]; norm_num,hv,fun ha => ?_⟩
  have eq := h _ ha t hv.1 hv.2.1 hv.2.2
  exact hjk (hi ((eq j (by norm_num [t,hjk])).trans (eq k (by norm_num [t,hjk.symm])).symm))

end UniformCount.Columns
