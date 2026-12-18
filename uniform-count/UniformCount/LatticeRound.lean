module

public import UniformCount.Incidence
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Round in a fibre of a fixed integral matrix. Coordinatewise floors
leave a discrepancy in a fixed finite box. Choose one integral preimage
of each possible discrepancy, without assuming a primitive image. -/

public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype J] in
theorem eval_apply (y : I → J → ℤ) (u : I → ℤ) (j : J) :
    eval y u j = ∑ i, u i * y i j := by
  simp [eval,Finset.sum_apply,zsmul_eq_mul]

theorem round_fibre (y : I → J → ℤ) :
    ∃ R : ℕ, ∀ (x : (eval y).range) (t : I → ℝ),
      (∀ j, ∑ i, t i * y i j = (x.val j : ℝ)) →
      ∃ u : I → ℤ, eval y u = x.val ∧ ∀ i, |(u i : ℝ) - t i| ≤ R := by
  classical
  let b (j) := ∑ i, |y i j|
  let E := Fintype.piFinset (fun j => Icc (-b j) (b j))
  have pick (e : J → ℤ) : ∃ z, e ∈ (eval y).range → eval y z = e := by
    by_cases he : e ∈ (eval y).range
    · obtain ⟨z,hz⟩ := he; exact ⟨z,fun _ => hz⟩
    exact ⟨0,fun h => (he h).elim⟩
  choose w hw using pick
  let R := E.sup fun e => weight (w e)
  refine ⟨R+1,?_⟩
  intro x t ht
  let a := fun i => ⌊t i⌋
  let e := x.val - eval y a
  have hf (i) : |t i - (a i : ℝ)| ≤ 1 := by
    rw [abs_le]; unfold a
    constructor <;> linarith [Int.floor_le (t i),Int.lt_floor_add_one (t i)]
  have he : e ∈ E := by
    refine Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr (abs_le.mp ?_)
    have he' : (e j : ℝ) = ∑ i, (t i - (a i : ℝ)) * y i j := by
      unfold e
      rw [Pi.sub_apply,eval_apply,Int.cast_sub,← ht,Int.cast_sum]
      simp only [sub_mul,sum_sub_distrib,Int.cast_mul]
    have h : |(e j : ℝ)| ≤ (b j : ℝ) := by
      rw [he']
      apply (abs_sum_le_sum_abs ..).trans
      unfold b
      rw [Int.cast_sum]
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,Int.cast_abs]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf _)
    exact_mod_cast h
  refine ⟨a+w e,?_,?_⟩
  · rw [map_add,hw _ ((eval y).range.sub_mem x.property ⟨a,rfl⟩)]
    exact add_sub_cancel ..
  intro i
  have h : (w e i).natAbs ≤ R :=
    (single_le_sum (f := fun i => (w e i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (le_sup (f := fun e => weight (w e)) he)
  have h' : |(w e i : ℝ)| ≤ R := by exact_mod_cast (show |w e i| ≤ (R:ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast h)
  rw [Pi.add_apply,Int.cast_add,Nat.cast_add,Nat.cast_one,abs_le]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hf i)
  rw [abs_le] at h'
  constructor <;> linarith

end UniformCount.Columns
