module

public import UniformCount.SiteRelation
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A fractional combination with total coefficient one and a nonzero
coefficient of absolute value below one decreases the determinant. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

namespace SiteFrame

variable {v : Basis3} {p : ℕ} {b A : Fin 4 → ℤ} {T : Fin 4 → I → ℝ} {Z : Fin 4 → I → ℤ}
  {q : ℕ} {c : I → ZMod q} {a : ZMod q}

variable (C : Circuit y w v p b T Z)
include C

theorem Circuit.distinct {i j : Fin 4} (hi : b i ≠ 0) (hj : b j ≠ 0)
    (he : eval y (Z i) = eval y (Z j)) : i = j := by
  have nz (l : Fin 3) : v l ≠ 0 := by
    intro hh
    exact C.best.ne (by simpa [hh] using (proj_basis v l l).symm)
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact (nz j (by rw [← C.active j hj,he,sub_self])).elim
  | succ i =>
    cases j using Fin.cases with
    | zero => exact (nz i (by rw [← C.active i hi,he,sub_self])).elim
    | succ j =>
      by_contra hn
      have ne : i ≠ j := fun e => hn (congrArg Fin.succ e)
      have eq : v i = v j := by rw [← C.active i hi,← C.active j hj,he]
      have hh := proj_basis v i i
      rw [ite_eq_left rfl,eq,proj_basis,ite_eq_right ne] at hh
      exact C.best.ne hh.symm

theorem Circuit.divisible {r : ZMod p} (he : ∀ i, (A i : ZMod p) = r * b i) :
    ∃ z, ∑ i, A i • eval y (Z i) = (p:ℤ) • eval y z := by
  let : NeZero p := ⟨C.prime.ne_zero⟩
  have dv i : (p:ℤ) ∣ A i-r.val*b i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by simp [he])
  choose d hd using dv
  obtain ⟨z,hz⟩ := C.lift
  refine ⟨(r.val:ℤ) • z + ∑ i, d i • Z i,?_⟩
  have eq i : A i = (r.val:ℤ)*b i+p*d i := by linarith [hd i]
  simp only [eq,add_smul,mul_smul,sum_add_distrib,← smul_sum,map_add,map_zsmul,map_sum]
  rw [hz,smul_add,smul_comm (p:ℤ) (r.val:ℤ)]

theorem Circuit.smaller (hs : ∑ i, A i = p) (ha : ∀ i, A i ≠ 0 → b i ≠ 0)
    (hn : ∃ i : Fin 3, A i.succ ≠ 0 ∧ (A i.succ).natAbs < p) {z : I → ℤ}
    (he : ∑ i, A i • eval y (Z i) = (p:ℤ) • eval y z) :
    ¬Site y w (eval y z) := by
  intro hy
  obtain ⟨i,hi,hl⟩ := hn
  let x := eval y (Z 0)
  have hh : (p:ℤ) • (eval y z-x) = ∑ j : Fin 3, A j.succ • v j := by
    rw [smul_sub,← he,← hs,sum_smul,← sum_sub_distrib]
    rw [Fin.sum_univ_succ,show eval y (Z 0) = x from rfl,sub_self,zero_add]
    apply sum_congr rfl
    intro j _
    by_cases e : A j.succ = 0
    · simp [e]
    rw [← smul_sub,C.active j (ha _ e)]
  have eq := congrArg (proj v i) hh
  simp only [map_zsmul,map_sum,proj_basis] at eq
  simp only [zsmul_eq_mul,Int.cast_id,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true] at eq
  have nz : proj v i (eval y z-x) ≠ 0 := fun h =>
    mul_ne_zero hi C.best.ne (by rw [← eq,h,mul_zero])
  have hle := (C.best.replace _ _ hy nz).2
  have en := congrArg Int.natAbs eq
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul] at en
  exact (Nat.mul_lt_mul_of_pos_right hl (Int.natAbs_pos.mpr C.best.ne)).not_ge
    (by rw [← en]; exact Nat.mul_le_mul_left p hle)

theorem Circuit.excluded {r : ZMod p} (hr : r ≠ 0) (he : ∀ i, (A i : ZMod p) = r * b i)
    (hs : ∑ i, A i = p) (hl : ∀ i, (A i).natAbs < p) :
    ¬OpenCounts y w (fun m => ∑ j, ((A j:ℝ)/p)*T j m) := by
  let : Fact p.Prime := ⟨C.prime⟩
  rintro ⟨t,ht,hm⟩
  obtain ⟨z,hz⟩ := C.divisible he
  have ha i (hi : A i ≠ 0) : b i ≠ 0 := by
    intro e
    exact cast_ne hi (hl i) (by rw [he,e,Int.cast_zero,mul_zero])
  obtain ⟨i,hi⟩ := C.nonzero
  have hn : A i.succ ≠ 0 := by
    intro e
    exact mul_ne_zero hr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hi) (by rw [← he,e,Int.cast_zero])
  apply C.smaller hs ha ⟨i,hn,hl _⟩ hz
  obtain ⟨l,hl,_⟩ := exists_ne_zero_of_sum_ne_zero (C.wit 0).2.1.ne'
  refine ⟨t,z,⟨fun m => ⟨(ht m).1.le,fun _ => (ht m).2,fun e => ((ht m).1.ne' e).elim⟩,
    sum_pos (fun m _ => (ht m).1) ⟨_,hl⟩,fun k => ?_⟩,rfl⟩
  have e := congrFun hz k
  simp only [Finset.sum_apply,Pi.smul_apply] at e
  have hh := congrArg (Int.cast (R := ℝ)) e
  simp only [zsmul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_id,Int.cast_natCast] at hh
  rw [hm]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,fun j => (C.wit j).2.2 k,div_mul_eq_mul_div,← sum_div,hh]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast C.prime.ne_zero)

end SiteFrame

end UniformCount.Columns
