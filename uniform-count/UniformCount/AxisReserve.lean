module

public import UniformCount.AxisMass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Reserve a unit step, charged at most one unit of mass. When there
is an axial column, spend it in full by mixing the given representation
with the representation on that column alone. -/

@[expose] public section
namespace UniformCount.Columns.AxisBasis
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {t w d : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {p r : Point} (B : AxisBasis y)

structure Reserve (w t d : I → ℝ) : Prop where
  fit : ∀ i, 0 ≤ d i ∧ d i ≤ w i
  cost : ∑ i, d i ≤ 1
  axis : ∀ i, B.v i = 0 → d i = w i
  off : ∀ i, B.v i ≠ 0 → d i < w i
  step : ∃ a : I → ℝ, (∀ i, 0 ≤ a i ∧ a i ≤ d i) ∧ ∀ l, ∑ i, a i*y i l = (eval y B.e l:ℝ)
  support : ∀ p, Confined (B.plane p) t → Confined (B.plane p) d

theorem reserve (H : Tight y w c A) (ht : Cheap y w t B.e) : ∃ d, B.Reserve w t d := by
  classical
  by_cases hn : ∀ i, B.v i ≠ 0
  · exact ⟨t,fun i => ⟨(ht.fit i).1,(ht.fit i).2.le⟩,ht.cost,fun i hi => (hn i hi).elim,
      fun i _ => (ht.fit i).2,⟨t,fun i => ⟨(ht.fit i).1,le_rfl⟩,ht.value⟩,fun _ h => h⟩
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  let r := 1/(B.u i 0:ℝ)
  have du := B.axis_positive H ht hi
  have pu : 0 < (B.u i 0:ℝ) := by linarith
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := (div_le_one pu).mpr du
  have e (l) : r*y i l = (eval y B.e l:ℝ) := by
    rw [B.collinear hi,Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_id,← mul_assoc]
    rw [show r*(B.u i 0:ℝ) = 1 from div_mul_cancel₀ _ pu.ne',one_mul]
  have on (p) : i ∈ B.plane p := by simp [hi,Center.det]
  by_cases le : r ≤ w i
  · refine ⟨Pi.single i (w i),fun j => ?_,by simpa using (H.hw i).2.le,fun j hj => ?_,
      fun j hj => ?_,⟨Pi.single i r,fun j => ?_,fun l => by simp [Pi.single_apply,ite_mul,e]⟩,
      fun p _ j hj => ?_⟩
    · by_cases h : j = i
      · subst j; simp [(H.hw i).1.le]
      simp [h,(H.hw j).1.le]
    · rw [B.only_axis H.apart hj hi,Pi.single_eq_same]
    · simp [show j ≠ i by rintro rfl; contradiction,(H.hw j).1]
    · by_cases h : j = i <;> simp [h,hr.le,le]
    simp [show j ≠ i by rintro rfl; exact hj (on p)]
  let s := (r-w i)/(r-t i)
  have den : 0 < r-t i := by linarith [ht.fit i]
  have ps : 0 ≤ s := div_nonneg (by linarith) den.le
  have ls : s ≤ 1 := (div_le_one den).mpr (by linarith [ht.fit i])
  let d j := s*t j + if j = i then (1-s)*r else 0
  have eq : d i = w i := by
    have hh : s*(r-t i) = r-w i := div_mul_cancel₀ _ den.ne'
    simp only [d,ite_true]; linarith
  have fit j : 0 ≤ d j ∧ d j ≤ w j := by
    by_cases he : j = i
    · subst j; rw [eq]; exact ⟨(H.hw i).1.le,le_rfl⟩
    simp only [d,ite_eq_right he,add_zero]
    exact ⟨mul_nonneg ps (ht.fit j).1,(mul_le_of_le_one_left (ht.fit j).1 ls).trans (ht.fit j).2.le⟩
  refine ⟨d,fit,?_,fun j hj => by rw [B.only_axis H.apart hj hi,eq],fun j hj => ?_,
    ⟨d,fun j => ⟨(fit j).1,le_rfl⟩,fun l => ?_⟩,fun p hp j hj => ?_⟩
  · simp only [d,sum_add_distrib,← mul_sum,sum_ite_eq',mem_univ,ite_true]
    linarith [mul_le_of_le_one_right ps ht.cost,
      mul_le_of_le_one_right (sub_nonneg.mpr ls) hr']
  · simp only [d,ite_eq_right (show j ≠ i by rintro rfl; contradiction),add_zero]
    exact (mul_le_of_le_one_left (ht.fit j).1 ls).trans_lt (ht.fit j).2
  · simp only [d,add_mul,ite_mul,zero_mul,mul_assoc,sum_add_distrib,← mul_sum,
      sum_ite_eq',mem_univ,ite_true,ht.value,e]
    ring
  simp [d,hp j hj,show j ≠ i by rintro rfl; exact hj (on p)]

variable {B}

namespace Reserve
variable (R : B.Reserve w t d)
include R

theorem left (i) : 0 ≤ (w-d) i := sub_nonneg.mpr (R.fit i).2
theorem le (i) : (w-d) i ≤ w i := sub_le_self _ (R.fit i).1
theorem zero (i) (h : B.v i = 0) : (w-d) i = 0 := sub_eq_zero.mpr (R.axis i h).symm
theorem total : (∑ i, w i)-1 ≤ ∑ i, (w-d) i := by
  simp only [Pi.sub_apply,sum_sub_distrib]; linarith [R.cost]

theorem mark (H : Tight y w c A) (ht : Cheap y w t B.e) (s : I → ℝ)
    (hs : Center.Open (w-d) s) (x : Point) (hx : Center.mix B.v s = Center.real x) :
    B.mark c x ∈ A := by
  obtain ⟨u,hu,he⟩ := R.step
  obtain ⟨a,z,ha,hz,h⟩ := B.lift he (H.cheap_zero ht) hx Int.ceil
  have pa : 0 ≤ a := by rw [ha]; exact sub_nonneg.mpr (Int.le_ceil _)
  have la : a < 1 := by rw [ha]; linarith [Int.ceil_lt_add_one (∑ i, s i*B.u i 0)]
  have fit i : 0 ≤ s i+a*u i ∧ s i+a*u i < w i ∧ (s i+a*u i = 0 → B.v i = 0) := by
    have pw := (H.hw i).1
    have su := mul_nonneg pa (hu i).1
    rcases hs i with ⟨h1,h2⟩|⟨h1,h2⟩
    · simp only [Pi.sub_apply,sub_eq_zero] at h1
      refine ⟨by linarith,?_,fun _ => by_contra fun e => (R.off i e).ne h1.symm⟩
      have hh := (hu i).2.trans_eq h1.symm
      linarith [mul_le_mul_of_nonneg_left hh pa,mul_lt_of_lt_one_left pw la]
    simp only [Pi.sub_apply] at h2
    exact ⟨by linarith,by linarith [mul_le_of_le_one_left (hu i).1 la.le,hu i],fun e => by linarith⟩
  rw [← hz]
  exact H.open_mark (H.crowded (fun i => ⟨(fit i).1,(fit i).2.1⟩)
    (fun i j hi hj => B.only_axis H.apart ((fit i).2.2 hi) ((fit j).2.2 hj))) h

end Reserve
end UniformCount.Columns.AxisBasis
