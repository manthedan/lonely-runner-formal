module

public import Gain55.Kernels
public import DoubleGap.ShiftCore

@[expose] public section

/-!
The shift bound (38) of §9, for the kernel (9) of a translation of denominator p.
-/

open MeasureTheory Set
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap

theorem ext_phi_nonneg (t : ℝ) : 0 ≤ fractPhi t :=
  mul_nonneg (Int.fract_nonneg t) (sub_nonneg.mpr (Int.fract_lt_one t).le)

theorem ext_phi_le (t : ℝ) : fractPhi t ≤ 1/4 := by
  unfold fractPhi
  nlinarith [sq_nonneg (Int.fract t - 1/2)]

/-- φ is subadditive, by the cases {u} + {v} < 1 and {u} + {v} ≥ 1. -/
theorem ext_phi_add_le (u v : ℝ) : fractPhi (u+v) ≤ fractPhi u + fractPhi v := by
  have hu := Int.fract_nonneg u
  have hv := Int.fract_nonneg v
  have hu' := Int.fract_lt_one u
  have hv' := Int.fract_lt_one v
  unfold fractPhi
  rcases lt_or_ge (Int.fract u + Int.fract v) 1 with h | h
  · have e : Int.fract (u+v) = Int.fract u + Int.fract v := Int.fract_eq_iff.mpr
      ⟨by linarith, h, ⌊u⌋ + ⌊v⌋, by push_cast; unfold Int.fract; ring⟩
    rw [e]
    nlinarith [mul_nonneg hu hv]
  · have e : Int.fract (u+v) = Int.fract u + Int.fract v - 1 := Int.fract_eq_iff.mpr
      ⟨by linarith, by linarith, ⌊u⌋ + ⌊v⌋ + 1, by push_cast; unfold Int.fract; ring⟩
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.mpr hu'.le) (sub_nonneg.mpr hv'.le)]

theorem ext_phi_nat_mul_le (p : ℕ) (t : ℝ) : fractPhi (p*t) ≤ p * fractPhi t := by
  induction p with
  | zero => simp [fractPhi]
  | succ p ih =>
    push_cast
    rw [add_mul, add_mul, one_mul, one_mul]
    exact (ext_phi_add_le _ _).trans (add_le_add ih le_rfl)

/-- The range of d_p used in (38). -/
theorem ext_shiftD_mem (p : ℕ) (t : ℝ) : shiftD p t ∈ Icc (0:ℝ) (p/4) := by
  unfold shiftD
  refine ⟨sub_nonneg.mpr (ext_phi_nat_mul_le p t), ?_⟩
  have := mul_le_mul_of_nonneg_left (ext_phi_le t) (Nat.cast_nonneg (α := ℝ) p)
  linarith [ext_phi_nonneg (p*t)]

/-- The layer count of (8): ⌊pt⌋ - ⌊t⌋ - (p-1)t ≤ 1 - 1/p. -/
theorem ext_shift_count_le {p : ℕ} (hp : 0 < p) (t : ℝ) :
    (⌊(p:ℝ)*t⌋:ℝ) - ⌊t⌋ ≤ ((p:ℝ)-1)*t + (1 - 1/p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 : ⌊(p:ℝ)*t⌋ < p*(⌊t⌋+1) := by
    rw [Int.floor_lt]
    push_cast
    exact mul_lt_mul_of_pos_left (Int.lt_floor_add_one t) hp'
  have h2 : (⌊(p:ℝ)*t⌋:ℝ) + 1 ≤ p*(⌊t⌋+1) := by exact_mod_cast h1
  have h3 := Int.floor_le ((p:ℝ)*t)
  have h4 : ((⌊(p:ℝ)*t⌋:ℝ) + 1)/p ≤ ⌊t⌋ + 1 := (div_le_iff₀ hp').mpr (by linarith)
  have h5 : (⌊(p:ℝ)*t⌋:ℝ) * (1 - 1/p) ≤ p*t * (1 - 1/p) :=
    mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr ((div_le_one hp').mpr (by exact_mod_cast hp)))
  have e1 : (⌊(p:ℝ)*t⌋:ℝ) - ((⌊(p:ℝ)*t⌋:ℝ) + 1)/p = ⌊(p:ℝ)*t⌋ * (1 - 1/p) - 1/p := by ring
  have e2 : (p:ℝ)*t * (1 - 1/p) = (p-1)*t := by field_simp
  linarith

/-- The increment of d_p over [B,A] is at least -2(p-1)(A-B). -/
theorem ext_shiftD_sub_le {p : ℕ} (hp : 0 < p) {A B : ℝ} (h : B ≤ A) :
    shiftD p B - shiftD p A ≤ 2*((p:ℝ)-1)*(A-B) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have i1 : IntervalIntegrable (fun t : ℝ => floorFn (p*t)) volume B A :=
    Monotone.intervalIntegrable fun s t h => floorMono (mul_le_mul_of_nonneg_left h hp'.le)
  have i2 : IntervalIntegrable floorFn volume B A := floorMono.intervalIntegrable
  have i3 : IntervalIntegrable (fun t : ℝ => ((p:ℝ)-1)*t) volume B A :=
    (by fun_prop : Continuous fun t : ℝ => ((p:ℝ)-1)*t).intervalIntegrable _ _
  have hI := intervalIntegral.integral_mono_on h (i1.sub i2) (i3.add intervalIntegrable_const)
    fun t _ => ext_shift_count_le hp t
  rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_add i3
      intervalIntegrable_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const, smul_eq_mul, area_all,
    intervalIntegral.integral_comp_mul_left floorFn hp'.ne', area_all, smul_eq_mul] at hI
  have hs (t : ℝ) : sawtoothVariance t = fractPhi t := rfl
  simp only [hs] at hI
  unfold shiftD
  have h2 := mul_le_mul_of_nonneg_left hI (by positivity : (0:ℝ) ≤ 2*p)
  have e : 2*(p:ℝ) * ((p:ℝ)⁻¹ * (((p*A)^2 - p*A + fractPhi (p*A) -
      ((p*B)^2 - p*B + fractPhi (p*B)))/2) - (A^2 - A + fractPhi A - (B^2 - B + fractPhi B))/2) =
      ((p*A)^2 - p*A + fractPhi (p*A) - ((p*B)^2 - p*B + fractPhi (p*B))) -
        p*(A^2 - A + fractPhi A - (B^2 - B + fractPhi B)) := by
    field_simp
  have e2 : 2*(p:ℝ) * ((p-1) * ((A^2 - B^2)/2) + (A-B)*(1 - 1/p)) =
      p*(p-1)*(A^2-B^2) + 2*(p-1)*(A-B) := by
    field_simp
  rw [e, e2] at h2
  linarith

/-- (38): the remainder of a prime shift is at most 2/(py) and 1/(4(p-1)xy). -/
theorem ext_shiftKernel_le {p : ℕ} (hp : 2 ≤ p) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    shiftKernel p x y ≤ min (2/(p*y)) (1/(4*((p:ℝ)-1)*x*y)) := by
  have hy : 0 < y := hx.trans_le hxy
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (0:ℝ) < p - 1 := by linarith
  have hden : 0 < p*((p:ℝ)-1)*x*y := by positivity
  unfold shiftKernel
  rw [abs_of_nonpos (by linarith)]
  refine le_min ?_ ?_
  · have h := ext_shiftD_sub_le (p := p) (by omega) (A := (x+y)/2) (B := -(x-y)/2) (by linarith)
    rw [div_le_div_iff₀ hden (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ p*y)
    refine h1.trans (le_of_eq ?_)
    ring
  · have h : shiftD p (-(x-y)/2) - shiftD p ((x+y)/2) ≤ p/4 := by
      linarith [(ext_shiftD_mem p (-(x-y)/2)).2, (ext_shiftD_mem p ((x+y)/2)).1]
    rw [div_le_div_iff₀ hden (by positivity)]
    have h1 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4*((p:ℝ)-1)*x*y)
    refine h1.trans (le_of_eq ?_)
    ring

theorem ext_shiftKernel_symm (p : ℕ) (x y : ℝ) : shiftKernel p x y = shiftKernel p y x := by
  unfold shiftKernel
  rw [abs_sub_comm, add_comm x y, mul_right_comm]

end LonelyRunner.Gain55
