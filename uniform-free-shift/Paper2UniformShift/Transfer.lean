module

public import Paper2UniformShift.Joins
public import Paper2UniformShift.Branch
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic

/-! # Exchange of the present displacement and the length `b` -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

open Classical in
/-- The indicator of a proposition, with values in `[0, ∞]`. -/
def chi (P : Prop) : ℝ≥0∞ := if P then 1 else 0

theorem chi_true {P : Prop} (h : P) : chi P = 1 := by simp [chi, h]
theorem chi_false {P : Prop} (h : ¬P) : chi P = 0 := by simp [chi, h]
theorem chi_le_one (P : Prop) : chi P ≤ 1 := by unfold chi; split_ifs <;> simp
theorem chi_and (P Q : Prop) : chi (P ∧ Q) = chi P * chi Q := by
  by_cases h : P <;> by_cases h' : Q <;> simp [chi, h, h']

theorem measurable_chi {β : Type*} [MeasurableSpace β] {P : β → Prop}
    (h : MeasurableSet {x | P x}) : Measurable fun x => chi (P x) := by
  classical
  unfold chi
  exact Measurable.ite h measurable_const measurable_const

/-- **The exchange of the present displacement and the length `b`.** Let `c + d t` be the relative
position of two runners. A displacement-weighted integral of a periodic function at the time when
the displacement becomes `b` factors after averaging over `b`. -/
theorem transfer {d : ℤ} (hd : d ≠ 0) (c : ℝ) {φ ψ χ : ℝ → ℝ≥0∞} (hφ : Measurable φ)
    (hψ : Measurable ψ) (hχ : Measurable χ) (hper : Function.Periodic χ 1) :
    ∫⁻ b in I01, ψ b * ∫⁻ t in I01, φ (Int.fract (c + d * t)) *
        χ (t + (b - Int.fract (c + d * t)) / d)
      = (∫⁻ x in I01, φ x) * ∫⁻ t in I01, ψ (Int.fract (c + d * t)) * χ t := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd
  have hfr : ∀ t : ℝ, Int.fract (c + d * (t + 1)) = Int.fract (c + d * t) := by
    intro t
    rw [mul_add, mul_one, ← add_assoc, Int.fract_add_intCast]
  have hbr : ∀ (n : ℕ), ∀ x ∈ I01, Int.fract (c + d * ((x + n - c) / d)) = x := by
    intro n x hx
    rw [mul_div_cancel₀ _ hd', add_sub_cancel, fract_add_natCast_of_mem hx]
  have hK : ENNReal.ofReal |(d : ℝ)|⁻¹ ≠ ∞ := ofReal_ne_top
  have hχn : ∀ n : ℕ, Measurable fun b : ℝ => χ ((b + n - c) / d) := fun n => by fun_prop
  -- the inner integral for a given `b`
  have h1 : ∀ b : ℝ, ∫⁻ t in I01, φ (Int.fract (c + d * t)) *
        χ (t + (b - Int.fract (c + d * t)) / d)
      = (∫⁻ x in I01, φ x) *
        ∑ n ∈ Finset.range d.natAbs, ENNReal.ofReal |(d : ℝ)|⁻¹ * χ ((b + n - c) / d) := by
    intro b
    rw [branch_formula hd c (Ψ := fun t => φ (Int.fract (c + d * t)) *
        χ (t + (b - Int.fract (c + d * t)) / d)) (fun t => by
          simp only [hfr]
          rw [show t + 1 + (b - Int.fract (c + d * t)) / d
            = t + (b - Int.fract (c + d * t)) / d + 1 by ring, hper]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← lintegral_mul_const _ hφ]
    refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [hbr n x hx]
    rw [show (x + n - c) / (d : ℝ) + (b - x) / d = (b + n - c) / d by rw [← add_div]; congr 1; ring]
    ring
  have h2 : ∫⁻ t in I01, ψ (Int.fract (c + d * t)) * χ t = ∑ n ∈ Finset.range d.natAbs,
      ∫⁻ x in I01, ψ x * (ENNReal.ofReal |(d : ℝ)|⁻¹ * χ ((x + n - c) / d)) := by
    rw [branch_formula hd c (Ψ := fun t => ψ (Int.fract (c + d * t)) * χ t)
      (fun t => by simp only [hfr, hper t])]
    refine Finset.sum_congr rfl fun n _ => setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [hbr n x hx]
    ring
  simp only [h1]
  rw [h2, ← lintegral_finsetSum _ (fun n _ => by have := hχn n; fun_prop),
    ← lintegral_const_mul _ (by
      refine Finset.measurable_fun_sum _ fun n _ => ?_
      have := hχn n; fun_prop)]
  refine lintegral_congr fun b => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by ring

end Paper2
