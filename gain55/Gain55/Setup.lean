module

public import Gain55.Small
public import DoubleGap.ArithMerge
public import DoubleGap.Shift

@[expose] public section

/-!
The exact radius and the small-hole hypothesis. Throughout this package n is
the real N of the paper, and V.card is the integer n. Use a clipped surplus
to track multiple hits without charging a triple three times for its pairs.
-/

open MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

def scale (V : Finset ℕ) : ℝ := (V.card:ℝ)/1.055

structure Almost (n : ℝ) (V : Finset ℕ) : Prop where
  large : 8 ≤ n
  pos : posSpeeds V
  mass : fracN n V = 1.055
  loss : holes n V ≤ 0.00000000000001

variable {n : ℝ} {V U : Finset ℕ}

theorem Almost.one (H : Almost n V) : 1 ≤ n := by linarith [H.large]
theorem Almost.nz (H : Almost n V) : 0 < n := by linarith [H.large]
theorem Almost.shift_bound (H : Almost n V) : ShiftBound n := shiftBound (by linarith [H.large])

theorem scale_rad (V : Finset ℕ) : rad (scale V) = 211/(400*(V.card:ℝ)) := by
  unfold rad scale
  by_cases h : (V.card:ℝ) = 0
  · simp [h]
  field_simp
  ring

theorem almost_of_small (hv : 2 ≤ V.card) (hp : posSpeeds V)
    (hl : volume.real (uncovered V (211/(400*V.card))) ≤ 1/100000000000000) :
    Almost (scale V) V := by
  have he : (2:ℝ) ≤ V.card := by exact_mod_cast hv
  have hn : 1.8 ≤ scale V := by unfold scale; rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.055)]; linarith
  have hm : fracN (scale V) V = 1.055 := by
    unfold fracN scale
    have : (0:ℝ) < V.card := by linarith
    field_simp
  have hD : holes (scale V) V ≤ 0.00000000000001 := by
    rw [holes, scale_rad]; linarith
  exact ⟨min_size hn hm.le hv hp hD,hp,hm,hD⟩

/-- The measure conclusion for up to eight speeds, without a height hypothesis. -/
theorem small_case (hv : 2 ≤ V.card) (h8 : V.card ≤ 8) (hp : posSpeeds V) :
    1/100000000000000 < volume.real (uncovered V (211/(400*V.card))) := by
  by_contra! h
  have ha := (almost_of_small hv hp h).large
  have hh : (V.card:ℝ) ≤ 8 := by exact_mod_cast h8
  unfold scale at ha
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1.055)] at ha
  linarith

def multi (n : ℝ) (V : Finset ℕ) : SF := (surplus n V).map (min 1)
def third (n : ℝ) (V : Finset ℕ) : SF := surplus n V - multi n V
def J (n : ℝ) (V : Finset ℕ) := min (av (third n V)) 0.055
def charge (n : ℝ) (V U : Finset ℕ) := av (X n U * multi n V)
def row (n : ℝ) (V : Finset ℕ) (v : ℕ) := av (arc n v * multi n V)
def weight (n : ℝ) (V : Finset ℕ) (v : ℕ) := 1 - n * row n V v

theorem av_nn {F : SF} (h : ∀ t, 0 ≤ F t) : 0 ≤ av F :=
  (map_zero av).symm.le.trans (av_mono h)

theorem multi_eq (n : ℝ) (V : Finset ℕ) (t) :
    multi n V t = min 1 (surplus n V t) := rfl

theorem multi_cases (n : ℝ) (V : Finset ℕ) (t) :
    (X n V t = 0 ∧ multi n V t = 0) ∨
    (X n V t = 1 ∧ multi n V t = 0) ∨
    (2 ≤ X n V t ∧ multi n V t = 1) := by
  simp only [multi_eq, surplus, sub_apply, cov_apply, X_apply]
  rcases Nat.lt_or_ge (hitCount V (rad n) t) 2 with h|h
  · interval_cases h' : hitCount V (rad n) t <;> norm_num
  · have h' : (2:ℝ) ≤ hitCount V (rad n) t := by exact_mod_cast h
    exact Or.inr (Or.inr ⟨h',by rw [min_eq_left (by linarith : (1:ℝ) ≤ (hitCount V (rad n) t:ℝ)),
      min_eq_left (by linarith)]⟩)

theorem multi_nn (n : ℝ) (V : Finset ℕ) (t) : 0 ≤ multi n V t :=
  le_min zero_le_one (surplus_nn _ _ _)

theorem multi_le (n : ℝ) (V : Finset ℕ) (t) : multi n V t ≤ 1 := min_le_left _ _

theorem charge_eq (n : ℝ) (V U : Finset ℕ) :
    charge n V U = ∑ v ∈ U, row n V v := by
  simp only [charge, X, Finset.sum_mul, map_sum, row]

theorem charge_nn (n : ℝ) (V U : Finset ℕ) : 0 ≤ charge n V U :=
  av_nn fun t => mul_nonneg (X_nn n U t) (multi_nn n V t)

theorem charge_mono (n : ℝ) {U W : Finset ℕ} (V : Finset ℕ) (h : U ⊆ W) :
    charge n V U ≤ charge n V W :=
  av_mono fun t => mul_le_mul_of_nonneg_right (X_mono n h t) (multi_nn n V t)

theorem row_range (hn : 1 ≤ n) (V : Finset ℕ) {v : ℕ} (hv : 0 < v) :
    0 ≤ row n V v ∧ row n V v ≤ 1/n := by
  refine ⟨av_nn fun t => mul_nonneg (arc_nn n v t) (multi_nn n V t), ?_⟩
  rw [← av_arc hn hv]
  exact av_mono fun t => mul_le_of_le_one_right (arc_nn n v t) (multi_le n V t)

theorem weight_range (hn : 1 ≤ n) (V : Finset ℕ) {v : ℕ} (hv : 0 < v) :
    0 ≤ weight n V v ∧ weight n V v ≤ 1 := by
  obtain ⟨hl,hu⟩ := row_range hn V hv
  have hn' : 0 < n := by linarith
  rw [le_div_iff₀ hn'] at hu
  unfold weight
  constructor <;> nlinarith

theorem weight_sum (hn : 0 < n) (V U : Finset ℕ) :
    (∑ v ∈ U, weight n V v) / n = fracN n U - charge n V U := by
  rw [charge_eq]
  simp only [weight, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, mul_one, fracN]
  field_simp

theorem third_nn (n : ℝ) (V : Finset ℕ) : 0 ≤ av (third n V) :=
  av_nn fun _ => sub_nonneg.mpr (min_le_right _ _)

theorem Almost.sur (H : Almost n V) : av (surplus n V) = 0.055 + holes n V := by
  rw [av_surplus, excess_formula H.one H.pos, H.mass]
  norm_num

theorem Almost.J_bounds (H : Almost n V) :
    0 ≤ J n V ∧ J n V ≤ 0.055 ∧ J n V ≤ av (third n V) ∧
      av (third n V) ≤ J n V + holes n V := by
  have hz : 0 ≤ holes n V := measureReal_nonneg
  refine ⟨le_min (third_nn _ _) (by norm_num), min_le_right _ _,min_le_left _ _,?_⟩
  unfold J
  rcases le_total (av (third n V)) 0.055 with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h, third, map_sub, H.sur]
    linarith [av_nn (multi_nn n V)]

theorem charge_identity (n : ℝ) (V : Finset ℕ) :
    charge n V V = 2 * av (surplus n V) - av (third n V) := by
  have eq : X n V * multi n V = surplus n V + multi n V := by
    apply SimpleFunc.ext
    intro t
    simp only [mul_apply, add_apply, surplus, sub_apply, cov_apply]
    rcases multi_cases n V t with ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
    · norm_num [h,h']
    · norm_num [h,h']
    · rw [h',min_eq_left (by linarith)]; ring
  rw [charge,eq,map_add,third,map_sub]; ring

theorem Almost.charge_bound (H : Almost n V) :
    charge n V V ≤ 0.11 + 2*holes n V - J n V := by
  rw [charge_identity,H.sur]
  linarith [H.J_bounds.2.2.1]

end LonelyRunner.Gain55
