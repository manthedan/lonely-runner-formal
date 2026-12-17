module

public import Gain55.LogComparison

@[expose] public section

/-!
For (33), subtract the constant lower value at the previous level.
Subtracting a second function of position would lose monotonicity.
Here index i corresponds to level j = i + 1.
-/
open Finset
noncomputable section
namespace LonelyRunner.Gain55

def priceFactor (θ a base : ℝ) (F : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  Real.exp (θ + a * (F i x - base))

/-- Include the initial 1 in the expansion. -/
def priceFloor (θ a base : ℝ) (A : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => Real.exp (θ + a * (A i - base))

def priceIncrement (θ a base : ℝ) (F : ℕ → ℝ → ℝ) (A : ℕ → ℝ)
    (i : ℕ) (x : ℝ) : ℝ :=
  priceFactor θ a base F i x - priceFloor θ a base A i

variable {θ a base : ℝ} {F : ℕ → ℝ → ℝ} {A : ℕ → ℝ}

/-- Each coefficient is nonnegative and nonincreasing in position. -/
theorem priceIncrement_bounds (ht : 0 ≤ θ) (ha : 0 ≤ a) (hb : base ≤ A 0)
    (hA : Monotone A) (hF : ∀ i, AntitoneOn (F i) (Set.Ioi 0))
    (hl : ∀ i, ∀ x ∈ Set.Ioi (0:ℝ), A i ≤ F i x) (i : ℕ) :
    (∀ x ∈ Set.Ioi (0:ℝ), 0 ≤ priceIncrement θ a base F A i x) ∧
      AntitoneOn (priceIncrement θ a base F A i) (Set.Ioi 0) := by
  constructor
  · intro x hx
    apply sub_nonneg.mpr
    cases i with
    | zero =>
      exact Real.one_le_exp_iff.mpr
        (add_nonneg ht (mul_nonneg ha (sub_nonneg.mpr (hb.trans (hl 0 x hx)))))
    | succ j =>
      exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((hA (Nat.le_succ j)).trans (hl _ x hx)) base) ha))
  · intro x hx y hy hxy
    exact sub_le_sub_right (Real.exp_le_exp.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hF i hx hy hxy) base) ha))) _

/-- Telescoping upper bound at every positive valuation. -/
theorem priceFactor_le_expansion (ha : 0 ≤ a) (x : ℝ) (hl : ∀ i, A i ≤ F i x)
    (θ base : ℝ) (n : ℕ) :
    priceFactor θ a base F n x ≤
      1 + ∑ i ∈ range (n+1), priceIncrement θ a base F A i x := by
  induction n with
  | zero => simp [priceIncrement, priceFloor]
  | succ n ih =>
    have h : priceFloor θ a base A (n+1) ≤ priceFactor θ a base F n x :=
      Real.exp_le_exp.mpr (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_sub_right (hl n) base) ha))
    rw [sum_range_succ, ← add_assoc]
    unfold priceIncrement at *
    linarith

end LonelyRunner.Gain55
