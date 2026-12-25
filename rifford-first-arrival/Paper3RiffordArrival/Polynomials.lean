module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-!
# The polynomials of Lemma 4.1

For `y = y₀ + N + θ` the number of summands on the left of (4.2) and (4.3) depends only on the
position of `θ` relative to `x` and `1 - x`. In each of the three regions `2 y⁵ Δ` is a polynomial,
where `Δ` is the difference of the two sides. This file writes these polynomials in closed form.

* `term1 t y = 60 t² (y - t)³ = y⁵ φ(t / y)` and `term2 t y = t² (y - t)⁴ (y + 8 t) = y⁵ t² ψ(t / y)`
  for `0 ≤ t ≤ y`;
* `prim1`, `prim2` are their discrete antiderivatives in `t`;
* `defect1 y x a b`, `defect2 y x a b` are `2 y⁵ Δ` when the sum over `e = x` has `a` summands and
  the sum over `e = -x` has `b` summands. They are polynomials in real `a` and `b`.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Finset

/-- `y⁵ φ(t / y)` for `0 ≤ t ≤ y`. -/
def term1 (t y : ℝ) : ℝ := 60 * t ^ 2 * (y - t) ^ 3

/-- `y⁵ t² ψ(t / y)` for `0 ≤ t ≤ y`. -/
def term2 (t y : ℝ) : ℝ := t ^ 2 * ((y - t) ^ 4 * (y + 8 * t))

/-- The discrete antiderivative of `term1`, of total degree 6. -/
def prim1 (z y : ℝ) : ℝ :=
  y ^ 3 * (20 * z ^ 3 + 30 * z ^ 2 + 10 * z) - y ^ 2 * (45 * z ^ 4 + 90 * z ^ 3 + 45 * z ^ 2)
    + y * (36 * z ^ 5 + 90 * z ^ 4 + 60 * z ^ 3 - 6 * z)
    - (10 * z ^ 6 + 30 * z ^ 5 + 25 * z ^ 4 - 5 * z ^ 2)

/-- The discrete antiderivative of `term2`, of total degree 8. -/
def prim2 (z y : ℝ) : ℝ :=
  y ^ 5 * (z ^ 3 / 3 + z ^ 2 / 2 + z / 6) + y ^ 4 * (z ^ 4 + 2 * z ^ 3 + z ^ 2)
    - y ^ 3 * (26 / 5 * z ^ 5 + 13 * z ^ 4 + 26 / 3 * z ^ 3 - 13 / 15 * z)
    + y ^ 2 * (22 / 3 * z ^ 6 + 22 * z ^ 5 + 55 / 3 * z ^ 4 - 11 / 3 * z ^ 2)
    - y * (31 / 7 * z ^ 7 + 31 / 2 * z ^ 6 + 31 / 2 * z ^ 5 - 31 / 6 * z ^ 3 + 31 / 42 * z)
    + (z ^ 8 + 4 * z ^ 7 + 14 / 3 * z ^ 6 - 7 / 3 * z ^ 4 + 2 / 3 * z ^ 2)

/-- `2 y⁵` times (right side minus left side) of (4.2), with `a` summands for `e = x` and `b`
summands for `e = -x`. -/
def defect1 (y x a b : ℝ) : ℝ :=
  2 * y ^ 6 - (prim1 (a + x) y - prim1 x y) - (prim1 (b - x) y - prim1 (-x) y)

/-- `2 y⁵` times (left side minus right side) of (4.3), with `a` summands for `e = x` and `b`
summands for `e = -x`. The constant is `I = 4 / 105`. -/
def defect2 (y x a b : ℝ) : ℝ :=
  (prim2 (a + x) y - prim2 x y) + (prim2 (b - x) y - prim2 (-x) y)
    - 2 * (4 / 105 * y ^ 8 - x ^ 2 * y ^ 5)

theorem prim1_step (z y : ℝ) : prim1 (z + 1) y - prim1 z y = term1 (z + 1) y := by
  unfold prim1 term1; ring

theorem prim2_step (z y : ℝ) : prim2 (z + 1) y - prim2 z y = term2 (z + 1) y := by
  unfold prim2 term2; ring

theorem sum_term1 (M : ℕ) (e y : ℝ) :
    ∑ j ∈ range M, term1 (j + 1 + e) y = prim1 (M + e) y - prim1 e y := by
  have h := sum_range_sub (fun j : ℕ => prim1 (j + e) y) M
  simp only [Nat.cast_zero, zero_add] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add_one, add_right_comm, prim1_step]

theorem sum_term2 (M : ℕ) (e y : ℝ) :
    ∑ j ∈ range M, term2 (j + 1 + e) y = prim2 (M + e) y - prim2 e y := by
  have h := sum_range_sub (fun j : ℕ => prim2 (j + e) y) M
  simp only [Nat.cast_zero, zero_add] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_add_one, add_right_comm, prim2_step]

/-- `defect1` with integer `a`, `b` is `2 y⁵ Δ` for (4.2). -/
theorem defect1_eq (y x : ℝ) (a b : ℕ) :
    defect1 y x a b = 2 * y ^ 6 - ∑ j ∈ range a, term1 (j + 1 + x) y
      - ∑ j ∈ range b, term1 (j + 1 + -x) y := by
  rw [sum_term1, sum_term1, defect1, ← sub_eq_add_neg]

/-- `defect2` with integer `a`, `b` is `2 y⁵ Δ` for (4.3). -/
theorem defect2_eq (y x : ℝ) (a b : ℕ) :
    defect2 y x a b = ∑ j ∈ range a, term2 (j + 1 + x) y + ∑ j ∈ range b, term2 (j + 1 + -x) y
      - 2 * (4 / 105 * y ^ 8 - x ^ 2 * y ^ 5) := by
  rw [sum_term2, sum_term2, defect2, ← sub_eq_add_neg (b : ℝ)]

end Paper3
