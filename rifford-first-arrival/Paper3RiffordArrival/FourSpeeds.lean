module

public import Paper3RiffordArrival.SmallCases
public import Paper3RiffordArrival.ChainSearch
public import Paper3RiffordArrival.Cover
import Paper3RiffordArrival.Arrival
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Four speeds

`S₄ = 31/45`. The manuscript quotes the upper bound from a separate computation that it does not
reproduce. The proof here is self-contained. Write `1 < a < b < c` for the speeds and suppose that no
value `s < 31/9` is good, so that the trains of `a, b, c` cover `[1, 31/9)`.

* If `a > 6`, three gaps of the train of `a` lie in `[1, 31/9)`: with `m = ⌈(a - 1) / 5⌉` these are the gaps
  with indices `m`, `2m - 1` and `3m - 3`. The trains of `b` and `c` cover them. In units of the period of
  `a`, only the two ratios `a / b`, `a / c` and two offsets matter, and a certificate for `Cover.check` with
  `46` inner nodes shows that this is impossible.
* If `81/31 < a ≤ 6`, the gap with index `1` lies in `[1, 31/9)`. This gives `b < 2a` and `c < 4a`, and the
  chain search with these bounds is finite.
* If `a ≤ 81/31`, an incomplete gap gives `b < 13a/3`. A chain search for the three speeds `1, a, b` with
  larger margins gives a value `s < 3` at which the runners `a, b` are at distance at least `1/4` from their
  start. The runner `c` has to cover a neighborhood of it, so `c ≤ 8b`, and again the chain search is
  finite.

All chain searches are evaluated by the kernel.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Set

/-! ### The lower bound -/

theorem affineSpeeds4 : AffineSpeeds ![11, 24, 36, 99] ![11, 25, 37, 100] := by decide +kernel

theorem isChain4 : List.IsChain (AffineJump 5 ![11, 24, 36, 99] ![11, 25, 37, 100])
    ((0, 1) :: [(3, 11), (2, 6), (1, 6), (3, 26), (2, 11), (3, 31)]) := by
  decide +kernel

theorem endGood4 : EndGood 5 (fam ![11, 24, 36, 99] ![11, 25, 37, 100] 1) (3, 31) ![0, 1, 2, 6] := by
  decide +kernel

theorem endGood4' : EndGood 5 ![11, 24, 36, 99] (3, 31) ![0, 1, 2, 6] := by decide +kernel

/-- The exact first arrival of `(11m, 24m + 1, 36m + 1, 99m + 1)` for `m = n + 1 ≥ 2`. -/
theorem isLeast_fam4 {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (arrivals fun i => (fam ![11, 24, 36, 99] ![11, 25, 37, 100] n i : ℝ))
      (341 * (n + 1) / (5 * (99 * (n + 1) + 1))) := by
  have h := isLeast_fam affineSpeeds4 isChain4 rfl (by decide) endGood4 endGood4' hn
  have e : (341 * (n + 1) / (5 * (99 * (n + 1) + 1)) : ℝ) = (31 : ℕ) / ((4 : ℕ) + 1) *
      (((11 : ℕ) + (11 : ℕ) * n) / ((100 : ℕ) + (99 : ℕ) * n)) := by
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring
  rw [e]
  exact h

theorem four_le_SInt : ((31 / 45 : ℝ) : EReal) ≤ SInt 4 := by
  have h := le_SInt_of_fam affineSpeeds4 isChain4 rfl (by decide) endGood4 endGood4'
  have e : (31 / 45 : ℝ) = (31 : ℕ) / ((4 : ℕ) + 1) * ((11 : ℕ) / (99 : ℕ)) := by norm_num
  rw [e]
  exact h

/-! ### The case `a > 6` -/

/-- The gap `[5j + 1, 5j + 4]`, in units of a fifth of the period of `a`, relative to `n` times the gap
`m`. The unknowns are `(1, q, r, x, y)`, with `q = a / b`, `r = a / c` and the offsets `x, y`. -/
def window4 (n j : ℤ) : Cover.Window where
  left := [5 * j + 1]
  right := [5 * j + 4]
  trains := [⟨[0, 0, 0, -n], [0, 5], [0, 1]⟩, ⟨[0, 0, 0, 0, -n], [0, 0, 5], [0, 0, 1]⟩]

/-- The constraints `0 < 1`, `q < 1`, `r < q`, `0 < r`, `0 ≤ x < 5q`, `0 ≤ y < 5r` and `1 < 4r`. -/
def constraints4 : List Cover.Constraint :=
  [(true, [1]), (true, [1, -1]), (true, [0, 1, -1]), (true, [0, 0, 1]), (false, [0, 0, 0, 1]),
    (true, [0, 5, 0, -1]), (false, [0, 0, 0, 0, 1]), (true, [0, 0, 5, 0, -1]), (true, [-1, 0, 4])]

/-- The certificate for the case `a > 6`. -/
def cert4 : Cover.Tree :=
  .point 0 [1] [1] [1, 3] (.train 1 [1, 0, 1, 0, 0, 1] (.next (.point 0 [0, 6, 0, -1] [1, 0, 1]
  [1, 1, 0, 1, 2] (.train 2 [1] (.leaf [2, 3, 3]) (.train 1 [1, 0, 1, 0, 1, 1, 0, 0, 0, 1] (.next
  (.cut [-4, 0, 6, 0, -1] (.point 1 [-4] [1] [1, 0, 0, 0, 0, 0, 3] (.train 0 [1, 2, 2, 0, 6, 2,
  0, 0, 4] (.next (.point 1 [0, 1, 0, -2] [1, 0, 1] [4, 7, 5, 0, 0, 0, 4] (.train 1 [1] (.leaf
  [2, 3, 3]) (.train (-1) [8, 7, 41, 68, 84, 0, 136] (.next (.point 1 [0, 0, -4, 0, -2] [1, 0, 1,
  0, 1] [22, 30, 13, 11, 0, 0, 10, 0, 22] (.train 1 [1, 0, 1] (.leaf [11, 18, 10, 0, 0, 0, 6])
  (.train 0 [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [1, 0, 2, 4, 2, 0, 8, 0, 0, 0, 17]))
  (.done)))) (.leaf [1, 2, 2, 0, 0, 0, 0, 12, 4])) (.train (-1) [2, 11, 12, 0, 12, 0, 0, 24, 0,
  0, 0, 0, 3] (.next (.point 1 [0, 0, -4, 0, -2] [1, 0, 1] [10, 18, 11, 0, 6, 0, 6, 0, 0, 12]
  (.train 0 [1, 2, 4, 4, 6, 0, 8] (.next (.point 1 [0, 1, 0, -2] [1, 0, 1, 0, 1] [24, 31, 17, 12,
  0, 0, 4, 0, 24] (.train 1 [1] (.leaf [2, 3, 3]) (.train 0 [1, 0, 1] (.leaf [32, 33, 7, 0, 0, 0,
  0, 12]) (.done)))) (.leaf [3, 2, 0, 4, 6, 0, 0, 0, 0, 24])) (.train 0 [1] (.leaf [2, 3, 3])
  (.done)))) (.next (.point 1 [0, 0, 1, 0, -2] [1, 0, 1] [20, 21, 7, 0, 12, 0, 12, 0, 0, 24]
  (.train 1 [5, 0, 4, 8, 6, 0, 16, 0, 0, 0, 23] (.next (.cut [1, 6, 0, -2] (.point 2 [-14] [1]
  [2, 0, 1, 2, 0, 1, 0, 0, 0, 2] (.train (-1) [42, 112, 228, 3, 175, 0, 0, 100] (.next (.point 2
  [0, -4, 0, -3] [1, 0, 1] [17, 24, 10, 0, 0, 0, 0, 0, 0, 0, 0, 9] (.train 0 [1] (.leaf [2, 3,
  3]) (.train (-2) [140, 230, 416, 0, 69, 0, 403, 0, 248] (.next (.point 2 [0, 0, -9, 0, -3] [1,
  0, 1, 0, 1] [16, 12, 0, 10, 0, 0, 3, 0, 9] (.train 0 [1, 0, 1] (.leaf [52, 63, 23, 0, 0, 0, 0,
  18]) (.train (-1) [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [7, 5, 5, 0, 18, 0, 0, 0, 0, 15]))
  (.done)))) (.leaf [1, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 5])) (.train (-2) [36, 92, 69, 0, 147,
  0, 2, 0, 46] (.next (.point 2 [0, 0, -9, 0, -3] [1, 0, 1] [32, 45, 25, 0, 0, 0, 18] (.train
  (-1) [40, 0, 42, 112, 219, 0, 175, 0, 0, 94] (.next (.point 2 [0, -4, 0, -3] [1, 0, 1, 0, 1]
  [60, 50, 0, 24, 0, 0, 15, 0, 63, 0, 18] (.train 0 [1] (.leaf [2, 3, 3]) (.train (-1) [1, 0, 1]
  (.leaf [7, 10, 5, 0, 0, 0, 3]) (.done)))) (.leaf [28, 0, 37, 42, 0, 0, 135, 0, 75, 0, 0, 0, 0,
  0, 280])) (.train (-1) [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [7, 17, 18, 0, 0, 0, 0, 15, 0,
  13, 0, 0, 68])) (.done)))) (.point 1 [0, 6, 0, -2] [1, 0, 0, 1, 0, 1] [1, 1] (.train 2 [1]
  (.leaf [2, 0, 3, 3]) (.train 1 [1, 0, 0, 1] (.leaf [11, 0, 9, 1, 0, 0, 0, 0, 6]) (.done)))))
  (.leaf [8, 17, 15, 4, 16, 0, 0, 0, 0, 24])) (.train 1 [1] (.leaf [2, 3, 3]) (.done)))) (.leaf
  [1, 6, 4, 0, 4, 0, 0, 24, 16]))) (.done)))) (.point 0 [0, 0, 6, 0, -1] [1, 0, 0, 1, 0, 1] [1,
  1] (.train 2 [1, 0, 0, 1] (.leaf [2, 0, 2, 0, 1, 1, 0, 0, 4]) (.train 2 [1] (.leaf [2, 0, 3,
  3]) (.done))))) (.next (.cut [-4, 0, 11, 0, -1] (.point 1 [-4] [1] [1, 0, 3, 2, 1, 0, 0, 2, 0,
  0, 0, 0, 0, 1] (.train 0 [5, 12, 18, 0, 40, 12, 0, 0, 0, 0, 0, 0, 0, 6] (.next (.point 1 [0, 1,
  0, -2] [1, 0, 1] [4, 7, 5, 0, 0, 0, 4] (.train 1 [1] (.leaf [2, 3, 3]) (.train 1 [8, 7, 41, 68,
  84, 0, 136] (.next (.point 1 [0, 0, 6, 0, -2] [1, 0, 1, 0, 1] [22, 30, 13, 11, 0, 0, 10, 0, 22]
  (.train 1 [1, 0, 1] (.leaf [11, 18, 10, 0, 0, 0, 6]) (.train 2 [1] (.leaf [2, 3, 3]) (.done))))
  (.leaf [2, 0, 38, 93, 140, 0, 220, 0, 0, 0, 0, 0, 0, 0, 0, 51])) (.done)))) (.leaf [1, 4, 6, 0,
  4, 0, 0, 16, 0, 0, 0, 0, 0, 2])) (.train 0 [1, 10, 13, 1, 12, 0, 0, 24] (.next (.point 1 [0, 0,
  1, 0, -2] [1, 0, 1] [20, 51, 37, 0, 12, 0, 12, 0, 0, 24] (.train 1 [16, 7, 29, 44, 56, 0, 88]
  (.leaf [6, 9, 5, 8, 12, 0, 0, 0, 0, 48]) (.train 1 [1] (.leaf [2, 3, 3]) (.done)))) (.next
  (.point 1 [0, 0, 6, 0, -2] [1, 0, 1] [10, 18, 11, 0, 6, 0, 6, 0, 0, 12] (.train 1 [8, 0, 7, 18,
  28, 0, 44, 0, 0, 0, 0, 0, 0, 0, 0, 12] (.leaf [3, 2, 0, 4, 6, 0, 0, 0, 0, 24]) (.train 2 [1]
  (.leaf [2, 3, 3]) (.done)))) (.leaf [2, 13, 20, 0, 20, 0, 0, 40, 0, 0, 0, 0, 0, 11])))
  (.done)))) (.point 0 [0, 0, 11, 0, -1] [1, 0, 0, 1, 0, 1] [1, 1] (.train 2 [1, 0, 0, 1] (.leaf
  [2, 0, 2, 0, 1, 1, 0, 0, 4]) (.train 3 [1] (.leaf [2, 0, 3, 3]) (.done))))) (.next (.point 0
  [0, 0, 16, 0, -1] [1, 0, 1, 0, 1] [6, 11, 3, 8, 0, 0, 16, 0, 0, 0, 0, 0, 2] (.train 2 [1, 0, 1]
  (.leaf [10, 14, 0, 15, 11, 0, 0, 0, 0, 0, 0, 0, 4, 4]) (.train 4 [1] (.leaf [2, 3, 3])
  (.done)))) (.leaf [4, 5, 1, 0, 10, 0, 0, 0, 0, 0, 4, 14])))) (.done)))) (.leaf [1, 0, 0, 4, 0,
  0, 1, 0, 0, 1])) (.train 1 [1, 0, 1, 1, 0, 0, 0, 1] (.next (.point 0 [0, 0, 6, 0, -1] [1, 0, 1]
  [1, 1, 0, 1, 2, 2] (.train 1 [1, 0, 1, 0, 1, 0, 0, 1] (.next (.cut [-4, 6, 0, -1] (.point 1
  [-4] [1] [2, 0, 3, 3, 0, 0, 0, 6] (.train 0 [1, 2, 4, 0, 4, 0, 0, 0, 8] (.next (.point 1 [0, 1,
  0, -2] [1, 0, 1] [2, 3, 1, 0, 0, 0, 0, 0, 0, 6] (.train 1 [1] (.leaf [2, 3, 3]) (.train 0 [1,
  0, 1, 6, 6, 0, 8, 0, 0, 12] (.next (.point 1 [0, 0, 1, 0, -2] [1, 0, 1, 0, 1] [28, 27, 9, 14,
  0, 0, 8, 0, 28] (.train 1 [1, 0, 1] (.leaf [22, 33, 17, 0, 0, 0, 0, 12]) (.train 1 [1] (.leaf
  [2, 3, 3]) (.done)))) (.next (.cut [1, 0, 6, 0, -2] (.point 2 [-14] [1] [2, 0, 1, 2, 0, 1, 0,
  0, 0, 2] (.train (-2) [36, 92, 69, 0, 147, 0, 2, 0, 46] (.next (.point 2 [0, -9, 0, -3] [1, 0,
  1] [32, 45, 25, 0, 0, 0, 18] (.train (-1) [1] (.leaf [2, 3, 3]) (.train (-1) [40, 0, 42, 112,
  219, 0, 175, 0, 0, 94] (.next (.point 2 [0, 0, -4, 0, -3] [1, 0, 1, 0, 1] [60, 50, 0, 24, 0, 0,
  15, 0, 63, 0, 18] (.train (-1) [1, 0, 1] (.leaf [7, 10, 5, 0, 0, 0, 3]) (.train 0 [1] (.leaf
  [2, 3, 3]) (.done)))) (.leaf [28, 0, 57, 42, 0, 0, 155, 0, 55, 0, 0, 0, 0, 0, 0, 280]))
  (.done)))) (.leaf [5, 17, 8, 0, 0, 0, 0, 1, 0, 19, 0, 0, 34])) (.train (-1) [42, 112, 228, 3,
  175, 0, 0, 100] (.next (.point 2 [0, 0, -4, 0, -3] [1, 0, 1] [17, 24, 10, 0, 0, 0, 0, 0, 0, 0,
  0, 9] (.train (-2) [140, 230, 416, 0, 69, 0, 403, 0, 248] (.next (.point 2 [0, -9, 0, -3] [1,
  0, 1, 0, 1] [16, 12, 0, 10, 0, 0, 3, 0, 9] (.train (-1) [1] (.leaf [2, 3, 3]) (.train 0 [1, 0,
  1] (.leaf [52, 63, 23, 0, 0, 0, 0, 18]) (.done)))) (.leaf [7, 5, 5, 0, 18, 0, 0, 0, 0, 15]))
  (.train 0 [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [1, 4, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 5, 5]))
  (.done)))) (.point 1 [0, 0, 6, 0, -2] [1, 0, 0, 1, 0, 1] [1, 1] (.train 1 [1, 0, 0, 1] (.leaf
  [11, 0, 9, 1, 0, 0, 0, 0, 6]) (.train 2 [1] (.leaf [2, 0, 3, 3]) (.done))))) (.leaf [1, 2, 2,
  0, 2, 0, 0, 0, 0, 0, 3]))) (.done)))) (.leaf [1, 2, 2, 2, 0, 0, 0, 12])) (.train 0 [1, 6, 6, 0,
  8, 0, 0, 12] (.next (.point 1 [0, 0, 1, 0, -2] [1, 0, 1] [4, 7, 5, 0, 0, 0, 4] (.train 0 [1, 0,
  1, 2, 4, 0, 4, 0, 0, 0, 8] (.next (.point 1 [0, 1, 0, -2] [1, 0, 1, 0, 1] [44, 35, 1, 22, 0, 0,
  20, 0, 44] (.train 1 [1] (.leaf [2, 3, 3]) (.train 1 [1, 0, 1] (.leaf [22, 21, 5, 0, 0, 0, 12])
  (.done)))) (.leaf [3, 7, 6, 6, 0, 0, 4, 0, 0, 24])) (.train 1 [1] (.leaf [2, 3, 3]) (.done))))
  (.leaf [1, 2, 2, 0, 0, 0, 0, 12, 8])) (.done)))) (.point 0 [0, 6, 0, -1] [1, 0, 0, 1, 0, 1] [1,
  1] (.train 2 [1] (.leaf [2, 0, 3, 3]) (.train 2 [1, 0, 0, 1] (.next (.cut [-4, 0, 11, 0, -1]
  (.point 1 [-4] [1] [4, 0, 15, 9, 0, 6, 0, 0, 0, 0, 12] (.train 0 [1, 2, 6, 0, 0, 8, 0, 4]
  (.next (.point 1 [0, 1, 0, -2] [1, 0, 1] [12, 13, 7, 0, 8, 0, 0, 20, 0, 12] (.train 1 [1]
  (.leaf [2, 3, 3]) (.train (-1) [56, 33, 95, 124, 0, 12, 0, 0, 0, 248] (.next (.point 1 [0, 0,
  -4, 0, -2] [1, 0, 1, 0, 1] [22, 40, 27, 11, 0, 0, 0, 4, 0, 0, 0, 22] (.train 1 [1, 0, 1] (.leaf
  [11, 33, 25, 0, 0, 0, 6]) (.train 0 [1] (.leaf [2, 3, 3]) (.done)))) (.next (.point 1 [0, 0, 1,
  0, -2] [1, 0, 1, 0, 1] [44, 35, 9, 22, 0, 0, 0, 8, 0, 0, 0, 44] (.train 1 [1, 0, 1] (.leaf [22,
  51, 35, 0, 0, 0, 12]) (.train 1 [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [6, 5, 5, 0, 16, 0, 0,
  28]))) (.done)))) (.leaf [1, 2, 5, 1, 0, 2, 0, 0, 0, 0, 12])) (.train (-1) [2, 4, 3, 3, 0, 0,
  0, 8] (.next (.point 1 [0, 0, -4, 0, -2] [1, 0, 1] [2, 6, 5, 0, 0, 0, 0, 0, 0, 2] (.train 0 [1,
  1, 1, 0, 6, 0, 0, 8] (.next (.point 1 [0, 1, 0, -2] [1, 0, 1, 0, 1] [52, 55, 13, 26, 0, 0, 0,
  20, 0, 0, 0, 52] (.train 1 [1] (.leaf [2, 3, 3]) (.train 0 [1, 0, 1] (.next (.point 1 [0, 0, 1,
  0, -2] [2, 5, 5, 0, 0, 0, 2] [2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2] (.train 1 [1, 0, 1]
  (.leaf [4, 15, 5, 6]) (.train 1 [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [13, 22, 13, 0, 0, 0,
  0, 8])) (.done)))) (.leaf [3, 7, 5, 4, 6, 0, 0, 0, 0, 0, 0, 0, 24])) (.train 0 [1] (.leaf [2,
  3, 3]) (.done)))) (.next (.point 1 [0, 0, 1, 0, -2] [1, 0, 1] [4, 7, 5, 0, 0, 0, 0, 0, 0, 4]
  (.train 0 [2, 7, 7, 0, 12, 0, 0, 16] (.next (.point 1 [0, 1, 0, -2] [1, 0, 1, 0, 1] [46, 36, 0,
  23, 0, 0, 0, 1, 0, 19, 0, 46] (.train 1 [1] (.leaf [2, 3, 3]) (.train 1 [1, 0, 1] (.leaf [23,
  19, 0, 0, 0, 0, 0, 5, 0, 3]) (.done)))) (.leaf [6, 9, 5, 8, 12, 0, 0, 0, 0, 0, 0, 0, 48]))
  (.train 1 [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [1, 2, 6, 0, 0, 6, 0, 0, 0, 0, 12])))
  (.done)))) (.point 0 [0, 0, 11, 0, -1] [2, 0, 5, 5, 0, 0, 0, 0, 2] [1, 1] (.train 2 [1, 0, 0,
  1] (.leaf [4, 0, 15, 5, 0, 6]) (.train 3 [1] (.leaf [2, 0, 3, 3]) (.done))))) (.leaf [1, 0, 1,
  0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2])) (.done))))) (.next (.point 0 [0, 11, 0, -1] [1, 0, 1, 0,
  1] [1, 5, 1, 4, 0, 0, 0, 8, 0, 0, 3] (.train 3 [1] (.leaf [2, 3, 3]) (.train 2 [1, 0, 1] (.leaf
  [2, 3, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1]) (.done)))) (.leaf [2, 5, 3, 0, 0, 18, 0, 0, 2, 0,
  0, 2]))) (.train 2 [1] (.leaf [2, 3, 3]) (.done)))) (.leaf [1, 0, 0, 0, 0, 0, 0, 0, 1, 1]))
  (.done)))
theorem check_cert4 : Cover.check [window4 1 0, window4 2 (-1), window4 3 (-3)] cert4
    (.absurd constraints4) = true := by
  decide +kernel

/-- Two trains with parameters `1 > q > r > 1/4` and offsets that are multiples of `x` and `y` do not
cover the three windows. -/
theorem exists_uncovered4 {q r x y : ℝ} (hq : q < 1) (hrq : r < q) (hr : 1 < 4 * r) (hx : 0 ≤ x)
    (hx' : x < 5 * q) (hy : 0 ≤ y) (hy' : y < 5 * r) :
    ∃ n j : ℤ, (n = 1 ∧ j = 0 ∨ n = 2 ∧ j = -1 ∨ n = 3 ∧ j = -3) ∧
      ∃ z : ℝ, 5 * j + 1 ≤ z ∧ z ≤ 5 * j + 4 ∧
        (∀ l : ℤ, ¬ (5 * l * q - n * x - q < z ∧ z < 5 * l * q - n * x + q)) ∧
        ∀ l : ℤ, ¬ (5 * l * r - n * y - r < z ∧ z < 5 * l * r - n * y + r) := by
  have hr0 : 0 < r := by linarith
  obtain ⟨W, hW, hc⟩ := Cover.not_covered_of_check (x := [1, q, r, x, y]) check_cert4
    (by
      intro c hc
      simp only [constraints4, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Cover.Constraint.Holds, Cover.Form.eval] <;> push_cast <;>
        refine ⟨by linarith, fun h => ?_⟩ <;> first | linarith | simp at h)
    (by
      intro W hW t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with rfl | rfl | rfl <;>
        simp only [window4, List.mem_cons, List.not_mem_nil, or_false] at ht <;>
        rcases ht with rfl | rfl <;> simp only [Cover.Form.eval] <;> push_cast <;> linarith)
  have key : ∀ n j : ℤ, ¬ (window4 n j).Covered [1, q, r, x, y] →
      ∃ z : ℝ, 5 * j + 1 ≤ z ∧ z ≤ 5 * j + 4 ∧
        (∀ l : ℤ, ¬ (5 * l * q - n * x - q < z ∧ z < 5 * l * q - n * x + q)) ∧
        ∀ l : ℤ, ¬ (5 * l * r - n * y - r < z ∧ z < 5 * l * r - n * y + r) := by
    intro n j h
    simp only [Cover.Window.Covered, window4, Cover.Form.eval] at h
    push Not at h
    obtain ⟨z, h1, h2, -, h3⟩ := h
    push_cast at h1 h2
    refine ⟨z, by linarith, by linarith, fun l hl => ?_, fun l hl => ?_⟩
    · refine h3 _ List.mem_cons_self l ?_
      simp only [Cover.Train.Mem, Cover.Form.eval]
      push_cast
      constructor <;> linarith [hl.1, hl.2]
    · refine h3 _ (List.mem_cons_of_mem _ List.mem_cons_self) l ?_
      simp only [Cover.Train.Mem, Cover.Form.eval]
      push_cast
      constructor <;> linarith [hl.1, hl.2]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl
  exacts [⟨1, 0, by simp, key _ _ hc⟩, ⟨2, -1, by simp, key _ _ hc⟩, ⟨3, -3, by simp, key _ _ hc⟩]

/-- If the trains of `a < b < c` cover a gap of the train of `a`, then `b < 2a` and `c < 4a`. -/
theorem ratios_of_gap {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) {i : ℤ}
    (h : ∀ s, (5 * i + 1) / a < s → s < (5 * i + 4) / a →
      s ∈ train 5 (1 / a) 0 ∨ s ∈ train 5 (1 / b) 0 ∨ s ∈ train 5 (1 / c) 0) :
    b < 2 * a ∧ c < 4 * a := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  have h1 := length_le_two (D := 5) (by norm_num) (one_div_pos.mpr hc)
    (one_div_lt_one_div_of_lt hb hbc) (ω := 0) (ω' := 0) (a := (5 * i + 1) / a)
    (b := (5 * i + 4) / a) fun s hs => (h s hs.1 hs.2).resolve_left (by
      refine not_mem_train_of_gap (one_div_pos.mpr ha) (j := i) ?_ ?_
      · rw [zero_add, one_div_mul_eq_div]; exact_mod_cast hs.1.le
      · rw [zero_add, one_div_mul_eq_div]
        refine hs.2.le.trans_eq ?_
        push_cast; ring)
  have e : (5 * i + 4) / a - (5 * i + 1) / a = 3 * (1 / a) := by ring
  rw [e] at h1
  have h2 := one_div_lt_one_div_of_lt ha hab
  have h3 := one_div_lt_one_div_of_lt hb hbc
  constructor
  · have h4 : 1 / a < 2 * (1 / b) := by linarith
    rw [mul_one_div, div_lt_div_iff₀ ha hb] at h4
    linarith
  · have h4 : 1 / a < 4 * (1 / c) := by linarith
    rw [mul_one_div, div_lt_div_iff₀ ha hc] at h4
    linarith

/-- The trains of `6 < a < b < c` do not cover `[1, 31/9)`. -/
theorem not_cover_four_fast {a b c : ℝ} (ha : 6 < a) (hab : a < b) (hbc : b < c)
    (h : ∀ s, 1 ≤ s → s < 31 / 9 →
      s ∈ train 5 (1 / a) 0 ∨ s ∈ train 5 (1 / b) 0 ∨ s ∈ train 5 (1 / c) 0) : False := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈(a - 1) / 5⌉ := ⟨_, rfl⟩
  have hm1 : a - 1 ≤ 5 * m := by
    have := Int.le_ceil ((a - 1) / 5)
    rw [← hm] at this
    linarith
  have hm2 : 5 * m < a + 4 := by
    have := Int.ceil_lt_add_one ((a - 1) / 5)
    rw [← hm] at this
    linarith
  have hm3 : (2 : ℝ) ≤ m := by
    have : (1 : ℝ) < m := by linarith
    exact_mod_cast this
  -- the three gaps
  have hgap : ∀ n j : ℤ, (n = 1 ∧ j = 0 ∨ n = 2 ∧ j = -1 ∨ n = 3 ∧ j = -3) → ∀ z : ℝ,
      5 * j + 1 ≤ z → z ≤ 5 * j + 4 →
      1 ≤ (z + 5 * n * m) / a ∧ (z + 5 * n * m) / a < 31 / 9 := by
    intro n j hnj z h1 h2
    rw [le_div_iff₀ ha0, div_lt_iff₀ ha0]
    rcases hnj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> push_cast at h1 h2 ⊢ <;>
      constructor <;> linarith
  have hr : b < 2 * a ∧ c < 4 * a := by
    refine ratios_of_gap ha0 hab hbc (i := m) fun s h1 h2 => ?_
    have h3 := hgap 1 0 (by simp) (s * a - 5 * m)
      (by rw [div_lt_iff₀ ha0] at h1; push_cast; linarith)
      (by rw [lt_div_iff₀ ha0] at h2; push_cast; linarith)
    have e : (s * a - 5 * m + 5 * ((1 : ℤ) : ℝ) * m) / a = s := by
      field_simp; push_cast; ring
    rw [e] at h3
    exact h s h3.1 h3.2
  have hq0 : 0 < a / b := div_pos ha0 hb0
  have hr0 : 0 < a / c := div_pos ha0 hc0
  have offset : ∀ q : ℝ, 0 < q → 0 ≤ 5 * (m - ⌊m / q⌋ * q) ∧ 5 * (m - ⌊m / q⌋ * q) < 5 * q := by
    intro q hq
    have h1 := (le_div_iff₀ hq).mp (Int.floor_le (m / q))
    have h2 := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one (m / q))
    constructor <;> linarith
  obtain ⟨n, j, hnj, z, hz1, hz2, hb, hc⟩ := exists_uncovered4 (q := a / b) (r := a / c)
    ((div_lt_one hb0).mpr hab) (div_lt_div_of_pos_left ha0 hb0 hbc)
    (by rw [mul_div_assoc', lt_div_iff₀ hc0]; linarith [hr.2])
    (offset _ hq0).1 (offset _ hq0).2 (offset _ hr0).1 (offset _ hr0).2
  obtain ⟨h1, h2⟩ := hgap n j hnj z hz1 hz2
  have conv : ∀ {d : ℝ}, 0 < d → (z + 5 * n * m) / a ∈ train 5 (1 / d) 0 →
      ∃ l : ℤ, 5 * l * (a / d) - n * (5 * (m - ⌊m / (a / d)⌋ * (a / d))) - a / d < z ∧
        z < 5 * l * (a / d) - n * (5 * (m - ⌊m / (a / d)⌋ * (a / d))) + a / d := by
    intro d hd hs
    obtain ⟨l, h3, h4⟩ := (mem_train_inv hd).mp hs
    push_cast at h3 h4
    rw [div_mul_eq_mul_div, lt_div_iff₀ ha0] at h3
    rw [div_mul_eq_mul_div, div_lt_iff₀ ha0] at h4
    refine ⟨l - n * ⌊m / (a / d)⌋, ?_, ?_⟩
    · have : (5 * l - 1) * (a / d) < z + 5 * n * m := by
        rw [mul_div_assoc', div_lt_iff₀ hd]; exact h3
      push_cast
      linarith
    · have : z + 5 * n * m < (5 * l + 1) * (a / d) := by
        rw [mul_div_assoc', lt_div_iff₀ hd]; exact h4
      push_cast
      linarith
  rcases h _ h1 h2 with hs | hs | hs
  · refine not_mem_train_of_gap (one_div_pos.mpr ha0) (j := n * m + j) ?_ ?_ hs
    · rw [zero_add, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ ha0.le
      push_cast; linarith
    · rw [zero_add, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ ha0.le
      push_cast; linarith
  · obtain ⟨l, hl⟩ := conv hb0 hs
    exact hb l hl
  · obtain ⟨l, hl⟩ := conv hc0 hs
    exact hc l hl

/-! ### The case `a ≤ 6` -/

/-- A vector of speeds, continued by `1`. -/
def speedList (l : List ℝ) (n : ℕ) : ℝ := l.getD n 1

/-- Bounds for `1 < a < 25/4`, `a < b < 2a`, `b < c < 4a`. -/
def bounds4A : BoundMatrix :=
  [[(1, 1), (1, 1), (1, 1), (1, 1)], [(25, 4), (1, 1), (1, 1), (1, 1)],
    [(25, 2), (2, 1), (1, 1), (1, 1)], [(25, 1), (4, 1), (4, 1), (1, 1)]]

theorem search4A : chainSearch 4 5 (fun _ => 1) (31, 9) 8 bounds4A 0 1 = true := by
  decide +kernel

/-- Bounds for `1 < a < 21/8`, `a < b < 13a/3`, `b < c < 9b`. -/
def bounds4B : BoundMatrix :=
  [[(1, 1), (1, 1), (1, 1), (1, 1)], [(21, 8), (1, 1), (1, 1), (1, 1)],
    [(91, 8), (13, 3), (1, 1), (1, 1)], [(819, 8), (39, 1), (9, 1), (1, 1)]]

theorem search4B : chainSearch 4 5 (fun _ => 1) (31, 9) 9 bounds4B 0 1 = true := by
  decide +kernel

/-- Bounds for `1 < a < 21/8`, `a < b < 13a/3`. -/
def bounds4C : BoundMatrix :=
  [[(1, 1), (1, 1), (1, 1)], [(21, 8), (1, 1), (1, 1)], [(91, 8), (13, 3), (1, 1)]]

/-- The margins for the runners `1, a, b` in twentieths: `1/5`, `1/4` and `1/4`. -/
def margins4 : ℕ → ℕ := fun n => if n = 0 then 4 else 5

theorem search4C : chainSearch 3 20 margins4 (12, 1) 5 bounds4C 0 4 = true := by
  decide +kernel

/-- A finite chain search excludes that the trains cover `[1, X)`. -/
theorem not_cover_of_search {a b c : ℝ} (ha : 1 < a) (hab : a < b) (hbc : b < c)
    (h : ∀ s, 1 ≤ s → s < 31 / 9 →
      s ∈ train 5 (1 / a) 0 ∨ s ∈ train 5 (1 / b) 0 ∨ s ∈ train 5 (1 / c) 0) {A : BoundMatrix}
    (hA : Within 4 A (speedList [1, a, b, c])) {fuel : ℕ}
    (hs : chainSearch 4 5 (fun _ => 1) (31, 9) fuel A 0 1 = true) : False := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  obtain ⟨s, h1, h2, h3⟩ := exists_free_of_chainSearch (v := speedList [1, a, b, c]) (by
      intro i hi
      interval_cases i <;> simp [speedList] <;> assumption) (by norm_num) (by simp) (by norm_num)
    (by norm_num) one_pos (by norm_num) hA hs
  simp only [speedList, List.getD_cons_zero] at h1 h2
  push_cast at h1 h2
  rw [div_one] at h1
  have conv : ∀ j < 4, 0 < speedList [1, a, b, c] j →
      s ∉ train 5 (1 / speedList [1, a, b, c] j) 0 := by
    intro j hj hpos hm
    obtain ⟨n, h4, h5⟩ := (mem_train_inv hpos).mp hm
    refine h3 j hj n ⟨?_, ?_⟩
    · simpa using h4
    · simpa using h5
  rcases h s h1 (by linarith) with hs | hs | hs
  · exact conv 1 (by norm_num) (by simpa [speedList] using ha0) (by simpa [speedList] using hs)
  · exact conv 2 (by norm_num) (by simpa [speedList] using hb0) (by simpa [speedList] using hs)
  · exact conv 3 (by norm_num) (by simpa [speedList] using hc0) (by simpa [speedList] using hs)

/-- The trains of `1 < a < b < c` do not cover `[1, 31/9)`. -/
theorem not_cover_four {a b c : ℝ} (ha : 1 < a) (hab : a < b) (hbc : b < c)
    (h : ∀ s, 1 ≤ s → s < 31 / 9 →
      s ∈ train 5 (1 / a) 0 ∨ s ∈ train 5 (1 / b) 0 ∨ s ∈ train 5 (1 / c) 0) : False := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  rcases lt_or_ge 6 a with h6 | h6
  · exact not_cover_four_fast h6 hab hbc h
  rcases lt_or_ge (81 / 31) a with h2 | h2
  · -- the gap with index `1`
    obtain ⟨h3, h4⟩ := ratios_of_gap ha0 hab hbc (i := 1) fun s h3 h4 => by
      rw [div_lt_iff₀ ha0] at h3
      rw [lt_div_iff₀ ha0] at h4
      push_cast at h3 h4
      refine h s ?_ ?_
      · by_contra! hc
        nlinarith
      · by_contra! hc
        nlinarith
    refine not_cover_of_search ha hab hbc h (A := bounds4A) ?_ search4A
    intro l hl m hm
    interval_cases l <;> interval_cases m <;>
      simp only [FracBound, BoundMatrix.entry, bounds4A, speedList, List.getD_cons_zero,
        List.getD_cons_succ, Nat.cast_one, Nat.cast_ofNat] <;>
      refine ⟨by norm_num, ?_, fun hne => ?_⟩ <;>
      first
        | exact absurd rfl hne
        | linarith
  · -- the incomplete gap with index `0`
    have h3 : b < 13 / 3 * a := by
      have hcov : ∀ d, d ≤ 4 / a → d ≤ 31 / 9 → d - 1 < 6 / b := by
        intro d h3 h4
        have h5 := length_le_two (D := 5) (by norm_num) (one_div_pos.mpr hc0)
          (one_div_lt_one_div_of_lt hb0 hbc) (ω := 0) (ω' := 0) (a := 1) (b := d) fun s hs =>
            (h s hs.1.le (hs.2.trans_le h4)).resolve_left (by
              refine not_mem_train_of_gap (one_div_pos.mpr ha0) (j := 0) ?_ ?_
              · rw [zero_add, one_div_mul_eq_div]
                refine le_trans ?_ hs.1.le
                rw [div_le_one ha0]; push_cast; linarith
              · rw [zero_add, one_div_mul_eq_div]
                refine (hs.2.le.trans h3).trans_eq ?_
                push_cast; ring)
        have h6 := one_div_lt_one_div_of_lt hb0 hbc
        have e : 6 / b = 6 * (1 / b) := by ring
        rw [e]
        linarith
      rcases le_total (4 / a) (31 / 9) with h4 | h4
      · have h5 := hcov _ le_rfl h4
        rw [div_sub_one ha0.ne', div_lt_div_iff₀ ha0 hb0] at h5
        nlinarith
      · have h5 := hcov _ h4 le_rfl
        rw [lt_div_iff₀ hb0] at h5
        linarith
    have h4 : c ≤ 8 * b := by
      obtain ⟨s, h4, h5, h6⟩ := exists_free_of_chainSearch (v := speedList [1, a, b]) (by
          intro i hi
          interval_cases i <;> simp [speedList] <;> assumption) (by norm_num)
        (by intro j _; unfold margins4; split_ifs <;> norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (A := bounds4C) (by
          intro l hl m hm
          interval_cases l <;> interval_cases m <;>
            simp only [FracBound, BoundMatrix.entry, bounds4C, speedList, List.getD_cons_zero,
              List.getD_cons_succ, Nat.cast_one, Nat.cast_ofNat] <;>
            refine ⟨by norm_num, ?_, fun hne => ?_⟩ <;>
            first
              | exact absurd rfl hne
              | linarith) search4C
      simp only [speedList, List.getD_cons_zero] at h4 h5
      push_cast at h4 h5
      rw [div_one] at h4
      -- near `s / 4` the runners `a` and `b` are clear
      have hfree : ∀ d, 0 < d → d ≤ b → (∀ n : ℤ, ¬ (20 * (n : ℝ) - 5 < s * d ∧ s * d < 20 * n + 5)) →
          ∀ t, s / 4 < t → t < s / 4 + 1 / (4 * b) → t ∉ train 5 (1 / d) 0 := by
        intro d hd hdb hn t h7 h8 hm
        obtain ⟨n, h9, h10⟩ := (mem_train_inv hd).mp hm
        push_cast at h9 h10
        have h11 : (t - s / 4) * d < 1 / 4 := by
          have h12 : (t - s / 4) * b < 1 / 4 := by
            have h13 : t - s / 4 < 1 / (4 * b) := by linarith
            rw [lt_div_iff₀ (by linarith)] at h13
            linarith
          nlinarith
        have h12 : 0 < (t - s / 4) * d := mul_pos (by linarith) hd
        exact hn n ⟨by linarith, by linarith⟩
      have ha' := h6 1 (by norm_num)
      have hb' := h6 2 (by norm_num)
      simp only [speedList, List.getD_cons_zero, List.getD_cons_succ, margins4] at ha' hb'
      norm_num at ha' hb'
      have hb4 : 1 / (4 * b) < 1 / 4 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
      have h7 := length_le_of_subset_train (D := 5) (by norm_num) (one_div_pos.mpr hc0) (ω := 0)
        (a := s / 4) (b := s / 4 + 1 / (4 * b)) fun t ht =>
          ((h t (by linarith [ht.1]) (by linarith [ht.2])).resolve_left
            (hfree a ha0 hab.le (fun n hn => absurd hn.2 (not_lt.mpr (ha' n hn.1))) t ht.1
              ht.2)).resolve_left
            (hfree b hb0 le_rfl (fun n hn => absurd hn.2 (not_lt.mpr (hb' n hn.1))) t ht.1 ht.2)
      rw [add_sub_cancel_left, mul_one_div, div_le_div_iff₀ (by linarith) hc0] at h7
      linarith
    refine not_cover_of_search ha hab hbc h (A := bounds4B) ?_ search4B
    intro l hl m hm
    interval_cases l <;> interval_cases m <;>
      simp only [FracBound, BoundMatrix.entry, bounds4B, speedList, List.getD_cons_zero,
        List.getD_cons_succ, Nat.cast_one, Nat.cast_ofNat] <;>
      refine ⟨by norm_num, ?_, fun hne => ?_⟩ <;>
      first
        | exact absurd rfl hne
        | linarith

/-- For four speeds `τ(v) < 31/45`. -/
theorem tau_four_lt {v : Fin 4 → ℝ} (hv : IsSpeeds v) : tau v < ((31 / 45 : ℝ) : EReal) := by
  obtain ⟨w, hw, h0, e⟩ := exists_normalized hv
  rw [← e]
  by_contra hc
  have h1 : 1 < w 1 := h0 ▸ hw.2 (by decide : (0 : Fin 4) < 1)
  refine not_cover_four h1 (hw.2 (by decide : (1 : Fin 4) < 2)) (hw.2 (by decide : (2 : Fin 4) < 3))
    fun s hs hs' => ?_
  obtain ⟨i, hi, hs⟩ := covered_of_not_lt (X := 31 / 9) hw h0 (by norm_num)
    (by rwa [show (31 / 9 / ((4 : ℕ) + 1) : ℝ) = 31 / 45 by norm_num]) hs hs'
  fin_cases i
  · exact absurd rfl hi
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hs)

/-- **`S₄ = 31/45`.** By `tau_four_lt` the supremum is not attained. -/
theorem S_four : S 4 = ((31 / 45 : ℝ) : EReal) :=
  le_antisymm (iSup₂_le fun _ hv => (tau_four_lt hv).le) (four_le_SInt.trans (SInt_le_S 4))

theorem SInt_four : SInt 4 = ((31 / 45 : ℝ) : EReal) :=
  le_antisymm ((SInt_le_S 4).trans S_four.le) four_le_SInt

end Paper3
