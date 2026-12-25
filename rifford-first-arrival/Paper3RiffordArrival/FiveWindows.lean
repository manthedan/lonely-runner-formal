module

public import Paper3RiffordArrival.Trains
public import Paper3RiffordArrival.CoverSyntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Windows for five speeds

The data for the certificates of Theorem 1.1: the windows and the linear inequalities. The certificates are
in `FiveCover1`, …, `FiveCover4`.

A certificate gets shorter with redundant windows. Suppose that trains of parameters `p > q > r` cover a
window. Enlarge the intervals of the trains of `p` and `q` by `r` on both sides. The enlarged trains cover
the window that is shortened by `r` on both sides, because a point `z` outside of them would have the whole
interval `[z - r, z + r]` in the train of `r`, which has open intervals of length `2r`. In the same way two
trains can be removed after an enlargement by `2q`, and three trains after an enlargement by five times the
largest of their parameters (Lemma 2.5).
-/

@[expose] public section

namespace Paper3

open Set

/-! ### Removing the trains with the smallest parameters -/

theorem not_Icc_subset_one {r ω z : ℝ} (hr : 0 < r) : ¬ Icc (z - r) (z + r) ⊆ train 6 r ω := by
  intro h
  obtain ⟨j, h1, h2⟩ := h (left_mem_Icc.mpr (by linarith))
  exact right_not_mem_train (by norm_num) hr j (h ⟨h2.le, by push_cast at h1 ⊢; linarith⟩)

theorem not_Icc_subset_two {q r ω ω' z : ℝ} (hr : 0 < r) (hrq : r < q) :
    ¬ Icc (z - 2 * q) (z + 2 * q) ⊆ train 6 q ω ∪ train 6 r ω' := by
  intro h
  have := length_lt_two le_rfl hr hrq (Ioo_subset_Icc_self.trans h)
  linarith

theorem not_Icc_subset_three {p q r ω ω' ω'' z : ℝ} (hr : 0 < r) (hrq : r < q) (hqp : q < p) :
    ¬ Icc (z - 5 * p) (z + 5 * p) ⊆ train 6 p ω ∪ (train 6 q ω' ∪ train 6 r ω'') := by
  intro h
  have := (length_lt_three le_rfl hr hrq hqp (Ioo_subset_Icc_self.trans h)).2
  linarith

namespace Cover

/-- The points of the intervals of a train. -/
def Train.points (t : Train) (x : List ℝ) : Set ℝ := {z | ∃ n : ℤ, t.Mem x n z}

theorem Train.points_eq {t : Train} {x : List ℝ} {p ω : ℝ} (h1 : t.offset.eval x = ω)
    (h2 : t.period.eval x = 6 * p) (h3 : t.radius.eval x = p) : t.points x = train 6 p ω := by
  ext z
  refine exists_congr fun n => ?_
  rw [Train.Mem, h1, h2, h3]
  push_cast
  constructor <;> rintro ⟨h4, h5⟩ <;> constructor <;> linarith

/-- The train with all intervals enlarged by `d` on both sides. -/
def Train.widen (d : Form) (t : Train) : Train := ⟨t.offset, t.period, t.radius.addMul 1 d⟩

/-- The window shortened by `d` on both sides, with the first `n` trains, enlarged by `d`. -/
def Window.shrink (W : Window) (n : ℕ) (d : Form) : Window where
  left := W.left.addMul 1 d
  right := W.right.addMul (-1) d
  trains := (W.trains.take n).map (Train.widen d)
  halfOpen := W.halfOpen

/-- If the trains of a window cover it and the trains after the first `n` cover no interval
`[z - d, z + d]`, then the first `n` trains, enlarged by `d`, cover the shortened window. -/
theorem Window.Covered.shrink {W : Window} {x : List ℝ} (h : W.Covered x) (n : ℕ) (d : Form)
    (hr : ∀ z, ¬ ∀ y ∈ Icc (z - d.eval x) (z + d.eval x), ∃ t ∈ W.trains.drop n, y ∈ t.points x) :
    (W.shrink n d).Covered x := by
  intro z h1 h2 h3
  simp only [Window.shrink, eval_addMul] at h1 h2 h3
  push_cast at h1 h2 h3
  by_contra! hc
  refine hr z fun y hy => ?_
  obtain ⟨t, ht, i, hi⟩ := h y (by linarith [hy.1]) (by linarith [hy.2])
    fun hh => by linarith [hy.2, h3 hh]
  rw [← List.take_append_drop n W.trains, List.mem_append] at ht
  rcases ht with ht | ht
  · refine absurd ?_ (hc _ (List.mem_map_of_mem ht) i)
    simp only [Train.Mem, Train.widen, eval_addMul] at hi ⊢
    push_cast
    constructor <;> linarith [hi.1, hi.2, hy.1, hy.2]
  · exact ⟨t, ht, i, hi⟩

end Cover

open Cover

/-! ### The case `a ≥ 17/5`: gaps of the train of `a` -/

/-- The gap `6j + [1, 5]`, relative to `n` times the gap `m`, in units where the train of `a` has
parameter `1`. The unknowns are `(1, p, q, r, x, y, z)`: the parameters `p, q, r` of the trains of
`b, c, e`, and their offsets `x, y, z`. -/
def gapWindow (n j : ℤ) : Window where
  left := [6 * j + 1]
  right := [6 * j + 5]
  trains := [⟨[0, 0, 0, 0, -n], [0, 6], [0, 1]⟩, ⟨[0, 0, 0, 0, 0, -n], [0, 0, 6], [0, 0, 1]⟩,
    ⟨[0, 0, 0, 0, 0, 0, -n], [0, 0, 0, 6], [0, 0, 0, 1]⟩]

/-- The gap, and the windows without the train of `r` and without the trains of `q` and `r`. -/
def gapWindows (n j : ℤ) : List Window :=
  [gapWindow n j, (gapWindow n j).shrink 2 [0, 0, 0, 1], (gapWindow n j).shrink 1 [0, 0, 2]]

/-- The four gaps (3.2) of the manuscript. -/
def allGaps : List Window := gapWindows 1 0 ++ gapWindows 1 1 ++ gapWindows 2 0 ++ gapWindows 3 (-1)

/-- The constraints `0 < 1`, `p < 1`, `q < p`, `r < q`, `0 < r`, `0 ≤ x < 6p`, `0 ≤ y < 6q`, `0 ≤ z < 6r`,
`2 < 5p` and `1 < 4q`, from the last to the first. -/
def gapConstraints : List Constraint :=
  [(true, [-1, 0, 4]), (true, [-2, 5]), (true, [0, 0, 0, 6, 0, 0, -1]), (false, [0, 0, 0, 0, 0, 0, 1]),
    (true, [0, 0, 6, 0, 0, -1]), (false, [0, 0, 0, 0, 0, 1]), (true, [0, 6, 0, 0, -1]),
    (false, [0, 0, 0, 0, 1]), (true, [0, 0, 0, 1]), (true, [0, 0, 1, -1]), (true, [0, 1, -1]),
    (true, [1, -1]), (true, [1])]

/-! ### The case `a ≤ 17/5`: the trains of `a, b, c, e` -/

/-- A window for the trains of `a, b, c, e`. The unknowns are `(1/K, 1/a, 1/b, 1/c, 1/(L e))`. -/
def lapWindow (L : ℤ) (left right : Form) (h : Bool) : Window where
  left := left
  right := right
  trains := [⟨[], [0, 6], [0, 1]⟩, ⟨[], [0, 0, 6], [0, 0, 1]⟩, ⟨[], [0, 0, 0, 6], [0, 0, 0, 1]⟩,
    ⟨[], [0, 0, 0, 0, 6 * L], [0, 0, 0, 0, L]⟩]
  halfOpen := h

/-- The window, and the windows without the trains of `e`, of `c, e`, and of `b, c, e`. -/
def lapWindows (L : ℤ) (left right : Form) (h : Bool) : List Window :=
  [lapWindow L left right h, (lapWindow L left right h).shrink 3 [0, 0, 0, 0, L],
    (lapWindow L left right h).shrink 2 [0, 0, 0, 2], (lapWindow L left right h).shrink 1 [0, 0, 5]]

/-- The window `[1, 5]`. -/
def firstLap (K L : ℤ) : List Window := lapWindows L [K] [5 * K] false

/-- The constraints `0 < 1`, `1 < a < b < c < e` and `a ≤ 17/5`, from the last to the first. -/
def lapConstraints (K L : ℤ) : List Constraint :=
  [(false, [-(5 * K), 17]), (true, [0, 0, 0, 0, 1]), (true, [0, 0, 0, 1, -L]), (true, [0, 0, 1, -1]),
    (true, [0, 1, -1]), (true, [K, -1]), (true, [1])]

/-- The form that is nonnegative if `n / d ≤ e`. -/
def ratioGe (K L n d : ℤ) : Form := [d * K, 0, 0, 0, -(n * L)]

/-- The form that is nonnegative if `e ≤ n / d`. -/
def ratioLe (K L n d : ℤ) : Form := [-(d * K), 0, 0, 0, n * L]

end Paper3
