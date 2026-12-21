module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
namespace DefectShifts

def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

def Good (V : Finset ℕ) (a : ℕ → ℝ) (r t : ℝ) : Prop :=
  ∀ v ∈ V, r ≤ distZ (v * t - a v)

def Exact (V : Finset ℕ) (a : ℕ → ℝ) (r : ℝ) : Prop :=
  (∀ t : ℝ, ∃ v ∈ V, distZ (v * t - a v) ≤ r) ∧ ∃ t, Good V a r t

def half (B : Finset ℕ) (v : ℕ) : ℝ := if v ∈ B then 1/2 else 0

def pair (u w : ℕ) (a b : ℝ) (v : ℕ) : ℝ :=
  if v = u then a else if v = w then b else 0

theorem shift (x : ℝ) (n : ℤ) : distZ (x - n) = distZ x := by
  unfold distZ
  rw [round_sub_intCast, Int.cast_sub]
  congr 1
  ring

theorem away (x r : ℝ) (n : ℤ) (h : n + r ≤ x) (g : x ≤ n + 1 - r) :
    r ≤ distZ x := by
  unfold distZ
  rcases le_or_gt (round x) n with l|l
  · have : (round x : ℝ) ≤ n := by exact_mod_cast l
    exact le_trans (by linarith) (le_abs_self _)
  · have : (n : ℝ) + 1 ≤ round x := by exact_mod_cast (show n + 1 ≤ round x by omega)
    exact le_trans (by linarith) (neg_le_abs _)

theorem arc {x r : ℝ} (n : ℤ) (h : -r ≤ x - n) (g : x - n ≤ r) :
    distZ x ≤ r := (round_le x n).trans (abs_le.mpr ⟨h,g⟩)

theorem period (v : ℕ) (a t : ℝ) :
    distZ (v * t - a) = distZ (v * (t - round t) - a) := by
  rw [show (v : ℝ) * (t - round t) - a = v * t - a - ((v * round t : ℤ) : ℝ) by
    push_cast; ring, shift]

theorem six : Exact {1,2,3,4,6,9} (half {2,3,4,6}) (3/22) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -5/11
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (-2) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ -85/198
    · refine ⟨9, by decide, ?_⟩
      rw [period, hx]
      apply arc (-4) <;> norm_num [half, pair] <;> linarith
    by_cases h2 : x ≤ -13/33
    · refine ⟨6, by decide, ?_⟩
      rw [period, hx]
      apply arc (-3) <;> norm_num [half, pair] <;> linarith
    by_cases h3 : x ≤ -15/44
    · refine ⟨4, by decide, ?_⟩
      rw [period, hx]
      apply arc (-2) <;> norm_num [half, pair] <;> linarith
    by_cases h4 : x ≤ -7/22
    · refine ⟨9, by decide, ?_⟩
      rw [period, hx]
      apply arc (-3) <;> norm_num [half, pair] <;> linarith
    by_cases h5 : x ≤ -2/11
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h6 : x ≤ -4/33
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h7 : x ≤ 3/22
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h8 : x ≤ 7/33
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h9 : x ≤ 7/22
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h10 : x ≤ 23/66
    · refine ⟨9, by decide, ?_⟩
      rw [period, hx]
      apply arc (3) <;> norm_num [half, pair] <;> linarith
    by_cases h11 : x ≤ 9/22
    · refine ⟨4, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
    by_cases h12 : x ≤ 29/66
    · refine ⟨6, by decide, ?_⟩
      rw [period, hx]
      apply arc (2) <;> norm_num [half, pair] <;> linarith
    by_cases h13 : x ≤ 91/198
    · refine ⟨9, by decide, ?_⟩
      rw [period, hx]
      apply arc (4) <;> norm_num [half, pair] <;> linarith
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
  · refine ⟨7/22, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]
    · apply away _ _ (2) <;> norm_num [half, pair]

theorem moving : Exact {1,2,3,5} (pair 1 3 (1/12) (1/12)) (17/72) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -55/144
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ -49/216
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h2 : x ≤ -11/72
    · refine ⟨5, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h3 : x ≤ 23/72
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h4 : x ≤ 95/216
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
  · refine ⟨61/72, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]
    · apply away _ _ (2) <;> norm_num [half, pair]
    · apply away _ _ (4) <;> norm_num [half, pair]

theorem origin : Exact {1,2,3,5} (pair 1 3 (0) (0)) (1/4) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -3/8
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ -1/4
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h2 : x ≤ 1/4
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h3 : x ≤ 5/12
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
  · refine ⟨1/4, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]

theorem third : Exact {1,2,3,5} (pair 1 3 (0) (1/2)) (1/3) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -1/3
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ 1/3
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
  · refine ⟨1/3, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]

theorem first : Exact {1,2,3,5} (pair 1 3 (1/2) (0)) (2/7) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -3/14
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ -1/7
    · refine ⟨5, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h2 : x ≤ 1/7
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h3 : x ≤ 9/35
    · refine ⟨5, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
  · refine ⟨1/7, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · apply away _ _ (-1) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]

theorem both : Exact {1,2,3,5} (pair 1 3 (1/2) (1/2)) (1/4) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -1/4
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ -1/12
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h2 : x ≤ 1/8
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h3 : x ≤ 1/4
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
  · refine ⟨3/4, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]
    · apply away _ _ (3) <;> norm_num [half, pair]

theorem other : Exact {1,2,3,5} (half {2,3}) (3/14) := by
  constructor
  · intro t
    obtain ⟨lo, hi⟩ := abs_le.mp (abs_sub_round t)
    generalize hx : t - (round t : ℝ) = x at lo hi
    by_cases h0 : x ≤ -3/7
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (-2) <;> norm_num [half, pair] <;> linarith
    by_cases h1 : x ≤ -5/14
    · refine ⟨5, by decide, ?_⟩
      rw [period, hx]
      apply arc (-2) <;> norm_num [half, pair] <;> linarith
    by_cases h2 : x ≤ -1/7
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (-1) <;> norm_num [half, pair] <;> linarith
    by_cases h3 : x ≤ 3/14
    · refine ⟨1, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h4 : x ≤ 5/14
    · refine ⟨2, by decide, ?_⟩
      rw [period, hx]
      apply arc (0) <;> norm_num [half, pair] <;> linarith
    by_cases h5 : x ≤ 31/70
    · refine ⟨5, by decide, ?_⟩
      rw [period, hx]
      apply arc (2) <;> norm_num [half, pair] <;> linarith
    · refine ⟨3, by decide, ?_⟩
      rw [period, hx]
      apply arc (1) <;> norm_num [half, pair] <;> linarith
  · refine ⟨5/14, ?_⟩
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (0) <;> norm_num [half, pair]
    · apply away _ _ (1) <;> norm_num [half, pair]
theorem mirror (x : ℝ) : distZ (-x) = distZ x := by
  have aux (y : ℝ) : distZ (-y) ≤ distZ y := by
    refine (round_le (-y) (-round y)).trans ?_
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
    exact le_rfl
  exact le_antisymm (aux x) (by simpa using aux (-x))

theorem forkDist (x a r : ℝ) (h : r ≤ distZ x) (ha : r ≤ 1/2 - distZ a) :
    r ≤ distZ (x-a) ∨ r ≤ distZ (x+a) := by
  by_contra! bad
  obtain ⟨l,m⟩ := abs_lt.mp bad.1
  obtain ⟨n,o⟩ := abs_lt.mp bad.2
  let i := round (x-a)
  let j := round (x+a)
  let k := (i+j)/2
  have e : i+j = 2*k ∨ i+j = 2*k+1 := by unfold k; omega
  change -r < x-a-i at l
  change x-a-i < r at m
  change -r < x+a-j at n
  change x+a-j < r at o
  rcases e with e|e
  · have E : (i:ℝ)+j = 2*k := by exact_mod_cast e
    exact (not_lt_of_ge (h.trans (round_le x k))) (abs_lt.mpr (by constructor <;> linarith))
  · have E : (i:ℝ)+j = 2*k+1 := by exact_mod_cast e
    obtain ⟨p,q⟩ := abs_le.mp (show distZ a ≤ 1/2-r by linarith)
    rcases le_or_gt (round a) (k-i) with s|s
    · have : (round a : ℝ) ≤ k-i := by exact_mod_cast s
      linarith
    · have : (k:ℝ)-i+1 ≤ round a := by exact_mod_cast (show k-i+1 ≤ round a by omega)
      linarith

theorem halfMirror (B : Finset ℕ) (v : ℕ) (x : ℝ) :
    distZ (-x - half B v) = distZ (x - half B v) := by
  unfold half
  split
  · rw [show -x - 1/2 = -(x-1/2) - ((1:ℤ):ℝ) by norm_num; ring, shift, mirror]
  · simp [mirror]

theorem foldAt (V B : Finset ℕ) (u : ℕ) (hu : u ∈ V) (a r t : ℝ)
    (h : Good V (half B) r t) (ha : r ≤ 1/2 - distZ a) :
    ∃ s, Good V (fun v => half B v + if v = u then a else 0) r s := by
  rcases forkDist _ _ _ (h u hu) ha with g|g
  · refine ⟨t, fun v hv => ?_⟩
    by_cases e : v = u
    · subst v; simpa [sub_add_eq_sub_sub] using g
    · simpa [e] using h v hv
  · refine ⟨-t, fun v hv => ?_⟩
    simp only [mul_neg]
    by_cases e : v = u
    · subst v
      rw [ite_eq_left (show u = u from rfl), show -(↑u*t) - (half B u+a) = -(↑u*t+a) - half B u by ring,
        halfMirror, show (u:ℝ)*t+a-half B u = ↑u*t-half B u+a by ring]
      exact g
    · rw [ite_eq_right e, add_zero, halfMirror]
      exact h v hv
