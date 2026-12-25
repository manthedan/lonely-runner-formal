module

public import Paper3RiffordArrival.SmallCases
public import Paper3RiffordArrival.FiveWindows
import Paper3RiffordArrival.FiveCover1
import Paper3RiffordArrival.FiveCover2
import Paper3RiffordArrival.FiveCover3
import Paper3RiffordArrival.FiveCover4
import Paper3RiffordArrival.Arrival
import Paper3RiffordArrival.Families
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Five speeds: `S₅ = 95/66`

The upper bounds in Theorem 1.1. Let `1 < a < b < c < e` be the speeds. The vector is late, `τ > 5/6`, exactly
when the trains of `a, b, c, e` cover `[1, 5]` (`late_iff_cover`). The proof has these steps.

* `not_cover_five_fast`: if `a ≥ 17/5`, the trains do not cover `[1, 5]`. The interval contains four gaps of
  the train of `a`, which the other three trains would have to cover.
* `ratio_lt_of_cover`, `five_lt_of_cover`: if they cover `[1, 5]`, then `5 < e < 1235/187`.
* `exists_not_mem_le_profile`: then they leave a point of `[7, Φ(e)]` free. It is good, because the train of
  the slowest runner has the gap `[7, 11]` and `Φ(e) < 95/11`.

Except for `5 < e` the steps rest on the certificates in `FiveCover1`, …, `FiveCover4`, one for each case. The
manuscript instead proves `e < 16` with box searches and then runs a chain search with 3333 nodes.
`FiveProfile` proves that the bound `Φ` is sharp.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Set Cover

/-! ### The case `a ≥ 17/5` -/

/-- If three trains cover a gap, the three windows made from it are covered. -/
theorem covered_gapWindows {p q r x y z : ℝ} (hr : 0 < r) (hrq : r < q) {n j : ℤ}
    (h : Icc (6 * j + 1 : ℝ) (6 * j + 5) ⊆
      train 6 p (-(n * x)) ∪ (train 6 q (-(n * y)) ∪ train 6 r (-(n * z)))) :
    ∀ W ∈ gapWindows n j, W.Covered [1, p, q, r, x, y, z] := by
  have h1 : Train.points ⟨[0, 0, 0, 0, -n], [0, 6], [0, 1]⟩ [1, p, q, r, x, y, z] =
      train 6 p (-(n * x)) := Train.points_eq (by simp [Form.eval]) (by simp [Form.eval])
        (by simp [Form.eval])
  have h2 : Train.points ⟨[0, 0, 0, 0, 0, -n], [0, 0, 6], [0, 0, 1]⟩ [1, p, q, r, x, y, z] =
      train 6 q (-(n * y)) := Train.points_eq (by simp [Form.eval]) (by simp [Form.eval])
        (by simp [Form.eval])
  have h3 : Train.points ⟨[0, 0, 0, 0, 0, 0, -n], [0, 0, 0, 6], [0, 0, 0, 1]⟩
      [1, p, q, r, x, y, z] = train 6 r (-(n * z)) := Train.points_eq (by simp [Form.eval])
        (by simp [Form.eval]) (by simp [Form.eval])
  have h0 : (gapWindow n j).Covered [1, p, q, r, x, y, z] := by
    intro s hs hs' _
    have := @h s ⟨by simpa [gapWindow, Form.eval] using hs, by simpa [gapWindow, Form.eval] using hs'⟩
    rw [← h1, ← h2, ← h3] at this
    rcases this with h | h | h
    exacts [⟨_, by simp [gapWindow], h⟩, ⟨_, by simp [gapWindow], h⟩, ⟨_, by simp [gapWindow], h⟩]
  intro W hW
  simp only [gapWindows, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl
  · exact h0
  · refine h0.shrink 2 _ fun s hs => not_Icc_subset_one hr (r := r) (ω := -(n * z)) (z := s) ?_
    simpa [gapWindow, h3, Form.eval, subset_def] using hs
  · refine h0.shrink 1 _ fun s hs => not_Icc_subset_two hr hrq (ω := -(n * y)) (ω' := -(n * z))
      (z := s) ?_
    simpa [gapWindow, h2, h3, Form.eval, subset_def] using hs

/-- Three trains with parameters `1 > p > q > r`, `p > 2/5`, `q > 1/4`, and offsets that are the multiples
`-n x, -n y, -n z`, do not cover the four gaps. -/
theorem exists_gap_not_covered {p q r x y z : ℝ} (hp : p < 1) (hqp : q < p) (hrq : r < q) (hr : 0 < r)
    (hp' : 2 / 5 < p) (hq' : 1 / 4 < q) (hx : 0 ≤ x) (hx' : x < 6 * p) (hy : 0 ≤ y) (hy' : y < 6 * q)
    (hz : 0 ≤ z) (hz' : z < 6 * r) :
    ∃ n j : ℤ, (n = 1 ∧ j = 0 ∨ n = 1 ∧ j = 1 ∨ n = 2 ∧ j = 0 ∨ n = 3 ∧ j = -1) ∧
      ¬ Icc (6 * j + 1 : ℝ) (6 * j + 5) ⊆
        train 6 p (-(n * x)) ∪ (train 6 q (-(n * y)) ∪ train 6 r (-(n * z))) := by
  by_contra! hc
  have hcov : ∀ W ∈ allGaps, W.Covered [1, p, q, r, x, y, z] := by
    intro W hW
    simp only [allGaps, List.mem_append, or_assoc] at hW
    rcases hW with hW | hW | hW | hW
    exacts [covered_gapWindows hr hrq (hc 1 0 (by simp)) W hW,
      covered_gapWindows hr hrq (hc 1 1 (by simp)) W hW,
      covered_gapWindows hr hrq (hc 2 0 (by simp)) W hW,
      covered_gapWindows hr hrq (hc 3 (-1) (by simp)) W hW]
  have hper : ∀ W ∈ allGaps, ∀ t ∈ W.trains, 0 ≤ t.period.eval [1, p, q, r, x, y, z] := by
    have h1 : 0 ≤ 6 * p := by linarith
    have h2 : 0 ≤ 6 * q := by linarith
    have h3 : 0 ≤ 6 * r := by linarith
    simp [allGaps, gapWindows, gapWindow, Window.shrink, Train.widen, Form.eval, h1, h2, h3]
  have hcons : ∀ c ∈ gapConstraints, c.Holds [1, p, q, r, x, y, z] := by
    intro c hc
    simp only [gapConstraints, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Constraint.Holds, Form.eval] <;> push_cast <;>
      refine ⟨by linarith, fun h => ?_⟩ <;> first | linarith | simp at h
  have key : ∀ {f : Form} {T : Tree}, 0 ≤ f.eval [1, p, q, r, x, y, z] →
      check allGaps T (.absurd ((false, f) :: gapConstraints)) = true → False := by
    intro f T hf hT
    obtain ⟨W, hW, h⟩ := not_covered_of_check hT (List.forall_mem_cons.mpr
      ⟨⟨hf, fun h => by simp at h⟩, hcons⟩) hper
    exact h (hcov W hW)
  rcases le_total y x with h | h
  · exact key (by simp only [Form.eval]; push_cast; linarith) check_certGap1
  · exact key (by simp only [Form.eval]; push_cast; linarith) check_certGap2

/-- The trains of `a, b, c, e`. -/
def fourTrains (a b c e : ℝ) : Set ℝ :=
  train 6 (1 / a) 0 ∪ (train 6 (1 / b) 0 ∪ (train 6 (1 / c) 0 ∪ train 6 (1 / e) 0))

/-- **Proposition 3.1.** If `17/5 ≤ a < b < c < e`, the trains of `a, b, c, e` do not cover `[1, 5]`. -/
theorem not_cover_five_fast {a b c e : ℝ} (ha : 17 / 5 ≤ a) (hab : a < b) (hbc : b < c) (hce : c < e) :
    ¬ Icc 1 5 ⊆ fourTrains a b c e := by
  intro h
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  have he0 : 0 < e := hc0.trans hce
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = ⌈(a - 1) / 6⌉ := ⟨_, rfl⟩
  have hm1 : a - 1 ≤ 6 * m := by
    have := Int.le_ceil ((a - 1) / 6)
    rw [← hm] at this
    linarith
  have hm2 : 6 * m < a + 5 := by
    have := Int.ceil_lt_add_one ((a - 1) / 6)
    rw [← hm] at this
    linarith
  have hm3 : m = 1 ∨ 2 ≤ m := by
    have : (0 : ℝ) < m := by linarith
    have : 0 < m := by exact_mod_cast this
    omega
  -- the offsets of the other trains
  have transfer : ∀ {d : ℝ}, 0 < d → ∀ {n : ℤ} {z : ℝ}, (z + 6 * n * m) / a ∈ train 6 (1 / d) 0 →
      z ∈ train 6 (a / d) (-(n * (6 * (m - ⌊m / (a / d)⌋ * (a / d))))) := by
    intro d hd n z hs
    obtain ⟨l, h3, h4⟩ := (mem_train_inv hd).mp hs
    push_cast at h3 h4
    rw [div_mul_eq_mul_div, lt_div_iff₀ ha0] at h3
    rw [div_mul_eq_mul_div, div_lt_iff₀ ha0] at h4
    have h5 : (6 * l - 1) * (a / d) < z + 6 * n * m := by
      rw [mul_div_assoc', div_lt_iff₀ hd]; exact h3
    have h6 : z + 6 * n * m < (6 * l + 1) * (a / d) := by
      rw [mul_div_assoc', lt_div_iff₀ hd]; exact h4
    refine ⟨l - n * ⌊m / (a / d)⌋, ?_, ?_⟩ <;> push_cast <;> linarith
  -- the four gaps
  have hgap : ∀ n j : ℤ, (n = 1 ∧ j = 0 ∨ n = 1 ∧ j = 1 ∨ n = 2 ∧ j = 0 ∨ n = 3 ∧ j = -1) →
      Icc (6 * j + 1 : ℝ) (6 * j + 5) ⊆
        train 6 (a / b) (-(n * (6 * (m - ⌊m / (a / b)⌋ * (a / b))))) ∪
          (train 6 (a / c) (-(n * (6 * (m - ⌊m / (a / c)⌋ * (a / c))))) ∪
            train 6 (a / e) (-(n * (6 * (m - ⌊m / (a / e)⌋ * (a / e)))))) := by
    rintro n j hnj z ⟨hz1, hz2⟩
    have hs : (z + 6 * n * m) / a ∈ Icc (1 : ℝ) 5 := by
      rw [mem_Icc, le_div_iff₀ ha0, div_le_iff₀ ha0]
      rcases hm3 with rfl | hm3
      · rcases hnj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          push_cast at * <;> constructor <;> linarith
      · have hm4 : (2 : ℝ) ≤ m := by exact_mod_cast hm3
        rcases hnj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          push_cast at * <;> constructor <;> linarith
    rcases h hs with h1 | h1 | h1 | h1
    · refine absurd h1 (not_mem_train_of_gap (one_div_pos.mpr ha0) (j := n * m + j) ?_ ?_) <;>
        rw [zero_add, one_div_mul_eq_div] <;> refine div_le_div_of_nonneg_right ?_ ha0.le <;>
        push_cast <;> linarith
    · exact Or.inl (transfer hb0 h1)
    · exact Or.inr (Or.inl (transfer hc0 h1))
    · exact Or.inr (Or.inr (transfer he0 h1))
  have hp0 : 0 < a / b := div_pos ha0 hb0
  have hq0 : 0 < a / c := div_pos ha0 hc0
  have hr0 : 0 < a / e := div_pos ha0 he0
  have hp1 : a / b < 1 := (div_lt_one hb0).mpr hab
  have hqp : a / c < a / b := div_lt_div_of_pos_left ha0 hb0 hbc
  have hrq : a / e < a / c := div_lt_div_of_pos_left ha0 hc0 hce
  have offset : ∀ q : ℝ, 0 < q → 0 ≤ 6 * (m - ⌊m / q⌋ * q) ∧ 6 * (m - ⌊m / q⌋ * q) < 6 * q := by
    intro q hq
    have h1 := (le_div_iff₀ hq).mp (Int.floor_le (m / q))
    have h2 := (div_lt_iff₀ hq).mp (Int.lt_floor_add_one (m / q))
    constructor <;> linarith
  obtain ⟨h1, h2, -⟩ := of_cover_three le_rfl hr0 hrq hqp hp1 (c := 1)
    ((Icc_subset_Icc (by norm_num) (by norm_num)).trans (hgap 1 0 (by simp)))
  norm_num at h1 h2
  obtain ⟨n, j, hnj, h3⟩ := exists_gap_not_covered hp1 hqp hrq hr0 (by linarith) (by linarith)
    (offset _ hp0).1 (offset _ hp0).2 (offset _ hq0).1 (offset _ hq0).2 (offset _ hr0).1
    (offset _ hr0).2
  exact h3 (hgap n j hnj)

/-! ### The case `a ≤ 17/5` -/

/-- The unknowns of the certificates for `a ≤ 17/5`. -/
def lapVector (K L : ℤ) (a b c e : ℝ) : List ℝ := [1 / K, 1 / a, 1 / b, 1 / c, 1 / (L * e)]

section Laps

variable {K L : ℤ} {a b c e : ℝ}

/-- If the trains of `a, b, c, e` cover a window, the four windows made from it are covered. -/
theorem covered_lapWindows (hL : 0 < L) (ha : 1 < a) (hab : a < b) (hbc : b < c) (hce : c < e)
    {l r : Form} {h : Bool}
    (hI : ∀ s, l.eval (lapVector K L a b c e) ≤ s → s ≤ r.eval (lapVector K L a b c e) →
      (h = true → s < r.eval (lapVector K L a b c e)) → s ∈ fourTrains a b c e) :
    ∀ W ∈ lapWindows L l r h, W.Covered (lapVector K L a b c e) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  have he0 : 0 < e := hc0.trans hce
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have eL : (L : ℝ) * (1 / (L * e)) = 1 / e := by field_simp
  have h1 : Train.points ⟨[], [0, 6], [0, 1]⟩ (lapVector K L a b c e) = train 6 (1 / a) 0 :=
    Train.points_eq (by simp [Form.eval]) (by simp [Form.eval, lapVector])
      (by simp [Form.eval, lapVector])
  have h2 : Train.points ⟨[], [0, 0, 6], [0, 0, 1]⟩ (lapVector K L a b c e) = train 6 (1 / b) 0 :=
    Train.points_eq (by simp [Form.eval]) (by simp [Form.eval, lapVector])
      (by simp [Form.eval, lapVector])
  have h3 : Train.points ⟨[], [0, 0, 0, 6], [0, 0, 0, 1]⟩ (lapVector K L a b c e) =
      train 6 (1 / c) 0 :=
    Train.points_eq (by simp [Form.eval]) (by simp [Form.eval, lapVector])
      (by simp [Form.eval, lapVector])
  have h4 : Train.points ⟨[], [0, 0, 0, 0, 6 * L], [0, 0, 0, 0, L]⟩ (lapVector K L a b c e) =
      train 6 (1 / e) 0 := by
    refine Train.points_eq (by simp [Form.eval]) ?_ ?_ <;>
      simp only [Form.eval, lapVector] <;> push_cast <;> linarith
  have h0 : (lapWindow L l r h).Covered (lapVector K L a b c e) := by
    intro s hs hs' hh
    have := hI s hs hs' hh
    rw [fourTrains, ← h1, ← h2, ← h3, ← h4] at this
    rcases this with h | h | h | h
    exacts [⟨_, by simp [lapWindow], h⟩, ⟨_, by simp [lapWindow], h⟩, ⟨_, by simp [lapWindow], h⟩,
      ⟨_, by simp [lapWindow], h⟩]
  have hr := one_div_pos.mpr he0
  have hrq := one_div_lt_one_div_of_lt hc0 hce
  have hqp := one_div_lt_one_div_of_lt hb0 hbc
  have d1 : Form.eval [0, 0, 0, 0, L] (lapVector K L a b c e) = 1 / e := by
    simp only [Form.eval, lapVector]; push_cast; linarith
  have d2 : Form.eval [0, 0, 0, 2] (lapVector K L a b c e) = 2 * (1 / c) := by
    simp only [Form.eval, lapVector]; push_cast; ring
  have d3 : Form.eval [0, 0, 5] (lapVector K L a b c e) = 5 * (1 / b) := by
    simp only [Form.eval, lapVector]; push_cast; ring
  intro W hW
  simp only [lapWindows, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl | rfl | rfl
  · exact h0
  · refine h0.shrink 3 _ fun s hs => not_Icc_subset_one hr (ω := 0) (z := s) ?_
    rw [d1] at hs
    intro y hy
    simpa [lapWindow, h4] using hs y hy
  · refine h0.shrink 2 _ fun s hs => not_Icc_subset_two hr hrq (ω := 0) (ω' := 0) (z := s) ?_
    rw [d2] at hs
    intro y hy
    simpa [lapWindow, h3, h4] using hs y hy
  · refine h0.shrink 1 _ fun s hs => not_Icc_subset_three hr hrq hqp (ω := 0) (ω' := 0) (ω'' := 0)
      (z := s) ?_
    rw [d3] at hs
    intro y hy
    simpa [lapWindow, h2, h3, h4] using hs y hy

theorem period_lapWindows (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (he : 0 < e) (l r : Form)
    (h : Bool) : ∀ W ∈ lapWindows L l r h, ∀ t ∈ W.trains,
      0 ≤ t.period.eval (lapVector K L a b c e) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have h1 : 0 ≤ 6 * a⁻¹ := by positivity
  have h2 : 0 ≤ 6 * b⁻¹ := by positivity
  have h3 : 0 ≤ 6 * c⁻¹ := by positivity
  have h4 : 0 ≤ 6 * (L : ℝ) * (e⁻¹ * (L : ℝ)⁻¹) := by positivity
  simp [lapWindows, lapWindow, Window.shrink, Train.widen, Form.eval, lapVector, h1, h2, h3, h4]

theorem holds_lapConstraints (hK : 0 < K) (hL : 0 < L) (ha : 1 < a) (hab : a < b) (hbc : b < c)
    (hce : c < e) (ha' : a ≤ 17 / 5) :
    ∀ C ∈ lapConstraints K L, C.Holds (lapVector K L a b c e) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  have he0 : 0 < e := hc0.trans hce
  have eK : (K : ℝ) * (1 / K) = 1 := by field_simp
  have eL : (L : ℝ) * (1 / (L * e)) = 1 / e := by field_simp
  have h1 : 1 / a < 1 := by rwa [div_lt_one ha0]
  have h2 := one_div_lt_one_div_of_lt ha0 hab
  have h3 := one_div_lt_one_div_of_lt hb0 hbc
  have h4 := one_div_lt_one_div_of_lt hc0 hce
  have h5 : 5 / 17 ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
  have h6 : (0 : ℝ) < 1 / K := by positivity
  have h7 : (0 : ℝ) < 1 / (L * e) := by positivity
  intro C hC
  simp only [lapConstraints, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Constraint.Holds, Form.eval, lapVector] <;> push_cast <;>
    refine ⟨by linarith, fun h => ?_⟩ <;> first | linarith | simp at h

theorem eval_ratioGe (hK : 0 < K) (hL : 0 < L) (he : 0 < e) (n d : ℤ) :
    (ratioGe K L n d).eval (lapVector K L a b c e) = (d * e - n) / e := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [ratioGe, Form.eval, lapVector]
  push_cast
  field_simp
  ring

theorem eval_ratioLe (hK : 0 < K) (hL : 0 < L) (he : 0 < e) (n d : ℤ) :
    (ratioLe K L n d).eval (lapVector K L a b c e) = (n - d * e) / e := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  simp only [ratioLe, Form.eval, lapVector]
  push_cast
  field_simp
  ring

/-- **Propositions 3.2 and 3.3, and the upper bound in (1.2).** If the trains of `1 < a < b < c < e` cover
`[1, 5]`, then `e < 1235/187`. -/
theorem ratio_lt_of_cover (ha : 1 < a) (hab : a < b) (hbc : b < c) (hce : c < e)
    (h : Icc 1 5 ⊆ fourTrains a b c e) : e < 1235 / 187 := by
  by_contra! he
  have ha' : a ≤ 17 / 5 := by
    by_contra! hc
    exact not_cover_five_fast hc.le hab hbc hce h
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  have he0 : 0 < e := hc0.trans hce
  have hcov := covered_lapWindows (K := 1) (L := 1) one_pos ha hab hbc hce (l := [1]) (r := [5 * 1])
    (h := false) fun s h1 h2 _ => h ⟨by simpa [Form.eval, lapVector] using h1,
      by simpa [Form.eval, lapVector] using h2⟩
  have key : ∀ {f : Form} {T : Tree}, 0 ≤ f.eval (lapVector 1 1 a b c e) →
      check (firstLap 1 1) T
        (.absurd ((false, f) :: (false, ratioGe 1 1 1235 187) :: lapConstraints 1 1)) = true →
      False := by
    intro f T hf hT
    have h0 : 0 ≤ (ratioGe 1 1 1235 187).eval (lapVector 1 1 a b c e) := by
      rw [eval_ratioGe one_pos one_pos he0]
      refine div_nonneg ?_ he0.le
      push_cast; linarith
    obtain ⟨W, hW, h⟩ := not_covered_of_check hT (List.forall_mem_cons.mpr
      ⟨⟨hf, fun h => by simp at h⟩, List.forall_mem_cons.mpr ⟨⟨h0, fun h => by simp at h⟩,
        holds_lapConstraints one_pos one_pos ha hab hbc hce ha'⟩⟩)
      (period_lapWindows one_pos ha0 hb0 hc0 he0 _ _ _)
    exact h (hcov W hW)
  rcases le_total (11 / 5) a with h1 | h1
  · refine key ?_ check_certRange1
    have : 1 / a ≤ 5 / 11 := by rw [div_le_iff₀ ha0]; linarith
    simp only [Form.eval, lapVector]; push_cast; linarith
  · refine key ?_ check_certRange2
    have : 5 / 11 ≤ 1 / a := by rw [le_div_iff₀ ha0]; linarith
    simp only [Form.eval, lapVector]; push_cast; linarith

/-- The common part of the six cases of the profile. -/
theorem exists_not_mem_of_check (hK : 0 < K) (hL : 0 < L) (ha : 1 < a) (hab : a < b) (hbc : b < c)
    (hce : c < e) (h : Icc 1 5 ⊆ fourTrains a b c e) {r : Form} {hh : Bool} {T : Tree} {c₁ c₂ : Constraint}
    (hT : check (firstLap K L ++ lapWindows L [7 * K] r hh) T
      (.absurd (c₁ :: c₂ :: lapConstraints K L)) = true)
    (h₁ : c₁.Holds (lapVector K L a b c e)) (h₂ : c₂.Holds (lapVector K L a b c e)) :
    ∃ s, 7 ≤ s ∧ s ≤ r.eval (lapVector K L a b c e) ∧
      (hh = true → s < r.eval (lapVector K L a b c e)) ∧ s ∉ fourTrains a b c e := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : a ≤ 17 / 5 := by
    by_contra! hc
    exact not_cover_five_fast hc.le hab hbc hce h
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := ha0.trans hab
  have hc0 : 0 < c := hb0.trans hbc
  have he0 : 0 < e := hc0.trans hce
  have hlap : ∀ n : ℤ, Form.eval [n * K] (lapVector K L a b c e) = n := by
    intro n
    simp only [Form.eval, lapVector]; push_cast; field_simp; ring
  by_contra! hc
  obtain ⟨W, hW, h3⟩ := not_covered_of_check hT (List.forall_mem_cons.mpr
    ⟨h₁, List.forall_mem_cons.mpr ⟨h₂, holds_lapConstraints hK hL ha hab hbc hce ha'⟩⟩) (by
      intro W hW
      rcases List.mem_append.mp hW with hW | hW
      exacts [period_lapWindows hL ha0 hb0 hc0 he0 _ _ _ W hW,
        period_lapWindows hL ha0 hb0 hc0 he0 _ _ _ W hW])
  refine h3 ?_
  rcases List.mem_append.mp hW with hW | hW
  · refine covered_lapWindows hL ha hab hbc hce (fun s h1 h2 _ => h ⟨?_, ?_⟩) W hW
    · have := hlap 1; rw [one_mul] at this; rw [this] at h1; exact_mod_cast h1
    · rw [hlap 5] at h2; exact_mod_cast h2
  · refine covered_lapWindows hL ha hab hbc hce (fun s h1 h2 h3 => ?_) W hW
    rw [hlap 7] at h1
    exact hc s (by exact_mod_cast h1) h2 h3

/-- The lower bound in (1.2). If the trains of `1 < a < b < c < e` cover `[1, 5]`, then `5 < e`: otherwise
no train contains `1`. -/
theorem five_lt_of_cover (ha : 1 < a) (hab : a < b) (hbc : b < c) (hce : c < e)
    (h : Icc 1 5 ⊆ fourTrains a b c e) : 5 < e := by
  by_contra! he
  have key : ∀ v : ℝ, 1 < v → v ≤ 5 → (1 : ℝ) ∉ train 6 (1 / v) 0 := by
    intro v hv hv' hm
    obtain ⟨j, h1, h2⟩ := (mem_train_inv (by linarith)).mp hm
    push_cast at h1 h2
    have h3 : (0 : ℝ) < j := by linarith
    have h4 : (j : ℝ) < 1 := by linarith
    have h5 : 0 < j := by exact_mod_cast h3
    have h6 : j < 1 := by exact_mod_cast h4
    omega
  rcases h ⟨le_rfl, by norm_num⟩ with h | h | h | h
  · exact key a ha (by linarith) h
  · exact key b (by linarith) (by linarith) h
  · exact key c (by linarith) (by linarith) h
  · exact key e (by linarith) he h

end Laps

/-! ### The profile -/

/-- The function `Φ` of (1.3). -/
def fiveProfile (ρ : ℝ) : ℝ :=
  if ρ ≤ 725 / 133 then 475 / (11 * ρ)
  else if ρ ≤ 7163 / 1309 then 2527 / 319
  else if ρ ≤ 89167 / 14399 then 89167 / (2057 * ρ)
  else if 85 / 13 < ρ ∧ ρ < 361 / 55 then 49 / ρ
  else 7

theorem fiveProfile_lt {ρ : ℝ} (h : 5 < ρ) : fiveProfile ρ < 95 / 11 := by
  have h0 : 0 < ρ := by linarith
  unfold fiveProfile
  split_ifs with h1 h2 h3 h4
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · norm_num
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  · rw [div_lt_div_iff₀ h0 (by norm_num)]; linarith
  · norm_num

theorem seven_le_fiveProfile {ρ : ℝ} (h : 0 < ρ) : 7 ≤ fiveProfile ρ := by
  unfold fiveProfile
  split_ifs with h1 h2 h3 h4
  · rw [le_div_iff₀ (by positivity)]; linarith
  · norm_num
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ h]; linarith [h4.2]
  · exact le_rfl

theorem constraint_holds {f : Form} {x : List ℝ} {b : Bool} (h : 0 ≤ f.eval x)
    (h' : b = true → 0 < f.eval x) : Constraint.Holds (b, f) x := ⟨h, h'⟩

/-- **The upper bound in (1.3).** If the trains of `1 < a < b < c < e` cover `[1, 5]`, they leave some
`s ≥ 7` free that is at most `Φ(e)`, and less than `Φ(e)` if `e < 89167/14399`. -/
theorem exists_not_mem_le_profile {a b c e : ℝ} (ha : 1 < a) (hab : a < b) (hbc : b < c) (hce : c < e)
    (h : Icc 1 5 ⊆ fourTrains a b c e) :
    ∃ s, 7 ≤ s ∧ s ≤ fiveProfile e ∧ (e < 89167 / 14399 → s < fiveProfile e) ∧
      s ∉ fourTrains a b c e := by
  have h5 := five_lt_of_cover ha hab hbc hce h
  have hm := ratio_lt_of_cover ha hab hbc hce h
  have he : 0 < e := by linarith
  have ge : ∀ {K L : ℤ}, 0 < K → 0 < L → ∀ {n d : ℤ}, (n : ℝ) ≤ d * e →
      Constraint.Holds (false, ratioGe K L n d) (lapVector K L a b c e) := by
    intro K L hK hL n d h
    refine constraint_holds ?_ (by simp)
    rw [eval_ratioGe hK hL he]
    exact div_nonneg (by linarith) he.le
  have le : ∀ {K L : ℤ}, 0 < K → 0 < L → ∀ {n d : ℤ}, (d * e : ℝ) ≤ n →
      Constraint.Holds (false, ratioLe K L n d) (lapVector K L a b c e) := by
    intro K L hK hL n d h
    refine constraint_holds ?_ (by simp)
    rw [eval_ratioLe hK hL he]
    exact div_nonneg (by linarith) he.le
  have gt : ∀ {K L : ℤ}, 0 < K → 0 < L → ∀ {n d : ℤ}, (n : ℝ) < d * e →
      Constraint.Holds (true, ratioGe K L n d) (lapVector K L a b c e) := by
    intro K L hK hL n d h
    have : 0 < (ratioGe K L n d).eval (lapVector K L a b c e) := by
      rw [eval_ratioGe hK hL he]
      exact div_pos (by linarith) he
    exact constraint_holds this.le fun _ => this
  have lt : ∀ {K L : ℤ}, 0 < K → 0 < L → ∀ {n d : ℤ}, (d * e : ℝ) < n →
      Constraint.Holds (true, ratioLe K L n d) (lapVector K L a b c e) := by
    intro K L hK hL n d h
    have : 0 < (ratioLe K L n d).eval (lapVector K L a b c e) := by
      rw [eval_ratioLe hK hL he]
      exact div_pos (by linarith) he
    exact constraint_holds this.le fun _ => this
  by_cases h1 : e ≤ 725 / 133
  · obtain ⟨s, h7, -, hs, hn⟩ := exists_not_mem_of_check (by norm_num) (by norm_num) ha hab hbc hce h
      check_certProfile1 (le (by norm_num) (by norm_num) (by push_cast; linarith))
      (gt (by norm_num) (by norm_num) (by push_cast; linarith))
    have e1 : Form.eval [0, 0, 0, 0, 475] (lapVector 1 11 a b c e) = fiveProfile e := by
      rw [fiveProfile, ite_eq_left h1]
      simp only [Form.eval, lapVector]; push_cast; field_simp; ring
    rw [e1] at hs
    exact ⟨s, h7, (hs rfl).le, fun _ => hs rfl, hn⟩
  by_cases h2 : e ≤ 7163 / 1309
  · obtain ⟨s, h7, -, hs, hn⟩ := exists_not_mem_of_check (by norm_num) (by norm_num) ha hab hbc hce h
      check_certProfile2 (le (by norm_num) (by norm_num) (by push_cast; linarith))
      (ge (by norm_num) (by norm_num) (by push_cast; linarith))
    have e1 : Form.eval [2527] (lapVector 319 1 a b c e) = fiveProfile e := by
      rw [fiveProfile, ite_eq_right h1, ite_eq_left h2]
      simp only [Form.eval, lapVector]; push_cast; ring
    rw [e1] at hs
    exact ⟨s, h7, (hs rfl).le, fun _ => hs rfl, hn⟩
  by_cases h3 : e < 89167 / 14399
  · obtain ⟨s, h7, -, hs, hn⟩ := exists_not_mem_of_check (by norm_num) (by norm_num) ha hab hbc hce h
      check_certProfile3 (lt (by norm_num) (by norm_num) (by push_cast; linarith))
      (ge (by norm_num) (by norm_num) (by push_cast; linarith))
    have e1 : Form.eval [0, 0, 0, 0, 89167] (lapVector 1 2057 a b c e) = fiveProfile e := by
      rw [fiveProfile, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3.le]
      simp only [Form.eval, lapVector]; push_cast; field_simp; ring
    rw [e1] at hs
    exact ⟨s, h7, (hs rfl).le, fun _ => hs rfl, hn⟩
  have h7' := seven_le_fiveProfile he
  have e0 : Form.eval [7] (lapVector 1 1 a b c e) = 7 := by
    simp only [Form.eval, lapVector]; push_cast; ring
  by_cases h4 : e ≤ 85 / 13
  · obtain ⟨s, h7, hs, -, hn⟩ := exists_not_mem_of_check (by norm_num) (by norm_num) ha hab hbc hce h
      check_certProfile4 (le (by norm_num) (by norm_num) (by push_cast; linarith))
      (ge (by norm_num) (by norm_num) (by push_cast; linarith))
    rw [e0] at hs
    exact ⟨s, h7, hs.trans h7', fun h => absurd h h3, hn⟩
  by_cases h6 : e < 361 / 55
  · obtain ⟨s, h7, hs, -, hn⟩ := exists_not_mem_of_check (by norm_num) (by norm_num) ha hab hbc hce h
      check_certProfile5 (lt (by norm_num) (by norm_num) (by push_cast; linarith))
      (gt (by norm_num) (by norm_num) (by push_cast; linarith))
    have e1 : Form.eval [0, 0, 0, 0, 49] (lapVector 1 1 a b c e) = fiveProfile e := by
      rw [fiveProfile, ite_eq_right h1, ite_eq_right h2, ite_eq_right (by linarith), ite_eq_left ⟨by linarith, h6⟩]
      simp only [Form.eval, lapVector]; push_cast; field_simp; ring
    rw [e1] at hs
    exact ⟨s, h7, hs, fun h => absurd h h3, hn⟩
  · obtain ⟨s, h7, hs, -, hn⟩ := exists_not_mem_of_check (by norm_num) (by norm_num) ha hab hbc hce h
      check_certProfile6 (lt (by norm_num) (by norm_num) (by push_cast; linarith))
      (ge (by norm_num) (by norm_num) (by push_cast; linarith))
    rw [e0] at hs
    exact ⟨s, h7, hs.trans h7', fun h => absurd h h3, hn⟩

/-! ### Theorem 1.1 -/

/-- Normalization to `v₁ = 1`, with the ratios. -/
theorem exists_normalized_ratio {k : ℕ} [NeZero k] {v : Fin k → ℝ} (hv : IsSpeeds v) :
    ∃ w : Fin k → ℝ, IsSpeeds w ∧ w 0 = 1 ∧ tau w = tau v ∧ ∀ i, w i = v i / v 0 := by
  have h0 := inv_pos.mpr hv.1
  refine ⟨fun i => (v 0)⁻¹ * v i, ⟨mul_pos h0 hv.1, fun i j hij => ?_⟩,
    inv_mul_cancel₀ hv.1.ne', ?_, fun i => (div_eq_inv_mul _ _).symm⟩
  · exact mul_lt_mul_of_pos_left (hv.2 hij) h0
  · rw [tau, tau, arrivals_const_mul h0]

/-- The trains of a late vector cover `[1, 5]`. -/
theorem cover_of_late {w : Fin 5 → ℝ} (hw : IsSpeeds w) (h0 : w 0 = 1)
    (h : ((5 / 6 : ℝ) : EReal) < tau w) : Icc 1 5 ⊆ fourTrains (w 1) (w 2) (w 3) (w 4) := by
  have h1 := (late_iff_cover hw h0).mp (by
    rwa [show ((5 : ℕ) / ((5 : ℕ) + 1) : ℝ) = 5 / 6 by norm_num])
  intro s hs
  obtain ⟨i, hi, hs⟩ := mem_iUnion₂.mp (h1 (by simpa using hs))
  fin_cases i
  · exact absurd rfl hi
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr (Or.inl hs))
  · exact Or.inr (Or.inr (Or.inr hs))

/-- **Theorem 1.1, the range (1.2).** If `τ(v) > 5/6`, then `5 < v₅/v₁ < 1235/187`. -/
theorem ratio_of_late {v : Fin 5 → ℝ} (hv : IsSpeeds v) (h : ((5 / 6 : ℝ) : EReal) < tau v) :
    5 < v 4 / v 0 ∧ v 4 / v 0 < 1235 / 187 := by
  obtain ⟨w, hw, h0, e, hr⟩ := exists_normalized_ratio hv
  have hc := cover_of_late hw h0 (e ▸ h)
  have h1 : 1 < w 1 := h0 ▸ hw.2 (by decide : (0 : Fin 5) < 1)
  have h2 := hw.2 (by decide : (1 : Fin 5) < 2)
  have h3 := hw.2 (by decide : (2 : Fin 5) < 3)
  have h4 := hw.2 (by decide : (3 : Fin 5) < 4)
  rw [← hr]
  exact ⟨five_lt_of_cover h1 h2 h3 h4 hc, ratio_lt_of_cover h1 h2 h3 h4 hc⟩

/-- A late vector has a good time that is at most `Φ(v₅/v₁)/6`, and less if `v₅/v₁ < 89167/14399`. -/
theorem exists_arrival_of_late {v : Fin 5 → ℝ} (hv : IsSpeeds v) (h : ((5 / 6 : ℝ) : EReal) < tau v) :
    ∃ x : ℝ, tau v ≤ x ∧ x ≤ fiveProfile (v 4 / v 0) / 6 ∧
      (v 4 / v 0 < 89167 / 14399 → x < fiveProfile (v 4 / v 0) / 6) := by
  obtain ⟨w, hw, h0, e, hr⟩ := exists_normalized_ratio hv
  have hc := cover_of_late hw h0 (e ▸ h)
  have h1 : 1 < w 1 := h0 ▸ hw.2 (by decide : (0 : Fin 5) < 1)
  have h2 := hw.2 (by decide : (1 : Fin 5) < 2)
  have h3 := hw.2 (by decide : (2 : Fin 5) < 3)
  have h4 := hw.2 (by decide : (3 : Fin 5) < 4)
  obtain ⟨s, h7, hs, hs', hn⟩ := exists_not_mem_le_profile h1 h2 h3 h4 hc
  have h9 := fiveProfile_lt (five_lt_of_cover h1 h2 h3 h4 hc)
  have hg : s ∈ goodValues w := by
    refine ⟨by linarith, fun i hi => hn ?_⟩
    fin_cases i
    · refine absurd hi (not_mem_train_of_gap (j := 1) (by simp [h0]) ?_ ?_) <;>
        simp [h0] <;> linarith
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  have hx : s / 6 ∈ arrivals w := by
    have h5 := mem_arrivals_of_goodValues hw.pos hg
    rw [h0, one_mul] at h5
    convert h5 using 1
    norm_num
  rw [← hr, ← e]
  exact ⟨s / 6, iInf₂_le _ hx, by linarith, fun h => by linarith [hs' h]⟩

/-- **Theorem 1.1, the profile (1.3), upper bound.** If `5 < v₅/v₁`, then `6 τ(v) ≤ Φ(v₅/v₁)`. -/
theorem tau_le_profile {v : Fin 5 → ℝ} (hv : IsSpeeds v) (h5 : 5 < v 4 / v 0) :
    tau v ≤ ((fiveProfile (v 4 / v 0) / 6 : ℝ) : EReal) := by
  by_cases h : ((5 / 6 : ℝ) : EReal) < tau v
  · obtain ⟨x, h1, h2, -⟩ := exists_arrival_of_late hv h
    exact h1.trans (EReal.coe_le_coe_iff.mpr h2)
  · refine (not_lt.mp h).trans (EReal.coe_le_coe_iff.mpr ?_)
    linarith [seven_le_fiveProfile (show 0 < v 4 / v 0 by linarith)]

/-- **Theorem 1.1, attainment.** The bound of `tau_le_profile` is strict if `v₅/v₁ < 89167/14399`. -/
theorem tau_lt_profile {v : Fin 5 → ℝ} (hv : IsSpeeds v) (h5 : 5 < v 4 / v 0)
    (h' : v 4 / v 0 < 89167 / 14399) : tau v < ((fiveProfile (v 4 / v 0) / 6 : ℝ) : EReal) := by
  by_cases h : ((5 / 6 : ℝ) : EReal) < tau v
  · obtain ⟨x, h1, -, h2⟩ := exists_arrival_of_late hv h
    exact h1.trans_lt (EReal.coe_lt_coe_iff.mpr (h2 h'))
  · refine (not_lt.mp h).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    linarith [seven_le_fiveProfile (show 0 < v 4 / v 0 by linarith)]

/-- For five speeds `τ(v) < 95/66`. -/
theorem tau_five_lt {v : Fin 5 → ℝ} (hv : IsSpeeds v) : tau v < ((95 / 66 : ℝ) : EReal) := by
  by_cases h : ((5 / 6 : ℝ) : EReal) < tau v
  · have h5 := (ratio_of_late hv h).1
    refine (tau_le_profile hv h5).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    linarith [fiveProfile_lt h5]
  · exact (not_lt.mp h).trans_lt (EReal.coe_lt_coe_iff.mpr (by norm_num))

/-- **Theorem 1.1: `S₅ = 95/66`.** By `tau_five_lt` the supremum is not attained. -/
theorem S_five : S 5 = ((95 / 66 : ℝ) : EReal) :=
  le_antisymm (iSup₂_le fun _ hv => (tau_five_lt hv).le) S_five_ge

/-- **Theorem 1.1** for integer speeds. -/
theorem SInt_five : SInt 5 = ((95 / 66 : ℝ) : EReal) :=
  le_antisymm ((SInt_le_S 5).trans S_five.le) five_le_SInt

end Paper3
