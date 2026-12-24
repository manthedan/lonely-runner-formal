module

public import Paper2UniformShift.Defs
public import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic

/-! # Explicit phases: the upper bounds for `{0,1}²`, `{0,1} × {0,1,2}` and `{0,…,5}`

For fixed phases the period of the time is cut into intervals. On each of them a closed chain of
runners has steps at most `w`, so that every point of the circle is within `w / 2` of a runner. -/

@[expose] public section
noncomputable section

namespace Paper2

open Set

/-- If consecutive points of a chain advance by at most `w`, then every point between the first and
the last lies within `w / 2` of the chain. The chain need not be increasing. -/
theorem chain_cover {β : Type*} (f : β → ℝ) {w : ℝ} (hw : 0 ≤ w) (x : ℝ) (c : β) (hc : x < f c) :
    ∀ (l : List β) (a : β), (a :: l ++ [c]).IsChain (fun a b => f b - f a ≤ w) → f a ≤ x →
      ∃ b ∈ a :: l ++ [c], |x - f b| ≤ w / 2
  | [], a, h, ha => by
    have h1 : f c - f a ≤ w := by simpa using h
    rcases le_total (x - f a) (w / 2) with h2 | h2
    · exact ⟨a, by simp, abs_le.2 ⟨by linarith, h2⟩⟩
    · exact ⟨c, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩
  | b :: l, a, h, ha => by
    have h1 : f b - f a ≤ w ∧ (b :: l ++ [c]).IsChain (fun a b => f b - f a ≤ w) := by
      simpa using h
    rcases le_or_gt (f b) x with h3 | h3
    · obtain ⟨d, hd, h4⟩ := chain_cover f hw x c hc l b h1.2 h3
      exact ⟨d, List.mem_cons_of_mem _ hd, h4⟩
    · rcases le_total (x - f a) (w / 2) with h2 | h2
      · exact ⟨a, by simp, abs_le.2 ⟨by linarith, h2⟩⟩
      · exact ⟨b, by simp, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- A closed chain `(a, n), …, (a, n + 1)` of lifts `P i + n` with steps at most `w` shows that
every point of the circle is within `w / 2` of one of the runners of the chain. -/
theorem closed_chain {β : Type*} (P : β → ℝ) {w : ℝ} (hw : 0 ≤ w) (a : β) (n : ℤ)
    (l : List (β × ℤ)) (h : ((a, n) :: l ++ [(a, n + 1)]).IsChain
      (fun p q => (P q.1 + q.2) - (P p.1 + p.2) ≤ w)) (s : Circ) :
    ∃ i ∈ a :: l.map Prod.fst, ‖s + (P i : Circ)‖ ≤ w / 2 := by
  obtain ⟨x, hx, hxs⟩ : -s ∈ ((↑) : ℝ → Circ) '' Ico (P a + n) (P a + n + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  obtain ⟨b, hb, hb'⟩ := chain_cover (fun p : β × ℤ => P p.1 + p.2) hw x (a, n + 1)
    (by have := hx.2; push_cast; linarith) l (a, n) h hx.1
  refine ⟨b.1, ?_, ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | hb | rfl
    · simp
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem hb)
    · simp
  · have h1 : s + (P b.1 : Circ) = ((P b.1 + b.2 - x : ℝ) : Circ) := by
      rw [← neg_neg s, ← hxs]; simp; abel
    rw [h1, UnitAddCircle.norm_eq]
    refine (round_le _ 0).trans ?_
    rw [Int.cast_zero, sub_zero, abs_sub_comm]
    exact hb'

/-- A point of the circle has a representative in `[0,1)`. -/
theorem exists_rep (t : Circ) : ∃ x ∈ Ico (0 : ℝ) 1, (x : Circ) = t := by
  have : t ∈ ((↑) : ℝ → Circ) '' Ico (0 : ℝ) (0 + 1) := by
    rw [AddCircle.coe_image_Ico_eq]; trivial
  simpa using this

/-- Reduce a closed chain with explicit entries to linear inequalities in the time. -/
macro "chain_check " p:ident : tactic => `(tactic|
  (simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      $p:ident]
   push_cast
   repeat' apply And.intro
   all_goals first | trivial | linarith))

/-! ### Six runners -/

/-- The phases `(0, 2, 5, 19, 9, 0) / 35`. -/
def phase6 (i : ℤ) : ℝ :=
  if i = 1 then 2 / 35 else if i = 2 then 5 / 35 else if i = 3 then 19 / 35
  else if i = 4 then 9 / 35 else 0

/-- The largest gap is at most `16/35`: seven time intervals, each with one closed chain. -/
theorem six_witness (s t : Circ) : ∃ i ∈ ({0, 1, 2, 3, 4, 5} : Finset ℤ),
    ‖s + (phase6 i : Circ) + i • t‖ ≤ 8 / 35 := by
  obtain ⟨x, ⟨h0, h1⟩, rfl⟩ := exists_rep t
  set P : ℤ → ℝ := fun i => phase6 i + i * x with hP
  have p : P 0 = 0 ∧ P 1 = 2 / 35 + x ∧ P 2 = 5 / 35 + 2 * x ∧ P 3 = 19 / 35 + 3 * x ∧
      P 4 = 9 / 35 + 4 * x ∧ P 5 = 5 * x := by simp [hP, phase6]
  have key : ∀ (a n : ℤ) (l : List (ℤ × ℤ)),
      ((a, n) :: l ++ [(a, n + 1)]).IsChain
        (fun p q => (P q.1 + q.2) - (P p.1 + p.2) ≤ 16 / 35) →
      (∀ i ∈ a :: l.map Prod.fst, i ∈ ({0, 1, 2, 3, 4, 5} : Finset ℤ)) →
      ∃ i ∈ ({0, 1, 2, 3, 4, 5} : Finset ℤ), ‖s + (phase6 i : Circ) + i • (x : Circ)‖ ≤ 8 / 35 := by
    intro a n l h hl
    obtain ⟨i, hi, h2⟩ := closed_chain P (by norm_num) a n l h s
    refine ⟨i, hl i hi, ?_⟩
    have h3 : s + (phase6 i : Circ) + i • (x : Circ) = s + (P i : Circ) := by
      rw [hP, AddCircle.coe_add, ← add_assoc, ← zsmul_eq_mul, AddCircle.coe_zsmul]
    rw [h3]; linarith
  rcases le_total x (1 / 5) with c1 | c1
  · exact key 0 0 [(1, 0), (2, 0), (5, 0), (4, 0), (3, 0)] (by chain_check p) (by decide)
  rcases le_total x (2 / 5) with c2 | c2
  · exact key 0 0 [(1, 0), (3, -1), (2, 0)] (by chain_check p) (by decide)
  rcases le_total x (17 / 35) with c3 | c3
  · exact key 5 0 [(1, 2), (3, 1)] (by chain_check p) (by decide)
  rcases le_total x (23 / 35) with c4 | c4
  · exact key 0 0 [(2, -1), (1, 0)] (by chain_check p) (by decide)
  rcases le_total x (5 / 7) with c5 | c5
  · exact key 5 0 [(1, 3), (4, 1)] (by chain_check p) (by decide)
  rcases le_total x (4 / 5) with c6 | c6
  · exact key 0 0 [(4, -3), (2, -1)] (by chain_check p) (by decide)
  · exact key 5 0 [(4, 1), (2, 3), (3, 2)] (by chain_check p) (by decide)

/-- **Theorem 1.3, upper bound.** `6 Γ({0,1,2,3,4,5}) ≤ 48/35`. -/
theorem six_upper : 6 * Gamma {0, 1, 2, 3, 4, 5} ≤ 48 / 35 := by
  have h : Gamma {0, 1, 2, 3, 4, 5} ≤ 8 / 35 :=
    freeSep_le (fun i => (phase6 i.1 : Circ)) fun s t =>
      let ⟨i, hi, h⟩ := six_witness s t; ⟨⟨i, hi⟩, h⟩
  linarith

/-! ### Two-row grids -/

/-- The grid `{0,1} × {0,…,n-1}` in `ℤ²`. -/
def grid (n : ℕ) : Finset (Fin 2 → ℤ) := Fintype.piFinset ![{0, 1}, Finset.Ico 0 (n : ℤ)]

theorem mem_grid {n : ℕ} {a c : ℤ} : ![a, c] ∈ grid n ↔ (a = 0 ∨ a = 1) ∧ 0 ≤ c ∧ c < n := by
  simp [grid, Fintype.mem_piFinset, Fin.forall_fin_two]

theorem grid_two_eq : grid 2 = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by decide

theorem grid_three_eq :
    grid 3 = {![0, 0], ![0, 1], ![0, 2], ![1, 0], ![1, 1], ![1, 2]} := by decide

/-- Second row shifted by a half in column one; all other phases are zero. -/
def phaseGrid (v : Fin 2 → ℤ) : ℝ := if v = ![1, 1] then 1 / 2 else 0

/-- If at every time `t₂` one of the two rows is covered by a closed chain with steps `w`, then the
grid has free-shift separation at most `w / 2`. -/
theorem grid_upper (n : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ Ico (0 : ℝ) 1, ∃ a : ℤ, (a = 0 ∨ a = 1) ∧ ∃ (c m : ℤ) (l : List (ℤ × ℤ)),
      (∀ i ∈ c :: l.map Prod.fst, 0 ≤ i ∧ i < n) ∧
      ((c, m) :: l ++ [(c, m + 1)]).IsChain (fun p q =>
        (phaseGrid ![a, q.1] + q.1 * x + q.2) - (phaseGrid ![a, p.1] + p.1 * x + p.2) ≤ w)) :
    GammaRank (grid n) ≤ w / 2 := by
  refine freeSep_le (fun v => (phaseGrid v.1 : Circ)) fun s t => ?_
  obtain ⟨x, hx, hxt⟩ := exists_rep (t 1)
  obtain ⟨a, ha, c, m, l, hl, hc⟩ := h x hx
  obtain ⟨i, hi, h2⟩ := closed_chain (fun i : ℤ => phaseGrid ![a, i] + i * x) hw c m l hc
    (s + a • t 0)
  refine ⟨⟨![a, i], mem_grid.2 ⟨ha, hl i hi⟩⟩, ?_⟩
  have h3 : s + (phaseGrid ![a, i] : Circ) + ∑ j, (![a, i] : Fin 2 → ℤ) j • t j
      = s + a • t 0 + ((phaseGrid ![a, i] + i * x : ℝ) : Circ) := by
    rw [AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, hxt, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  rw [h3]; exact h2

theorem phaseGrid_vals : phaseGrid ![0, 0] = 0 ∧ phaseGrid ![0, 1] = 0 ∧ phaseGrid ![0, 2] = 0 ∧
    phaseGrid ![1, 0] = 0 ∧ phaseGrid ![1, 1] = 1 / 2 ∧ phaseGrid ![1, 2] = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [phaseGrid]

/-- **Theorem 1.2 (iii), `n = 2`, upper bound.** `4 Γ({0,1}²) ≤ 3/2`. -/
theorem grid22_upper : 4 * GammaRank (grid 2) ≤ 3 / 2 := by
  have p := phaseGrid_vals
  have h : GammaRank (grid 2) ≤ 3 / 4 / 2 := by
    refine grid_upper 2 (by norm_num) fun x ⟨h0, h1⟩ => ?_
    rcases le_total x (1 / 4) with c1 | c1
    · refine ⟨1, by simp, 0, 0, [(1, 0)], by simp, ?_⟩
      chain_check p
    rcases le_total x (3 / 4) with c2 | c2
    · refine ⟨0, by simp, 0, 0, [(1, 0)], by simp, ?_⟩
      chain_check p
    · refine ⟨1, by simp, 0, 0, [(1, -1)], by simp, ?_⟩
      chain_check p
  linarith

/-- `6 Γ({0,1} × {0,1,2}) ≤ 3/2`, with the same phases and one more column. -/
theorem grid23_upper : 6 * GammaRank (grid 3) ≤ 3 / 2 := by
  have p := phaseGrid_vals
  have h : GammaRank (grid 3) ≤ 1 / 2 / 2 := by
    refine grid_upper 3 (by norm_num) fun x ⟨h0, h1⟩ => ?_
    rcases le_total x (1 / 4) with c1 | c1
    · refine ⟨1, by simp, 0, 0, [(2, 0), (1, 0)], by simp, ?_⟩
      chain_check p
    rcases le_total x (1 / 2) with c2 | c2
    · refine ⟨0, by simp, 0, 0, [(1, 0), (2, 0)], by simp, ?_⟩
      chain_check p
    rcases le_total x (3 / 4) with c3 | c3
    · refine ⟨0, by simp, 0, 0, [(2, -1), (1, 0)], by simp, ?_⟩
      chain_check p
    · refine ⟨1, by simp, 0, 0, [(1, -1), (2, -1)], by simp, ?_⟩
      chain_check p
  linarith

theorem norm_half_add {y : ℝ} (hy : |y| ≤ 1 / 2) : 1 / 2 - |y| ≤ ‖((1 / 2 + y : ℝ) : Circ)‖ := by
  rw [UnitAddCircle.norm_eq]
  have h1 := abs_le.1 hy
  have h2 := neg_abs_le y
  have h3 := le_abs_self y
  rcases le_or_gt (round (1 / 2 + y)) 0 with h | h
  · have : ((round (1 / 2 + y) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast h
    exact le_trans (by linarith) (le_abs_self _)
  · have : (1 : ℝ) ≤ ((round (1 / 2 + y) : ℤ) : ℝ) := by exact_mod_cast h
    exact le_trans (by linarith) (neg_le_abs _)

/-- **Theorem 1.2 (iii), `n = 2`, lower bound.** -/
theorem grid22_lower : 3 / 2 ≤ 4 * GammaRank (grid 2) := by
  have : Nonempty (grid 2) := ⟨⟨![0, 0], by decide⟩⟩
  have h : 3 / 8 ≤ GammaRank (grid 2) := by
    refine le_freeSep fun α => ?_
    have m00 : ![0, 0] ∈ grid 2 := by decide
    have m01 : ![0, 1] ∈ grid 2 := by decide
    have m10 : ![1, 0] ∈ grid 2 := by decide
    have m11 : ![1, 1] ∈ grid 2 := by decide
    obtain ⟨a, -, ha⟩ := exists_rep (α ⟨_, m00⟩)
    obtain ⟨b, -, hb⟩ := exists_rep (α ⟨_, m10⟩)
    obtain ⟨c, -, hc⟩ := exists_rep (α ⟨_, m01⟩)
    obtain ⟨d, hd', hd⟩ : α ⟨_, m11⟩ - α ⟨_, m10⟩ - (α ⟨_, m01⟩ - α ⟨_, m00⟩) ∈
        ((↑) : ℝ → Circ) '' Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
      rw [AddCircle.coe_image_Ico_eq]; trivial
    -- both rows have separation `d / 2` at time `t₂`, and `t₁` aligns their midpoints
    refine ⟨((1 / 2 - a + d / 4 : ℝ) : Circ),
      ![((a - b - d / 2 : ℝ) : Circ), ((a - c - d / 2 : ℝ) : Circ)], ?_⟩
    have hd1 : |d / 4| ≤ 1 / 8 := by rw [abs_le]; constructor <;> linarith [hd'.1, hd'.2]
    have hd2 : |-(d / 4)| ≤ 1 / 8 := by rwa [abs_neg]
    have k1 := norm_half_add (hd1.trans (by norm_num))
    have k2 := norm_half_add (hd2.trans (by norm_num))
    rintro ⟨v, hv⟩
    have hv' := hv
    rw [grid_two_eq] at hv'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    have e11 : α ⟨_, m11⟩ = ((d + b + (c - a) : ℝ) : Circ) := by
      rw [AddCircle.coe_add, AddCircle.coe_add, AddCircle.coe_sub, hd, ha, hb, hc]; abel
    rcases hv' with rfl | rfl | rfl | rfl
    · rw [← ha]; refine le_trans (by linarith) (k1.trans_eq ?_)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero]
      rw [← AddCircle.coe_add]; congr 2; ring
    · rw [← hc]; refine le_trans (by linarith) (k2.trans_eq ?_)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, zero_add,
        one_smul]
      rw [← AddCircle.coe_add, ← AddCircle.coe_add]; congr 2; ring
    · rw [← hb]; refine le_trans (by linarith) (k2.trans_eq ?_)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_smul, add_zero,
        one_smul]
      rw [← AddCircle.coe_add, ← AddCircle.coe_add]; congr 2; ring
    · rw [e11]; refine le_trans (by linarith) (k1.trans_eq ?_)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
      rw [← AddCircle.coe_add, ← AddCircle.coe_add, ← AddCircle.coe_add]; congr 2; ring
  linarith

/-- **Theorem 1.2 (iii), equality for `n = 2`.** `4 Γ({0,1}²) = 3/2`. -/
theorem grid22 : 4 * GammaRank (grid 2) = 3 / 2 := le_antisymm grid22_upper grid22_lower

end Paper2
