module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.GetD
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# A verified chain search

An executable form of the chain search of Definition 2.3. Bounds on speed ratios are fractions of natural
numbers. The function `chainSearch` returns `true` if every branch of the search ends before a given value
`X`; the main theorem `exists_free_of_chainSearch` shows that then every vector within the initial bounds
has a free value before `X`. The kernel evaluates `chainSearch` in later files.

The search is slightly more general than in the manuscript. Runner `j` is blocked while its phase is in one
of the open intervals `(M n - ρⱼ, M n + ρⱼ)`. The manuscript has `M = k + 1` and `ρⱼ = 1`.

Runners are numbered by natural numbers `0, …, k - 1`.
-/

@[expose] public section

namespace Paper3

/-- A matrix of upper bounds `vₗ / vₘ < Aₗₘ`, with entries `(numerator, denominator)`. -/
abbrev BoundMatrix := List (List (ℕ × ℕ))

namespace BoundMatrix

/-- The entry in row `l` and column `m`. -/
def entry (A : BoundMatrix) (l m : ℕ) : ℕ × ℕ := (A.getD l []).getD m (0, 0)

/-- Cancel the common factor of a fraction. -/
def reduce (a : ℕ × ℕ) : ℕ × ℕ := (a.1 / a.1.gcd a.2, a.2 / a.1.gcd a.2)

/-- The smaller of two fractions. -/
def minFrac (a b : ℕ × ℕ) : ℕ × ℕ := if a.1 * b.2 ≤ b.1 * a.2 then a else b

/-- The update (2.8) by the constraint `vᵢ / vⱼ < Q`. -/
def update (k : ℕ) (A : BoundMatrix) (i j : ℕ) (Q : ℕ × ℕ) : BoundMatrix :=
  (List.range k).map fun l => (List.range k).map fun m =>
    minFrac (A.entry l m) (reduce ((A.entry l i).1 * Q.1 * (A.entry j m).1,
      (A.entry l i).2 * Q.2 * (A.entry j m).2))

end BoundMatrix

open BoundMatrix

/-- The search from the endpoint `(i, u)` with bounds `A` and at most `fuel` jumps. At every node the
value `u v₀ / vᵢ` has to be less than `X` for all vectors within the bounds. -/
def chainSearch (k M : ℕ) (ρ : ℕ → ℕ) (X : ℕ × ℕ) : ℕ → BoundMatrix → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, A, i, u =>
    (if i = 0 then decide (u * X.2 < X.1)
      else decide (u * (A.entry 0 i).1 * X.2 ≤ X.1 * (A.entry 0 i).2)) &&
    (List.range k).all fun j =>
      (List.range ((u * (A.entry j i).1 / (A.entry j i).2 + ρ j) / M + 1)).all fun n =>
        decide ((M * n + ρ j) * (A.entry i j).1 ≤ u * (A.entry i j).2) ||
        decide (2 * ρ j < M * n + ρ j ∧
          u * (A.entry j i).1 ≤ (M * n + ρ j - 2 * ρ j) * (A.entry j i).2) ||
        chainSearch k M ρ X fuel
          (if 2 * ρ j < M * n + ρ j then
            update k (update k A j i (M * n + ρ j, u)) i j (u, M * n + ρ j - 2 * ρ j)
            else update k A j i (M * n + ρ j, u))
          j (M * n + ρ j)

/-- `x < (a.1 / a.2) y`, or `x ≤ (a.1 / a.2) y` if `strict` does not hold. -/
def FracBound (a : ℕ × ℕ) (strict : Prop) (x y : ℝ) : Prop :=
  0 < a.2 ∧ x * a.2 ≤ a.1 * y ∧ (strict → x * a.2 < a.1 * y)

/-- The vector `v` satisfies the bounds `A`. -/
def Within (k : ℕ) (A : BoundMatrix) (v : ℕ → ℝ) : Prop :=
  ∀ l < k, ∀ m < k, FracBound (A.entry l m) (l ≠ m) (v l) (v m)

/-- At the value `s` no runner is blocked. -/
def Free (k M : ℕ) (ρ : ℕ → ℕ) (v : ℕ → ℝ) (s : ℝ) : Prop :=
  ∀ j < k, ∀ n : ℤ, ¬ ((M : ℝ) * n - ρ j < s * v j ∧ s * v j < M * n + ρ j)

variable {k M : ℕ} {ρ : ℕ → ℕ} {X : ℕ × ℕ} {A : BoundMatrix} {v : ℕ → ℝ} {i j u w : ℕ}
  {a b Q : ℕ × ℕ} {c c' : Prop} {x y z : ℝ}

theorem FracBound.reduce (h : FracBound a c x y) : FracBound (reduce a) c x y := by
  obtain ⟨n, d⟩ := a
  obtain ⟨h1, h2, h3⟩ := h
  simp only at h1 h2 h3
  have hg : 0 < n.gcd d := Nat.gcd_pos_of_pos_right n h1
  obtain ⟨n', hn⟩ := Nat.gcd_dvd_left n d
  obtain ⟨d', hd⟩ := Nat.gcd_dvd_right n d
  have en : n / n.gcd d = n' := Nat.div_eq_of_eq_mul_right hg hn
  have ed : d / n.gcd d = d' := Nat.div_eq_of_eq_mul_right hg hd
  have hg' : (0 : ℝ) < n.gcd d := by exact_mod_cast hg
  have hn' : (n : ℝ) = n.gcd d * n' := by exact_mod_cast hn
  have hd' : (d : ℝ) = n.gcd d * d' := by exact_mod_cast hd
  rw [hn', hd'] at h2 h3
  simp only [FracBound, BoundMatrix.reduce, en, ed]
  refine ⟨?_, ?_, fun hc => ?_⟩
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, mul_zero] at hd
    omega
  · exact le_of_mul_le_mul_left (by linarith) hg'
  · exact lt_of_mul_lt_mul_left (by linarith [h3 hc]) hg'.le

theorem FracBound.min (ha : FracBound a c x y) (hb : FracBound b c x y) :
    FracBound (minFrac a b) c x y := by
  unfold minFrac
  split_ifs
  exacts [ha, hb]

/-- Two bounds and a strict bound between them can be multiplied. -/
theorem FracBound.mul_mul {x' y' : ℝ} (h1 : FracBound a c x x') (hx' : 0 < x') (hy' : 0 < y')
    (hQ : 0 < Q.2) (hlt : x' * Q.2 < Q.1 * y') (h2 : FracBound b c' y' y) (hx : 0 < x)
    (c'' : Prop) : FracBound (a.1 * Q.1 * b.1, a.2 * Q.2 * b.2) c'' x y := by
  obtain ⟨h1, h1', -⟩ := h1
  obtain ⟨h2, h2', -⟩ := h2
  have ha : (0 : ℝ) < a.2 := by exact_mod_cast h1
  have hb : (0 : ℝ) < b.2 := by exact_mod_cast h2
  have hq : (0 : ℝ) < Q.2 := by exact_mod_cast hQ
  have ha' : (0 : ℝ) < a.1 := by
    by_contra! h
    nlinarith [mul_pos hx ha]
  have hq' : (0 : ℝ) < Q.1 := by
    by_contra! h
    nlinarith [mul_pos hx' hq]
  have key : x * (a.2 * Q.2 * b.2) < a.1 * Q.1 * b.1 * y :=
    calc x * (a.2 * Q.2 * b.2) = x * a.2 * (Q.2 * b.2) := by ring
      _ ≤ a.1 * x' * (Q.2 * b.2) := by gcongr
      _ = a.1 * b.2 * (x' * Q.2) := by ring
      _ < a.1 * b.2 * (Q.1 * y') := by gcongr
      _ = a.1 * Q.1 * (y' * b.2) := by ring
      _ ≤ a.1 * Q.1 * (b.1 * y) := by gcongr
      _ = a.1 * Q.1 * b.1 * y := by ring
  refine ⟨Nat.mul_pos (Nat.mul_pos h1 hQ) h2, ?_, fun _ => ?_⟩ <;> push_cast <;> linarith

theorem entry_update {l m : ℕ} (hl : l < k) (hm : m < k) :
    (update k A i j Q).entry l m = minFrac (A.entry l m)
      (reduce ((A.entry l i).1 * Q.1 * (A.entry j m).1, (A.entry l i).2 * Q.2 * (A.entry j m).2)) := by
  have h : ∀ {α : Type} (f : ℕ → α) (d : α) {i : ℕ}, i < k → ((List.range k).map f).getD i d = f i :=
    fun f d i hi => by
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rw [entry, update, h _ _ hl, h _ _ hm]

theorem Within.update (hv : ∀ i < k, 0 < v i) (h : Within k A v) (hi : i < k) (hj : j < k)
    (hQ : 0 < Q.2) (hlt : v i * Q.2 < Q.1 * v j) : Within k (update k A i j Q) v := by
  intro l hl m hm
  rw [entry_update hl hm]
  exact (h l hl m hm).min ((h l hl i hi).mul_mul (hv i hi) (hv j hj) hQ hlt (h j hj m hm)
    (hv l hl) _).reduce

/-- If the search succeeds from the endpoint `(i, u)`, every vector within the bounds has a free value
`s ≥ u / vᵢ` with `s v₀ < X`. -/
theorem exists_free_of_chainSearch (hv : ∀ i < k, 0 < v i) (hM : 0 < M) (hρ : ∀ j < k, ρ j ≤ M)
    (hk : 0 < k) (hX : 0 < X.2) : ∀ {fuel : ℕ} {A : BoundMatrix} {i u : ℕ}, 0 < u → i < k → Within k A v →
      chainSearch k M ρ X fuel A i u = true →
      ∃ s, u / v i ≤ s ∧ s * v 0 * X.2 < X.1 ∧ Free k M ρ v s
  | 0, _, _, _, _, _, _, h => by simp [chainSearch] at h
  | fuel + 1, A, i, u, hu, hi, hA, h => by
    rw [chainSearch, Bool.and_eq_true, List.all_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hvi := hv i hi
    have hv0 := hv 0 hk
    have hu' : (0 : ℝ) < u := by exact_mod_cast hu
    have hX' : (0 : ℝ) < X.2 := by exact_mod_cast hX
    by_cases hf : Free k M ρ v (u / v i)
    · refine ⟨_, le_rfl, ?_, hf⟩
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hvi]
      split_ifs at h1 with h0
      · subst h0
        have h3 : (u : ℝ) * X.2 < X.1 := by exact_mod_cast of_decide_eq_true h1
        nlinarith
      · obtain ⟨h4, -, h5⟩ := hA 0 hk i hi
        have h3 : (u : ℝ) * (A.entry 0 i).1 * X.2 ≤ X.1 * (A.entry 0 i).2 := by
          exact_mod_cast of_decide_eq_true h1
        have h6 := h5 (Ne.symm h0)
        have h4' : (0 : ℝ) < (A.entry 0 i).2 := by exact_mod_cast h4
        refine lt_of_mul_lt_mul_right ?_ h4'.le
        have h7 : (u : ℝ) * X.2 * (v 0 * (A.entry 0 i).2) < u * X.2 * ((A.entry 0 i).1 * v i) :=
          mul_lt_mul_of_pos_left h6 (by positivity)
        have h8 := mul_le_mul_of_nonneg_right h3 hvi.le
        linarith
    · unfold Free at hf
      push Not at hf
      obtain ⟨j, hj, n, h3, h4⟩ := hf
      have hvj := hv j hj
      have hρj := hρ j hj
      rw [div_mul_eq_mul_div, lt_div_iff₀ hvi] at h3
      rw [div_mul_eq_mul_div, div_lt_iff₀ hvi] at h4
      -- the index of the interval is a natural number
      have hn : 0 ≤ n := by
        by_contra! hn
        have h5 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
        have h6 : (ρ j : ℝ) ≤ M := by exact_mod_cast hρj
        have h7 : (M : ℝ) * n + ρ j ≤ 0 := by
          nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
        nlinarith [mul_pos hu' hvj]
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      push_cast at h3 h4
      obtain ⟨b1, b2, -⟩ := hA j hj i hi
      obtain ⟨c1, c2, -⟩ := hA i hi j hj
      have b1' : (0 : ℝ) < (A.entry j i).2 := by exact_mod_cast b1
      have c1' : (0 : ℝ) < (A.entry i j).2 := by exact_mod_cast c1
      have hw : ((M * n + ρ j : ℕ) : ℝ) = M * n + ρ j := by push_cast; ring
      have hlow : ((M : ℝ) * n - ρ j) * (A.entry j i).2 < u * (A.entry j i).1 := by
        refine lt_of_mul_lt_mul_right (a := v i) ?_ hvi.le
        nlinarith
      have hrange : n < (u * (A.entry j i).1 / (A.entry j i).2 + ρ j) / M + 1 := by
        rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hM, ← tsub_le_iff_right, Nat.le_div_iff_mul_le b1]
        rcases le_total (n * M) (ρ j) with hle | hle
        · rw [Nat.sub_eq_zero_of_le hle]; simp
        · have : ((n * M - ρ j : ℕ) : ℝ) * (A.entry j i).2 < u * (A.entry j i).1 := by
            rw [Nat.cast_sub hle]; push_cast; linarith
          exact_mod_cast this.le
      have h5 := List.all_eq_true.mp (h2 j (List.mem_range.mpr hj)) n (List.mem_range.mpr hrange)
      rw [Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h5
      rcases h5 with (h5 | ⟨h5, h6⟩) | h5
      · -- the right end is excluded by the bounds
        exfalso
        have h6 : ((M : ℝ) * n + ρ j) * (A.entry i j).1 ≤ u * (A.entry i j).2 := by exact_mod_cast h5
        have h7 : (0 : ℝ) ≤ M * n + ρ j := by positivity
        have h8 := mul_le_mul_of_nonneg_left c2 h7
        have h9 := mul_lt_mul_of_pos_right h4 c1'
        have h10 := mul_le_mul_of_nonneg_right h6 hvj.le
        linarith
      · -- the left end is excluded by the bounds
        exfalso
        have h7 : ((M * n + ρ j - 2 * ρ j : ℕ) : ℝ) = M * n - ρ j := by
          rw [Nat.cast_sub h5.le]; push_cast; ring
        have h8 : (u : ℝ) * (A.entry j i).1 ≤ (M * n - ρ j) * (A.entry j i).2 := by
          rw [← h7]; exact_mod_cast h6
        linarith
      · have h6 : Within k (update k A j i (M * n + ρ j, u)) v :=
          hA.update hv hj hi hu (by push_cast; linarith)
        have hw0 : 0 < M * n + ρ j := by
          have : (0 : ℝ) < ((M * n + ρ j : ℕ) : ℝ) := by
            rw [hw]
            by_contra! hc
            nlinarith [mul_pos hu' hvj]
          exact_mod_cast this
        obtain ⟨s, h7, h8, h9⟩ := exists_free_of_chainSearch hv hM hρ hk hX hw0 hj (by
          split_ifs with hc
          · refine h6.update hv hi hj (Nat.sub_pos_of_lt hc) ?_
            have h7 : ((M * n + ρ j - 2 * ρ j : ℕ) : ℝ) = M * n - ρ j := by
              rw [Nat.cast_sub hc.le]; push_cast; ring
            simp only [h7]
            linarith
          · exact h6) h5
        refine ⟨s, le_trans ?_ h7, h8, h9⟩
        rw [hw, div_le_div_iff₀ hvi hvj]
        exact h4.le

end Paper3
