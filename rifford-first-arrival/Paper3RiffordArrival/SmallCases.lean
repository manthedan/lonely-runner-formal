module

public import Paper3RiffordArrival.Trains
public import Paper3RiffordArrival.Chain
public import Mathlib.Data.Fin.VecNotation
import Paper3RiffordArrival.Arrival
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# One, two and three speeds

`S₁ = 1/2`, `S₂ = 2/3` and `S₃ = 3/4`. The lower bounds come from the families `(n, 2n + 1)` and
`(n, 2n, 3n + 1)` of the manuscript, in the second case for `n ≥ 4`. For the upper bounds the trains of
the faster runners cannot cover `[1, k)`. Hence `τ(v) < k / (k + 1)` for every `v` with `k = 2, 3`, and the
supremum is not attained.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Set

section Reduction

variable {k : ℕ} [NeZero k]

/-- The vector may be divided by the slowest speed. -/
theorem exists_normalized {v : Fin k → ℝ} (hv : IsSpeeds v) :
    ∃ w : Fin k → ℝ, IsSpeeds w ∧ w 0 = 1 ∧ tau w = tau v := by
  have h0 := inv_pos.mpr hv.1
  refine ⟨fun i => (v 0)⁻¹ * v i, ⟨mul_pos h0 hv.1, fun i j hij => ?_⟩,
    inv_mul_cancel₀ hv.1.ne', ?_⟩
  · exact mul_lt_mul_of_pos_left (hv.2 hij) h0
  · rw [tau, tau, arrivals_const_mul h0]

/-- If `τ(v)` is not less than `X / (k + 1)`, `X ≤ k`, the trains of `v₂, …, v_k` cover `[1, X)`. -/
theorem covered_of_not_lt {v : Fin k → ℝ} (hv : IsSpeeds v) (h0 : v 0 = 1) {X : ℝ} (hX : X ≤ k)
    (h : ¬ tau v < ((X / (k + 1) : ℝ) : EReal)) {s : ℝ} (h1 : 1 ≤ s) (h2 : s < X) :
    ∃ i, i ≠ 0 ∧ s ∈ train (k + 1) (1 / v i) 0 := by
  by_contra! hc
  exact h (tau_lt_of_uncovered hv h0 hX h1 h2 hc)

end Reduction

/-- Membership in the train of `v`, without division. -/
theorem mem_train_inv {D : ℕ} {v s : ℝ} (hv : 0 < v) :
    s ∈ train D (1 / v) 0 ↔ ∃ j : ℤ, (D : ℝ) * j - 1 < s * v ∧ s * v < D * j + 1 := by
  refine exists_congr fun j => ?_
  rw [zero_add, zero_add, one_div_mul_eq_div, one_div_mul_eq_div, div_lt_iff₀ hv, lt_div_iff₀ hv]

/-! ### One speed -/

/-- One runner is good for the first time after half a lap. -/
theorem isLeast_one {v : Fin 1 → ℝ} (hv : 0 < v 0) : IsLeast (arrivals v) (1 / 2) := by
  have hv' : ∀ i, 0 < v i := fun i => by rwa [Subsingleton.elim i 0]
  constructor
  · rw [mem_arrivals_iff hv']
    refine ⟨by positivity, fun i => ?_⟩
    rw [Subsingleton.elim i 0, mem_train_inv hv]
    rintro ⟨j, h1, h2⟩
    have e : (((1 : ℕ) : ℝ) + 1) * (1 / 2 / v 0) * v 0 = 1 := by field_simp; norm_num
    rw [e] at h1 h2
    have h3 : 2 * j - 1 < 1 := by exact_mod_cast h1
    have h4 : 1 < 2 * j + 1 := by exact_mod_cast h2
    omega
  · intro x hx
    have := le_of_mem_arrivals hv hx
    norm_num at this
    linarith

theorem tau_one {v : Fin 1 → ℝ} (hv : 0 < v 0) : tau v = ((1 / 2 : ℝ) : EReal) :=
  tau_eq_of_isLeast (isLeast_one hv)

/-- **`S₁ = 1/2`**, attained by every speed. -/
theorem S_one : S 1 = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun v hv => (tau_one hv.1).le) ?_
  have hv : IsSpeeds (fun _ : Fin 1 => (1 : ℝ)) := ⟨one_pos, Subsingleton.strictMono _⟩
  exact (tau_one hv.1).symm.le.trans (tau_le_S hv)

theorem SInt_one : SInt 1 = ((1 / 2 : ℝ) : EReal) := by
  refine le_antisymm ((SInt_le_S 1).trans S_one.le) ?_
  have hv : IsSpeeds (fun i : Fin 1 => (((fun _ => 1 : Fin 1 → ℕ) i : ℕ) : ℝ)) :=
    ⟨by simp, Subsingleton.strictMono _⟩
  exact (tau_one hv.1).symm.le.trans (tau_le_SInt hv)

/-! ### Two speeds -/

theorem affineSpeeds2 : AffineSpeeds ![1, 2] ![0, 1] := by decide +kernel

theorem isChain2 : List.IsChain (AffineJump 3 ![1, 2] ![0, 1]) ((0, 1) :: [(1, 4)]) := by
  decide +kernel

theorem endGood2 : EndGood 3 (fam ![1, 2] ![0, 1] 1) (1, 4) ![0, 1] := by decide +kernel

theorem endGood2' : EndGood 3 ![1, 2] (1, 4) ![0, 1] := by decide +kernel

/-- The exact first arrival of `(n, 2n + 1)`. -/
theorem isLeast_fam2 {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (arrivals fun i => (fam ![1, 2] ![0, 1] n i : ℝ)) (4 * n / (3 * (2 * n + 1))) := by
  have h := isLeast_fam affineSpeeds2 isChain2 rfl (by decide) endGood2 endGood2' hn
  have e : (4 * n / (3 * (2 * n + 1)) : ℝ) = (4 : ℕ) / ((2 : ℕ) + 1) *
      (((0 : ℕ) + (1 : ℕ) * n) / ((1 : ℕ) + (2 : ℕ) * n)) := by
    push_cast
    field_simp
    ring
  rw [e]
  exact h

theorem two_le_SInt : ((2 / 3 : ℝ) : EReal) ≤ SInt 2 := by
  have h := le_SInt_of_fam affineSpeeds2 isChain2 rfl (by decide) endGood2 endGood2'
  have e : (2 / 3 : ℝ) = (4 : ℕ) / ((2 : ℕ) + 1) * ((1 : ℕ) / (2 : ℕ)) := by norm_num
  rw [e]
  exact h

/-- One train of a speed `a > 1` does not cover `[1, 2)` for `D = 3`. -/
theorem not_cover_two {a : ℝ} (ha : 1 < a) (h : ∀ s, 1 ≤ s → s < 2 → s ∈ train 3 (1 / a) 0) :
    False := by
  have ha0 : 0 < a := by linarith
  simp only [mem_train_inv ha0] at h
  push_cast at h
  obtain ⟨j, h1, h2⟩ := h 1 le_rfl one_lt_two
  rw [one_mul] at h1 h2
  have hj : (0 : ℝ) < j := by linarith
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 0 < j by exact_mod_cast hj)
  rcases le_or_gt (2 * a) (3 * j + 1) with h3 | h3
  · linarith
  · obtain ⟨i, h4, h5⟩ := h ((3 * j + 1) / a) (by rw [le_div_iff₀ ha0]; linarith)
      (by rwa [div_lt_iff₀ ha0])
    rw [div_mul_cancel₀ _ ha0.ne'] at h4 h5
    have h6 : ((3 * i - 1 : ℤ) : ℝ) < ((3 * j + 1 : ℤ) : ℝ) := by push_cast; exact h4
    have h7 : ((3 * j + 1 : ℤ) : ℝ) < ((3 * i + 1 : ℤ) : ℝ) := by push_cast; exact h5
    rw [Int.cast_lt] at h6 h7
    omega

/-- For two speeds `τ(v) < 2/3`. -/
theorem tau_two_lt {v : Fin 2 → ℝ} (hv : IsSpeeds v) : tau v < ((2 / 3 : ℝ) : EReal) := by
  obtain ⟨w, hw, h0, e⟩ := exists_normalized hv
  rw [← e]
  by_contra hc
  have h1 : 1 < w 1 := h0 ▸ hw.2 (by decide : (0 : Fin 2) < 1)
  refine not_cover_two h1 fun s hs hs' => ?_
  obtain ⟨i, hi, hs⟩ := covered_of_not_lt (X := 2) hw h0 (by norm_num)
    (by rwa [show (2 / ((2 : ℕ) + 1) : ℝ) = 2 / 3 by norm_num]) hs hs'
  fin_cases i
  · exact absurd rfl hi
  · exact hs

/-- **`S₂ = 2/3`.** By `tau_two_lt` the supremum is not attained. -/
theorem S_two : S 2 = ((2 / 3 : ℝ) : EReal) :=
  le_antisymm (iSup₂_le fun _ hv => (tau_two_lt hv).le) (two_le_SInt.trans (SInt_le_S 2))

theorem SInt_two : SInt 2 = ((2 / 3 : ℝ) : EReal) :=
  le_antisymm ((SInt_le_S 2).trans S_two.le) two_le_SInt

/-! ### Three speeds -/

theorem affineSpeeds3 : AffineSpeeds ![1, 2, 3] ![3, 6, 10] := by decide +kernel

theorem isChain3 : List.IsChain (AffineJump 4 ![1, 2, 3] ![3, 6, 10])
    ((0, 1) :: [(2, 5), (1, 5), (2, 9)]) := by
  decide +kernel

theorem endGood3 : EndGood 4 (fam ![1, 2, 3] ![3, 6, 10] 1) (2, 9) ![0, 1, 2] := by decide +kernel

theorem endGood3' : EndGood 4 ![1, 2, 3] (2, 9) ![0, 1, 2] := by decide +kernel

/-- The exact first arrival of `(m, 2m, 3m + 1)` for `m = n + 3 ≥ 4`. -/
theorem isLeast_fam3 {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (arrivals fun i => (fam ![1, 2, 3] ![3, 6, 10] n i : ℝ))
      (9 * (n + 3) / (4 * (3 * (n + 3) + 1))) := by
  have h := isLeast_fam affineSpeeds3 isChain3 rfl (by decide) endGood3 endGood3' hn
  have e : (9 * (n + 3) / (4 * (3 * (n + 3) + 1)) : ℝ) = (9 : ℕ) / ((3 : ℕ) + 1) *
      (((3 : ℕ) + (1 : ℕ) * n) / ((10 : ℕ) + (3 : ℕ) * n)) := by
    push_cast
    rw [div_mul_div_comm]
    congr 1 <;> ring
  rw [e]
  exact h

theorem three_le_SInt : ((3 / 4 : ℝ) : EReal) ≤ SInt 3 := by
  have h := le_SInt_of_fam affineSpeeds3 isChain3 rfl (by decide) endGood3 endGood3'
  have e : (3 / 4 : ℝ) = (9 : ℕ) / ((3 : ℕ) + 1) * ((1 : ℕ) / (3 : ℕ)) := by norm_num
  rw [e]
  exact h

/-- The trains of two speeds `1 < a < b` do not cover `[1, 3)` for `D = 4`. A gap of the slower train is
too long for one interval of the faster one. So `[1, 3)` meets one interval of the slower train, and at
most one interval of the faster train on each side of it. -/
theorem not_cover_three {a b : ℝ} (ha : 1 < a) (hab : a < b)
    (h : ∀ s, 1 ≤ s → s < 3 → s ∈ train 4 (1 / a) 0 ∨ s ∈ train 4 (1 / b) 0) : False := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  -- an interval of the slower train meets `[1, 3)`
  obtain ⟨s, hs1, hs3, hs⟩ : ∃ s, 1 ≤ s ∧ s < 3 ∧ s ∈ train 4 (1 / a) 0 := by
    by_contra! hc
    have h1 := length_le_of_subset_train (D := 4) (by norm_num) (one_div_pos.mpr hb0)
      fun s (hs : s ∈ Ioo (1 : ℝ) 3) => (h s hs.1.le hs.2).resolve_left (hc s hs.1.le hs.2)
    have h2 : 1 / b < 1 := by rw [div_lt_one hb0]; linarith
    linarith
  simp only [mem_train_inv ha0, mem_train_inv hb0] at h hs
  push_cast at h hs
  obtain ⟨j, h1, h2⟩ := hs
  have hj : 1 ≤ j := by
    have : (0 : ℝ) < j := by nlinarith
    exact_mod_cast this
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h3 : (4 * j - 1) / a < s := by rwa [div_lt_iff₀ ha0]
  have h4 : s < (4 * j + 1) / a := by rwa [lt_div_iff₀ ha0]
  -- an end `u / a` of an interval of the slower train is not in the slower train
  have key : ∀ (u : ℤ), (u % 4 = 1 ∨ u % 4 = 3) → ∀ c : ℝ, 0 < c →
      ¬ ∃ i : ℤ, 4 * (i : ℝ) - 1 < u / c * c ∧ u / c * c < 4 * i + 1 := by
    rintro u hu c hc ⟨i, h5, h6⟩
    rw [div_mul_cancel₀ _ hc.ne'] at h5 h6
    have h7 : 4 * i - 1 < u := by exact_mod_cast h5
    have h8 : u < 4 * i + 1 := by exact_mod_cast h6
    omega
  -- the left side
  have left : (4 * j - 1 : ℝ) < a ∨ ∃ i : ℤ, 1 ≤ i ∧ (4 * i - 1 : ℝ) < b ∧
      (4 * j - 1) * b < (4 * i + 1) * a := by
    refine or_iff_not_imp_left.mpr fun hl => ?_
    rw [not_lt] at hl
    obtain ⟨i, h5, h6⟩ := (h ((4 * j - 1) / a) (by rwa [le_div_iff₀ ha0, one_mul])
      (h3.trans hs3)).resolve_left
        (by have := key (4 * j - 1) (by omega) a ha0; push_cast at this; exact this)
    have h7 : (4 * j - 1) * b < (4 * i + 1) * a := by
      rwa [div_mul_eq_mul_div, div_lt_iff₀ ha0] at h6
    have h7' : (4 * i - 1) * a < (4 * j - 1) * b := by
      rwa [div_mul_eq_mul_div, lt_div_iff₀ ha0] at h5
    have hi : 1 ≤ i := by
      have : (0 : ℝ) < i := by nlinarith
      exact_mod_cast this
    refine ⟨i, hi, ?_, h7⟩
    by_contra! hb
    have h8 : (4 * i - 1) / b < (4 * j - 1) / a := by rwa [div_lt_div_iff₀ hb0 ha0]
    obtain ⟨l, h9, h10⟩ := (h ((4 * i - 1) / b) (by rwa [le_div_iff₀ hb0, one_mul])
      (h8.trans (h3.trans hs3))).resolve_right
        (by have := key (4 * i - 1) (by omega) b hb0; push_cast at this; exact this)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hb0] at h9
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb0] at h10
    have h11 : (l : ℝ) < j := by
      have : (4 * l - 1) * b < (4 * j - 1) * b := h9.trans h7'
      linarith [lt_of_mul_lt_mul_right this hb0.le]
    have h12 : (l : ℝ) ≤ j - 1 := by exact_mod_cast Int.le_sub_one_of_lt (by exact_mod_cast h11)
    nlinarith
  -- the right side
  have right : 3 * a ≤ 4 * j + 1 ∨ ∃ i : ℤ, 1 ≤ i ∧ 3 * b ≤ 4 * i + 1 ∧
      (4 * i - 1) * a < (4 * j + 1) * b := by
    refine or_iff_not_imp_left.mpr fun hr => ?_
    rw [not_le] at hr
    obtain ⟨i, h5, h6⟩ := (h ((4 * j + 1) / a) (hs1.trans h4.le)
      (by rwa [div_lt_iff₀ ha0])).resolve_left
        (by have := key (4 * j + 1) (by omega) a ha0; push_cast at this; exact this)
    have h7 : (4 * i - 1) * a < (4 * j + 1) * b := by
      rwa [div_mul_eq_mul_div, lt_div_iff₀ ha0] at h5
    have h7' : (4 * j + 1) * b < (4 * i + 1) * a := by
      rwa [div_mul_eq_mul_div, div_lt_iff₀ ha0] at h6
    have hi : 1 ≤ i := by
      have : (0 : ℝ) < i := by nlinarith
      exact_mod_cast this
    refine ⟨i, hi, ?_, h7⟩
    by_contra! hb
    have h8 : (4 * j + 1) / a < (4 * i + 1) / b := by rwa [div_lt_div_iff₀ ha0 hb0]
    obtain ⟨l, h9, h10⟩ := (h ((4 * i + 1) / b) (hs1.trans (h4.trans h8).le)
      (by rwa [div_lt_iff₀ hb0])).resolve_right
        (by have := key (4 * i + 1) (by omega) b hb0; push_cast at this; exact this)
    rw [div_mul_eq_mul_div, lt_div_iff₀ hb0] at h9
    rw [div_mul_eq_mul_div, div_lt_iff₀ hb0] at h10
    have h11 : (j : ℝ) < l := by
      have : (4 * j + 1) * b < (4 * l + 1) * b := h7'.trans h10
      linarith [lt_of_mul_lt_mul_right this hb0.le]
    have h12 : (j : ℝ) + 1 ≤ l := by exact_mod_cast Int.add_one_le_of_lt (by exact_mod_cast h11)
    nlinarith
  rcases left with hl | ⟨i, hi, hl, hl'⟩ <;> rcases right with hr | ⟨i', hi', hr, hr'⟩
  · linarith
  · have hi'' : (1 : ℝ) ≤ i' := by exact_mod_cast hi'
    have h5 : (4 * i' - 1) * (4 * j - 1) < (4 * i' - 1) * a := by
      apply mul_lt_mul_of_pos_left hl; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hi'') (sub_nonneg.mpr hj')]
  · have hi'' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have h5 : (4 * j - 1) * (4 * i - 1) < (4 * j - 1) * b := by
      apply mul_lt_mul_of_pos_left hl; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hi'') (sub_nonneg.mpr hj')]
  · have h5 : 3 * (4 * i - 1) < 4 * i' + 1 := by
      have : 3 * (4 * i - 1 : ℝ) < 4 * i' + 1 := by linarith
      exact_mod_cast this
    have h6 : 3 * i ≤ i' := by omega
    have h7 : (4 * i' - 1 : ℝ) * (4 * j - 1) < (4 * i + 1) * (4 * j + 1) := by
      have h8 : (0 : ℝ) < 4 * i' - 1 := by
        have : (1 : ℝ) ≤ i' := by exact_mod_cast hi'
        linarith
      have h9 : (0 : ℝ) < 4 * i + 1 := by
        have : (1 : ℝ) ≤ i := by exact_mod_cast hi
        linarith
      have h10 := mul_lt_mul_of_pos_left hl' h8
      have h11 := mul_lt_mul_of_pos_left hr' h9
      exact lt_of_mul_lt_mul_right (a := b) (by linarith) hb0.le
    have h12 : (4 * i' - 1) * (4 * j - 1) < (4 * i + 1) * (4 * j + 1) := by exact_mod_cast h7
    nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj),
      mul_nonneg (sub_nonneg.mpr h6) (sub_nonneg.mpr hj)]

/-- For three speeds `τ(v) < 3/4`. -/
theorem tau_three_lt {v : Fin 3 → ℝ} (hv : IsSpeeds v) : tau v < ((3 / 4 : ℝ) : EReal) := by
  obtain ⟨w, hw, h0, e⟩ := exists_normalized hv
  rw [← e]
  by_contra hc
  have h1 : 1 < w 1 := h0 ▸ hw.2 (by decide : (0 : Fin 3) < 1)
  refine not_cover_three h1 (hw.2 (by decide : (1 : Fin 3) < 2)) fun s hs hs' => ?_
  obtain ⟨i, hi, hs⟩ := covered_of_not_lt (X := 3) hw h0 (by norm_num)
    (by rwa [show (3 / ((3 : ℕ) + 1) : ℝ) = 3 / 4 by norm_num]) hs hs'
  fin_cases i
  · exact absurd rfl hi
  · exact Or.inl hs
  · exact Or.inr hs

/-- **`S₃ = 3/4`.** By `tau_three_lt` the supremum is not attained. -/
theorem S_three : S 3 = ((3 / 4 : ℝ) : EReal) :=
  le_antisymm (iSup₂_le fun _ hv => (tau_three_lt hv).le) (three_le_SInt.trans (SInt_le_S 3))

theorem SInt_three : SInt 3 = ((3 / 4 : ℝ) : EReal) :=
  le_antisymm ((SInt_le_S 3).trans S_three.le) three_le_SInt

end Paper3
