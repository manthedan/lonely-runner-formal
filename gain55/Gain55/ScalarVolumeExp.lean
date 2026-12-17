module

public import Gain55.ScalarVolumeDefs

@[expose] public section

/-!
Evaluation lemmas for the checker of `ScalarVolumeDefs`, and its bounds on the exponential.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

theorem svForce_eq {α : Type} (n : ℕ) (f : ℕ → α) : svForce n f = f n := by cases n <;> rfl

theorem svIf_eq {α : Type} (b : Bool) (s t : α) : svIf b s t = if b then s else t := by
  cases b <;> rfl

theorem svBle_eq (m n : ℕ) : Nat.ble m n = decide (m ≤ n) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]

theorem svMax_eq (a b : ℕ) : svMax a b = max a b := by
  rw [svMax, svIf_eq, svBle_eq, max_def]; simp

theorem svMin_eq (a b : ℕ) : svMin a b = min a b := by
  rw [svMin, svIf_eq, svBle_eq, min_def]; simp

/-! ### Rounding -/

theorem sv_div_le (a b : ℕ) : ((a/b : ℕ) : ℝ) ≤ a/b := Nat.cast_div_le

theorem sv_le_div (a b : ℕ) : (a:ℝ)/b ≤ ((a/b+1 : ℕ) : ℝ) := by
  rcases b.eq_zero_or_pos with rfl|hb
  · simp
  · rw [div_le_iff₀ (by exact_mod_cast hb)]
    exact_mod_cast (Nat.lt_succ_mul_div_succ' a hb).le
where
  Nat.lt_succ_mul_div_succ' (a : ℕ) {b : ℕ} (hb : 0 < b) : a < (a/b+1)*b := by
    rw [mul_comm]; exact Nat.lt_mul_div_succ a hb

theorem sv_le_sub (a b : ℕ) : (a:ℝ) - b ≤ ((a-b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]; exact_mod_cast Nat.sub_le_iff_le_add.mp le_rfl

/-! ### The exponential -/

private theorem shift_eq (c m q s : ℕ) :
    Nat.shiftRight (Nat.mul (Nat.pow c m) q) s = c^m*q/2^s := by
  rw [← Nat.shiftRight_eq_div_pow]; rfl

private theorem up_core (c m s : ℕ) {y : ℝ} (h : y ≤ (c:ℝ)^m/2^s) :
    10^9*y ≤ (Nat.succ (Nat.shiftRight (Nat.mul (Nat.pow c m) 1000000000) s) : ℕ) := by
  rw [shift_eq]
  refine le_trans ?_ (sv_le_div (c^m*1000000000) (2^s))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_comm, mul_div_right_comm]
  exact mul_le_mul h (by norm_num) (by norm_num) (by positivity)

private theorem lo_core (c m s : ℕ) {y : ℝ} (hy : 0 ≤ y) (h : (c:ℝ)^m/2^s ≤ y) :
    ((Nat.shiftRight (Nat.mul (Nat.pow c m) 1000000000) s : ℕ) : ℝ) ≤ 10^9*y := by
  rw [shift_eq]
  refine (sv_div_le (c^m*1000000000) (2^s)).trans ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_comm (10^9:ℝ), mul_div_right_comm]
  exact mul_le_mul h (by norm_num) (by norm_num) hy

private theorem pos_core (c m : ℕ) (h : 2^44 ≤ c) :
    0 < Nat.shiftRight (Nat.mul (Nat.pow c m) 1000000000) (44*m) := by
  have h₂ := Nat.pow_le_pow_left h m
  rw [← pow_mul] at h₂
  rw [shift_eq]
  exact Nat.div_pos (h₂.trans (Nat.le_mul_of_pos_right _ (by norm_num))) (Nat.two_pow_pos _)

private theorem exp_split (x : ℕ) :
    Real.exp (x/10^9) = Real.exp (x/1024000000000)^1024 := by
  rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring

/-- `svUp x` bounds Q exp(x/Q) from above. -/
theorem svUp_ge (x : ℕ) : 10^9*Real.exp (x/10^9) ≤ svUp x := by
  unfold svUp
  rw [svForce_eq, svIf_eq, svBle_eq]
  simp only [decide_eq_true_eq]
  split_ifs with h
  · set c : ℕ := Nat.succ (Nat.div (svPolyUp x) 6000000000000000000000000000000000000) with hc
    have hx : (x:ℝ)/1024000000000 ≤ 1 := by
      rw [div_le_one (by norm_num)]; exact_mod_cast h
    have h₁ := Real.exp_bound' (n := 4) (by positivity) hx (by norm_num)
    have h₂ : ((svPolyUp x : ℕ) : ℝ)/6000000000000000000000000000000000000 ≤ c := by
      have := sv_le_div (svPolyUp x) 6000000000000000000000000000000000000
      rw [hc]; exact_mod_cast this
    have h₃ : Real.exp (x/1024000000000) ≤ c/2^44 := by
      refine h₁.trans (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right h₂ (by positivity)))
      simp only [sum_range_succ, range_zero, sum_empty, svPolyUp, Nat.add_eq, Nat.mul_eq]
      push_cast
      norm_num [Nat.factorial]
      ring
    have h₄ : Real.exp (x/10^9) ≤ (c:ℝ)^1024/2^45056 := by
      rw [exp_split, show 45056 = 44*1024 by rfl, pow_mul, ← div_pow]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h₃ 1024
    generalize 1024 = m at h₄ ⊢
    exact up_core c m _ h₄
  · have h₁ := sv_le_div x 1000000000
    have h₂ : Real.exp (x/10^9) ≤ 3^(x/1000000000+1) := by
      calc Real.exp (x/10^9) ≤ Real.exp ((x/1000000000+1 : ℕ)*1) := by
            rw [mul_one]
            refine Real.exp_le_exp.mpr (le_trans (le_of_eq ?_) h₁)
            norm_num
        _ = Real.exp 1^(x/1000000000+1) := Real.exp_natCast_mul _ _
        _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    have e : Nat.mul 1000000000 (Nat.pow 3 (Nat.succ (Nat.div x 1000000000))) =
        1000000000*3^(x/1000000000+1) := rfl
    rw [e]
    push_cast
    norm_num at h₂ ⊢
    exact h₂

/-- `svLo x` bounds Q exp(x/Q) from below. -/
theorem svLo_le (x : ℕ) : (svLo x : ℝ) ≤ 10^9*Real.exp (x/10^9) := by
  unfold svLo
  rw [svForce_eq]
  set c : ℕ := Nat.div (svPolyLo x) 366210937500000000000000 with hc
  have h₁ := Real.sum_le_exp_of_nonneg (x := x/1024000000000) (by positivity) 4
  have h₂ : (c:ℝ) ≤ ((svPolyLo x : ℕ) : ℝ)/366210937500000000000000 := by
    have := sv_div_le (svPolyLo x) 366210937500000000000000
    rw [hc]; exact_mod_cast this
  have h₃ : c/2^44 ≤ Real.exp (x/1024000000000) := by
    refine le_trans (div_le_div_of_nonneg_right h₂ (by positivity)) (le_trans (le_of_eq ?_) h₁)
    simp only [sum_range_succ, range_zero, sum_empty, svPolyLo, Nat.add_eq, Nat.mul_eq]
    push_cast
    norm_num [Nat.factorial]
    ring
  have h₄ : (c:ℝ)^1024/2^45056 ≤ Real.exp (x/10^9) := by
    rw [exp_split, show 45056 = 44*1024 by rfl, pow_mul, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) h₃ 1024
  generalize 1024 = m at h₄ ⊢
  exact lo_core c m _ (Real.exp_pos _).le h₄

theorem svUp_pos (x : ℕ) : 0 < svUp x := by
  have h := svUp_ge x
  have : (0:ℝ) < 10^9*Real.exp (x/10^9) := by positivity
  exact_mod_cast this.trans_le h

theorem svLo_pos (x : ℕ) : 0 < svLo x := by
  unfold svLo
  rw [svForce_eq]
  set c : ℕ := Nat.div (svPolyLo x) 366210937500000000000000 with hc
  have h₁ : 2^44 ≤ c := by
    rw [hc]
    refine (Nat.le_div_iff_mul_le (by norm_num)).mpr ?_
    exact le_trans (by norm_num) (Nat.le_add_left _ _)
  rw [show 45056 = 44*1024 by rfl]
  generalize 1024 = m
  exact pos_core c m h₁

/-- A monotone form of `svUp_ge`. -/
theorem sv_exp_le {y : ℝ} {x : ℕ} (h : y ≤ x/10^9) : Real.exp y ≤ svUp x/10^9 := by
  rw [le_div_iff₀ (by positivity), mul_comm]
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity)).trans (svUp_ge x)

/-- A monotone form of `svLo_le`. -/
theorem sv_le_exp {y : ℝ} {x : ℕ} (h : x/10^9 ≤ y) : svLo x/10^9 ≤ Real.exp y := by
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (svLo_le x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h) (by positivity))

/-- Bounds on a logarithm from the two comparisons of exponentials. -/
theorem sv_log {n l w : ℕ} (hn : 0 < n) (h₁ : svUp l ≤ 1000000000*n)
    (h₂ : 1000000000*n ≤ svLo (l+w)) : (l:ℝ) ≤ 10^9*Real.log n ∧ 10^9*Real.log n ≤ l+w := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have a₁ : (svUp l : ℝ) ≤ 10^9*n := by exact_mod_cast h₁
  have a₂ : (10^9*n : ℝ) ≤ svLo (l+w) := by exact_mod_cast h₂
  have b₁ := (Real.le_log_iff_exp_le hn').mpr
    (le_of_mul_le_mul_left ((svUp_ge l).trans a₁) (by norm_num : (0:ℝ) < 10^9))
  have b₂ := (Real.log_le_iff_le_exp hn').mpr
    (le_of_mul_le_mul_left (a₂.trans (svLo_le (l+w))) (by norm_num : (0:ℝ) < 10^9))
  push_cast at b₂
  constructor
  · linarith
  · linarith

end LonelyRunner.Gain55
