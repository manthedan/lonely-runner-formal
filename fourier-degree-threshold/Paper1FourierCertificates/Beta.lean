module

public import Paper1FourierCertificates.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # The pinning recurrence for the Beta moments (Lemma 2.1, equation (2.4)) -/

@[expose] public section

namespace Paper1

theorem gamma_zero (m : ℕ) : gamma m 0 = 1 := by simp [gamma]

/-- Equation (2.4): `(m - s) γ_s + s γ_{s-1} = 0` for `1 ≤ s ≤ m - 1`, exactly in `ℚ`. -/
theorem gamma_recurrence {m s : ℕ} (h₁ : 1 ≤ s) (h₂ : s ≤ m - 1) :
    ((m : ℚ) - s) * gamma m s + s * gamma m (s - 1) = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h₂ ⊢
  have h := Nat.choose_succ_right_eq k t
  have hc : ((k.choose (t + 1) : ℕ) : ℚ) * (t + 1) = k.choose t * (k - t) := by
    rw [← Nat.cast_sub (by omega : t ≤ k)]; exact_mod_cast h
  have ha : ((k.choose (t + 1) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h₂).ne'
  have hb : ((k.choose t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
  simp only [gamma, Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp
  linear_combination (-1) ^ t * hc

/-- The recurrence with `b₀ = 1` pins the moments: `γ_{m,·}` is its only solution. -/
theorem gamma_unique {m : ℕ} (b : ℕ → ℚ) (h₀ : b 0 = 1)
    (h : ∀ s, 1 ≤ s → s ≤ m - 1 → ((m : ℚ) - s) * b s + s * b (s - 1) = 0) :
    ∀ s ≤ m - 1, b s = gamma m s := by
  intro s
  induction s with
  | zero => intro _; rw [h₀, gamma_zero]
  | succ t ih =>
    intro ht
    have h1 := h (t + 1) (by omega) ht
    have h2 := gamma_recurrence (m := m) (by omega : 1 ≤ t + 1) ht
    rw [Nat.add_sub_cancel] at h1 h2
    rw [ih (by omega)] at h1
    have hm : (m : ℚ) - ((t + 1 : ℕ) : ℚ) ≠ 0 := by
      have : ((t + 1 : ℕ) : ℚ) < m := by exact_mod_cast (by omega : t + 1 < m)
      linarith
    exact mul_left_cancel₀ hm (by linarith)

/-- `(γ_{7,0}, …, γ_{7,4}) = (1, -1/6, 1/15, -1/20, 1/15)`. -/
theorem gamma_seven (s : Fin 5) :
    gamma 7 s = (![1, -1 / 6, 1 / 15, -1 / 20, 1 / 15] : Fin 5 → ℚ) s := by
  fin_cases s <;> norm_num [gamma, Nat.choose]

/-- `(γ_{5,0}, …, γ_{5,3}) = (1, -1/4, 1/6, -1/4)`. -/
theorem gamma_five (s : Fin 4) : gamma 5 s = (![1, -1 / 4, 1 / 6, -1 / 4] : Fin 4 → ℚ) s := by
  fin_cases s <;> norm_num [gamma, Nat.choose]

end Paper1
