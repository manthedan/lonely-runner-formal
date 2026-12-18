module

public import UniformCount.Induction
public import UniformCount.Linear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The last induction of the paper. Every extra mark now costs exactly
one block of length n and the surplus stays unchanged. -/

public section
namespace UniformCount
open Finset

theorem advance {m n : ℕ} {ε : ℝ} (hn : 0 < n) (hε : 0 < ε)
    (hm : 2 * 10^114 ≤ m+1) (ih : CountAt n m ε) : CountAt n (m+1) ε := by
  intro q hq hmq G _ _ ι π hi hs he r a hr
  have hlen : 2 * 10^114 * n ≤ r := by
    apply le_trans (Nat.mul_le_mul_right n hm)
    have h : (↑(m+1 : ℕ) : ℝ) * n ≤ r := by
      have : (0 : ℝ) ≤ (2 + ε) * n := by positivity
      linarith
    exact_mod_cast h
  obtain ⟨s, hc, hz⟩ := short_zero n r hn hlen (π ∘ a)
  refine delete_step he a s (card_pos.mp (hc.symm ▸ hn)) hz ?_
  intro b
  apply ih q hq (by omega) G ι π hi hs he _ b
  have hsr : s.card ≤ r := by simpa using s.card_le_univ
  rw [Nat.cast_sub hsr, hc]
  rw [Nat.cast_add, Nat.cast_one] at hr
  linarith

theorem uniform_powers
    (hl : ∀ m : ℕ, 2 ≤ m → m < 2 * 10^114 → ProjectionCase m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p k : ℕ, p.Prime → N ≤ p^k →
      ∀ m : ℕ, 1 ≤ m → CountAt (p^k) m ε := by
  obtain ⟨N, hN⟩ := finite_powers (2 * 10^114 - 1)
    (fun m hm hb => hl m hm (by omega)) ε hε
  refine ⟨N, ?_⟩
  intro p k hp hn m hm
  induction m, hm using Nat.le_induction with
  | base => exact hN p k hp hn 1 le_rfl (by decide)
  | succ m hm ih =>
    by_cases hb : 2 * 10^114 ≤ m + 1
    · exact advance (pow_pos hp.pos _) hε hb ih
    exact hN p k hp hn _ (by omega) (by omega)

end UniformCount
