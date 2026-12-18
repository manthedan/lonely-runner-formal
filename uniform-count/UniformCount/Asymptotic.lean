module

public import UniformCount.Uniform
public import UniformCount.LargeDivisor
public import UniformCount.Transfer
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Pass from large prime powers to all large integers. The choice of a
large divisor is independent of both the kernel order and the target count. -/

public section
namespace UniformCount

theorem surplus_cutoff (C ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, C ≤ ε / 2 * (d : ℝ) := by
  obtain ⟨D, hD⟩ := exists_nat_gt (C / (ε / 2))
  refine ⟨D, fun d hd => ?_⟩
  rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < ε / 2)]
  exact hD.le.trans (Nat.cast_le.mpr hd)

/-- The predicate on m lets the same argument cover a single count,
a bounded range, or all counts simultaneously. -/
theorem lift_powers {ε : ℝ} (hε : 0 < ε) (P : ℕ → Prop)
    (h : ∃ N : ℕ, ∀ p k : ℕ, p.Prime → N ≤ p^k →
      ∀ m : ℕ, P m → CountAt (p^k) m (ε/2)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, P m → CountAt n m ε := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨D, hD⟩ := surplus_cutoff (2 * 10^114) ε hε
  obtain ⟨N, hN⟩ := large_divisor (max D M)
  refine ⟨N, ?_⟩
  intro n hn m hm
  obtain ⟨p, k, c, hp, hpk, hc, rfl⟩ := hN n hn
  exact count_transfer hc (pow_pos hp.pos _) hε (hD _ (le_of_max_le_left hpk))
    (hM p k hp (le_of_max_le_right hpk) m hm)

theorem one_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, CountAt n 1 ε := by
  obtain ⟨N, hN⟩ := first_power (ε/2) (by positivity)
  have h := lift_powers hε (· = 1) ⟨N, fun p k hp hk _ he => he.symm ▸ hN p k hp hk⟩
  exact h.imp fun _ ht n hn => ht n hn 1 rfl

theorem count_asymptotic
    (h : ∀ m : ℕ, 2 ≤ m → m < 2 * 10^114 → ProjectionCase m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → CountAt n m ε :=
  lift_powers hε (1 ≤ ·) (uniform_powers h (ε/2) (by positivity))

/-- Use the least integer strictly above the count threshold. The spare
half of the error term pays for rounding and the additive two. -/
theorem davenport_of_count {n q : ℕ} {ε : ℝ}
    (hn : 0 < n) (hq : 1 ≤ q) (hε : 0 < ε) (hN : 3 ≤ ε/2 * n)
    (h : CountAt n q (ε/2)) :
    (n : ℝ) * q + 2 * n - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ≤
        (n : ℝ) * q + 2*n - 2 + ε*n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have : NeZero (n*q) := ⟨(Nat.mul_pos hn hq).ne'⟩
  obtain ⟨ι, π, hi, hs, he⟩ := standard_exact n q hn hq
  let x := (q + 2 + ε/2) * n
  have hd : davenport (ZMod n × ZMod n × ZMod (n*q)) ≤ ⌊x⌋₊ + 1 := by
    apply davenport_le
    intro a
    apply Success.all (ι := ι)
    apply h q hq le_rfl _ ι π hi hs he _ a
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨real_lower n q hn hq, (Nat.cast_le.mpr hd).trans ?_⟩
  rw [Nat.cast_add, Nat.cast_one]
  have hx := Nat.floor_le (show 0 ≤ x by unfold x; positivity)
  unfold x at *
  linarith

theorem uniform_davenport
    (h : ∀ m : ℕ, 2 ≤ m → m < 2 * 10^114 → ProjectionCase m)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 1 ≤ q →
      (n : ℝ) * q + 2 * n - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ≤
        (n : ℝ) * q + 2*n - 2 + ε*n := by
  obtain ⟨N, hN⟩ := count_asymptotic h (ε/2) (by positivity)
  obtain ⟨M, hM⟩ := surplus_cutoff 3 ε hε
  refine ⟨max N M + 1, ?_⟩
  intro n hn q hq
  exact davenport_of_count (by omega) hq hε (hM n (by omega)) (hN n (by omega) q hq)

end UniformCount
