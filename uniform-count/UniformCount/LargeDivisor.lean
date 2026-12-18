module

public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorization.Basic

public section
namespace UniformCount

/-- Above `D!`, some prime occurs with greater multiplicity than in `D!`.
Its full power in `n` must therefore exceed `D`. -/
theorem large_divisor (D : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p k c : ℕ, p.Prime ∧ D ≤ p^k ∧ 0 < c ∧ n = c * p^k := by
  refine ⟨D.factorial + 1, ?_⟩
  intro n hn
  have hlt : D.factorial < n := hn
  have hf := Nat.factorial_pos D
  obtain ⟨p, hk⟩ := Nat.exists_factorization_lt_of_lt hf.ne' hlt
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (n := n) <|
    Finsupp.mem_support_iff.mpr (lt_of_le_of_lt (Nat.zero_le _) hk).ne'
  refine ⟨p, n.factorization p, _, hp, ?_, Nat.ordCompl_pos p (hf.trans hlt).ne',
    (Nat.div_mul_cancel (Nat.ordProj_dvd n p)).symm⟩
  apply le_of_not_ge
  intro h
  exact hk.not_ge ((hp.pow_dvd_iff_le_factorization hf.ne').mp
    (Nat.dvd_factorial (Nat.pow_pos hp.pos) h))

end UniformCount
