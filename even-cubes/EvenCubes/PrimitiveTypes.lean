module

public import Mathlib

@[expose] public section
open Equiv
namespace EvenCubes

/-- Eberhard–Mellon, Lemma 3.2, four-cycle cases (6)–(10).
The partition includes fixed points. Since the four parts sum to n, the
gcd of the first three with n is exactly the gcd of all four. -/
def PrimitiveFourCycleTypes : Prop :=
  ∀ n : ℕ, 36 < n → ∀ H : Subgroup (Perm (Fin n)), H ≠ ⊤ →
    MulAction.IsPreprimitive H (Fin n) → ¬ alternatingGroup (Fin n) ≤ H →
    ∀ σ ∈ H, ∀ x y z w : ℕ, σ.partition.parts = {x, y, z, w} →
      Nat.Coprime (Nat.gcd (Nat.gcd x y) z) n →
      (IsPrimePow n ∧ n % 3 = 1 ∧
        σ.partition.parts = {1, (n-1)/3, (n-1)/3, (n-1)/3}) ∨
      (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ n = 2^(a+b) ∧
        σ.partition.parts = {1, 2^a-1, 2^b-1, (2^a-1)*(2^b-1)}) ∨
      (∃ d : ℕ, 0 < d ∧ n = 2^d ∧
        σ.partition.parts = {1, 1, 2^(d-1)-1, 2^(d-1)-1}) ∨
      (∃ m u v : ℕ, n = m^2 ∧ 0 < u ∧ u < m ∧ 0 < v ∧ v < m ∧
        [u, v, m-u, m-v].Pairwise Nat.Coprime ∧
        σ.partition.parts = {u*v, u*(m-v), (m-u)*v, (m-u)*(m-v)}) ∨
      (∃ q a b : ℕ, IsPrimePow q ∧ Odd q ∧ 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧
        n = (q^(a+b)-1)/(q-1) ∧
        let c := (q^a-1)*(q^b-1)/(2*(q-1))
        σ.partition.parts = {(q^a-1)/(q-1), (q^b-1)/(q-1), c, c})

end EvenCubes
