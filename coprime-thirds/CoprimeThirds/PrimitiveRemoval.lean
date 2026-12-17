module

public import Mathlib

@[expose] public section

namespace CoprimeThirds
open Finset

/-- Symmetric nonzero representatives used in the graph transfer. -/
def PositiveSymmetric (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, 0 < x ∧ x < n ∧ n - x ∈ A

def testedPairs (m d : ℕ) (Y : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Y ×ˢ Y).filter fun (v, w) => (v + w) % m ∈ Y ∧ Nat.Coprime (Nat.gcd v w) d

theorem mem_testedPairs {m d v w : ℕ} {Y : Finset ℕ} : (v, w) ∈ testedPairs m d Y ↔
    (v ∈ Y ∧ w ∈ Y) ∧ (v + w) % m ∈ Y ∧ Nat.Coprime (Nat.gcd v w) d := by
  simp only [testedPairs, mem_filter, mem_product]

/-- The instance of uniform primitive removal needed here. `d` specifies
the tested primes by its prime divisors. A triple surviving the deletion
must have a common prime divisor through the cutoff. -/
def UniformRemoval : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ m d : ℕ, 0 < m → d ∣ m → ∀ Y : Finset ℕ, PositiveSymmetric m Y →
      (#(testedPairs m d Y) : ℝ) < η * (m : ℝ)^2 →
      ∃ D : Fin 3 → Finset ℕ, (∀ i, ((D i).card : ℝ) ≤ ε * m) ∧
        ∀ v ∈ Y \ D 0, ∀ w ∈ Y \ D 1, (v+w) % m ∈ Y \ D 2 →
          ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∣ d ∧ p ∣ v ∧ p ∣ w

end CoprimeThirds
