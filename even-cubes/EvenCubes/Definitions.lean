module

public import Mathlib

open Filter Equiv

@[expose] public section

namespace EvenCubes

/-- Positive representatives strictly below n, closed under reflection. -/
def Symmetric (n : ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, 0 < x ∧ x < n ∧ n - x ∈ A

/-- Ordered triples, with repetitions allowed. All sums are in ℕ. -/
def cubes (n : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A).filter fun (x, y, z) =>
    x + y ∈ A ∧ x + z ∈ A ∧ y + z ∈ A ∧ x + y + z ∈ A ∧
    Nat.Coprime (Nat.gcd (Nat.gcd x y) z) n

/-- A family of proper subgroups whose conjugates cover the whole group. -/
def NormalCover {G : Type*} [Group G] (C : Finset (Subgroup G)) : Prop :=
  (∀ H ∈ C, H ≠ ⊤) ∧ ∀ x : G, ∃ H ∈ C, ∃ g : G, g * x * g⁻¹ ∈ H

/-- The minimum is zero by convention when no cover exists. -/
noncomputable def gamma (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Subgroup G), NormalCover C ∧ C.card = k}

end EvenCubes
