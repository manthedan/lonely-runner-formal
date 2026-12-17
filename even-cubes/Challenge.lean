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

/-- Uniform positive-density form of the additive theorem. -/
theorem even_cube_density (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
        δ * (n : ℝ)^3 ≤ (cubes n A).card := by sorry

/-- Equality examples at every positive multiple of three. -/
theorem sharp (n : ℕ) (hn : 0 < n) (h3 : 3 ∣ n) :
    ∃ A : Finset ℕ, Symmetric n A ∧ 3 * A.card = 2 * n ∧ cubes n A = ∅ := by sorry

/-- A family of proper subgroups whose conjugates cover the whole group. -/
def NormalCover {G : Type*} [Group G] (C : Finset (Subgroup G)) : Prop :=
  (∀ H ∈ C, H ≠ ⊤) ∧ ∀ x : G, ∃ H ∈ C, ∃ g : G, g * x * g⁻¹ ∈ H

/-- The minimum is zero by convention when no cover exists. -/
noncomputable def gamma (G : Type*) [Group G] : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Subgroup G), NormalCover C ∧ C.card = k}

/-- Arbitrarily large even degrees have covering ratio at most 1/6 + ε. -/
theorem even_alternating_upper (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, Even n ∧ (gamma (alternatingGroup (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n := by sorry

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

/-- Two-sided ε formulation of the lower limit along even degrees. -/
theorem even_alternating_liminf (classification : PrimitiveFourCycleTypes) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      (1 / 6 - ε) * (n : ℝ) ≤ gamma (alternatingGroup (Fin n))) ∧
    (∀ ε : ℝ, 0 < ε → ∃ᶠ n : ℕ in atTop, Even n ∧
      (gamma (alternatingGroup (Fin n)) : ℝ) ≤ (1 / 6 + ε) * n) := by sorry

end EvenCubes
