module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Lattice.Nat

/-! The Davenport constant in rank three. -/

@[expose] public section
namespace RankThree

/-- Select a nonempty set of positions, counting equal entries separately. -/
def HasNonemptyZeroSum {G : Type} [AddCommMonoid G] {r : ℕ} (a : Fin r → G) : Prop :=
  ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = 0

/-- Least forcing length. The infimum of the empty set in ℕ is zero. -/
noncomputable def davenport (G : Type) [AddCommGroup G] : ℕ :=
  sInf {r : ℕ | ∀ a : Fin r → G, HasNonemptyZeroSum a}

theorem davenport_lower (p q : ℕ) (hp : p.Prime) (hq : 1 ≤ q) :
    p * q + 2 * p - 2 ≤ davenport (ZMod p × ZMod p × ZMod (p * q)) := by
  sorry

theorem davenport_rank_three :
    ∃ Q : ℕ, ∀ p : ℕ, p.Prime → ∀ q : ℕ, Q ≤ q →
      davenport (ZMod p × ZMod p × ZMod (p * q)) = p * q + 2 * p - 2 := by
  sorry

end RankThree
