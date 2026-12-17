module

public import RankThree.PhaseCells

/-! Simultaneous phase correction to a prescribed precision. -/

public section
namespace RankThree

/-- The threshold D works for all ambient groups and moduli. -/
theorem fine_cells (K R : ℕ) (hK : 1 ≤ K) (hR : 100000 ≤ R) :
    ∃ D : ℕ, 1 ≤ D ∧
    ∀ {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Nonempty ι]
      {e : ℕ} [NeZero e], (∀ x : G, e • x = 0) →
    ∀ (S : Finset G), Fintype.card G ≤ K*S.card →
    ∀ (B : G → ZMod e) (u : ι → G) (v : ι → ZMod e),
    (∀ i j, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      a-b+u i=c-d+u j → ∃ z : ℤ, (D:ℤ)*|z| ≤ e ∧
        (z : ZMod e) = (B a - B b + v i) - (B c - B d + v j)) →
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ D ∧ ∃ χ : G →+ ZMod e, ∀ i,
      ∃ z : ℤ, (R : ℤ)*|z| ≤ 3*(e : ℤ) ∧ (z : ZMod e) = n • v i + χ (u i) := by
  obtain ⟨D, _, hD, h⟩ := phase_cells_at K R hK (by omega)
  exact ⟨D, hD, h⟩

end RankThree
