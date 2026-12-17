module

public import RankThree.Conclusion

/-! The two unconditional statements of the challenge. -/
public section
namespace RankThree

theorem davenport_lower (p q : ℕ) (hp : p.Prime) (hq : 1 ≤ q) :
    p * q + 2 * p - 2 ≤ davenport (ZMod p × ZMod p × ZMod (p * q)) :=
  lower_bound p q hp hq

theorem davenport_rank_three :
    ∃ Q : ℕ, ∀ p : ℕ, p.Prime → ∀ q : ℕ, Q ≤ q →
      davenport (ZMod p × ZMod p × ZMod (p * q)) = p * q + 2 * p - 2 :=
  uniform_equality

end RankThree
