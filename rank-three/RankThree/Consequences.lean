module

public import RankThree.Assembly
public import RankThree.PeriodPower
public import RankThree.PrimePower

/-! Cases where the p-primary part already supplies a long enough period. -/

public section
namespace RankThree
open Module

theorem high_of_power {p q k : ℕ} [Fact p.Prime] (hq : 1 ≤ q) (hk : p^k ∣ q)
    (hlarge : 90 ≤ p^k) : HighCancellation p q := by
  intro ι W _ T hT y _ f c hc d _ F hF hdeg
  apply power_cancel W (by simp [Space, finrank_prod]) hq k hk T y f c
    (fun J hj hz => (hc J hj hz).2) d F hF hdeg
  rw [pow_succ]
  exact (show d < T.card by omega).trans_le (hT.trans (Nat.mul_le_mul_right _ hlarge))

theorem davenport_large_primary (p q k : ℕ) (hp : p.Prime)
    (hq : 200*weightLimit < q) (hk : p^k ∣ q) (hlarge : 90 ≤ p^k) :
    davenport (ZMod p × ZMod p × ZMod (p*q)) = p*q + 2*p - 2 := by
  have := Fact.mk hp
  exact equality_of_cancellation hq (high_of_power (by omega) hk hlarge)

theorem rank_three_of_high_cancellation
    (h : ∃ Q : ℕ, ∀ p : ℕ, ∀ [Fact p.Prime], ∀ q : ℕ, Q ≤ q → HighCancellation p q) :
    ∃ Q : ℕ, ∀ p : ℕ, p.Prime → ∀ q : ℕ, Q ≤ q →
      davenport (ZMod p × ZMod p × ZMod (p*q)) = p*q + 2*p - 2 := by
  obtain ⟨Q, hQ⟩ := h
  refine ⟨max Q (200*weightLimit+1), fun p hp q hq => ?_⟩
  have := Fact.mk hp
  exact equality_of_cancellation (by omega) (hQ p q (by omega))

end RankThree
