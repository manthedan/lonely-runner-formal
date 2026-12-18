module

public import UniformCount.Lower
public import UniformCount.BooleanBinomial

/-! The three cyclic zero indicators have a common coefficient field when all
moduli are powers of one prime. Their degrees add to the length of the
zero-sum-free basis tuple. -/

public section
namespace UniformCount
open Finset

/-- Cancellation on the Boolean cube forces a nonempty zero sum whenever
the number of positions exceeds the degree of the zero indicator. -/
theorem power_zero {p n e r : ℕ} (hp : p.Prime) (k j : ℕ) (hn : n = p^k) (he : e = p^j)
    (a : Fin r → ZMod n × ZMod n × ZMod e) (hr : 2 * (n-1) + (e-1) < r) :
    HasNonemptyZeroSum a := by
  let : Fact p.Prime := ⟨hp⟩
  let l₁ := AddMonoidHom.fst (ZMod n) (ZMod n × ZMod e)
  let l := AddMonoidHom.snd (ZMod n) (ZMod n × ZMod e)
  let l₂ := (AddMonoidHom.fst (ZMod n) (ZMod e)).comp l
  let l₃ := (AddMonoidHom.snd (ZMod n) (ZMod e)).comp l
  have h := DiffDegree.zmod_zero k hn
  have hf := ((h.comp l₁).mul (h.comp l₂)).mul ((DiffDegree.zmod_zero j he).comp l₃)
  have hz := hf.alternating a univ (by rw [card_univ, Fintype.card_fin]; omega)
  by_contra hfree
  rw [sum_eq_single (∅ : Finset (Fin r))] at hz
  · simp at hz
  · intro t _ ht
    have hnz : ∑ i ∈ t, a i ≠ 0 := fun h0 =>
      hfree ⟨t, ne_empty_iff_nonempty.mp ht, h0⟩
    split_ifs with h₁ h₂ h₃
    · exact (hnz (Prod.ext h₁ (Prod.ext h₂ h₃))).elim
    all_goals simp
  · simp

theorem real_lower (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (n : ℝ) * q + 2 * n - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) := by
  rw [sub_le_iff_le_add]
  have h := lower_bound n q hn hq
  exact_mod_cast (show n*q + 2*n ≤ davenport (ZMod n × ZMod n × ZMod (n*q)) + 2 by omega)

theorem equal_powers (p k j : ℕ) (hp : p.Prime) :
    let n := p^k
    let q := p^j
    (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) = (n : ℝ) * q + 2*n - 2 := by
  intro n q
  have hn : 0 < n := pow_pos hp.pos k
  have hq : 0 < q := pow_pos hp.pos j
  refine le_antisymm ?_ (real_lower n q hn hq)
  have hu : davenport (ZMod n × ZMod n × ZMod (n*q)) ≤ n*q + 2*n - 2 := by
    apply davenport_le
    intro a
    have := Nat.mul_pos hn hq
    have hr : 2 * (n-1) + (n*q-1) < n*q + 2*n - 2 := by omega
    exact power_zero hp k (k+j) rfl (pow_add p k j).symm a hr
  rw [le_sub_iff_add_le]
  exact_mod_cast (show davenport (ZMod n × ZMod n × ZMod (n*q)) + 2 ≤ n*q + 2*n by omega)

end UniformCount
