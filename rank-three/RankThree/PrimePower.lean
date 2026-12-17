module

public import RankThree.BooleanCancellation
public import RankThree.Lower

/-! The sharp upper bound for a prime-power third factor.
The three zero indicators together cost 2(p−1) + (e−1). -/

public section
namespace RankThree
open Finset

theorem prime_power_upper (p e k : ℕ) (hp : p.Prime) (he : e = p ^ k) :
    davenport (ZMod p × ZMod p × ZMod e) ≤ e + 2*p - 2 := by
  let : Fact p.Prime := ⟨hp⟩
  apply davenport_le
  intro a
  by_contra h
  have hS : e - 1 + 2 * (p - 1) < (univ : Finset (Fin (e + 2*p - 2))).card := by
    have he' : 0 < e := he.symm ▸ pow_pos hp.pos k
    have := hp.two_le
    rw [card_univ, Fintype.card_fin]
    omega
  have hh := plane_cancellation (fun i => (a i).1) (fun i => (a i).2.1)
    (fun i => (a i).2.2) univ (DiffDegree.zmod_zero k he) hS
  rw [sum_eq_single (∅ : Finset (Fin (e+2*p-2)))] at hh
  · simp at hh
  · intro t _ ht
    have hn : ∑ i ∈ t, a i ≠ 0 := fun hz => h ⟨t, ne_empty_iff_nonempty.mp ht, hz⟩
    simp only [ite_and]
    split_ifs with h₁ h₂ h₃
    · exact (hn (by
        ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.fst_zero, Prod.snd_zero] <;>
          assumption)).elim
    all_goals simp
  · simp

theorem davenport_prime_power (p k : ℕ) (hp : p.Prime) :
    davenport (ZMod p × ZMod p × ZMod (p * p ^ k)) = p * p ^ k + 2 * p - 2 := by
  exact le_antisymm (prime_power_upper p _ (k+1) hp (pow_succ' p k).symm)
    (lower_bound p _ hp (pow_pos hp.pos k))

end RankThree
