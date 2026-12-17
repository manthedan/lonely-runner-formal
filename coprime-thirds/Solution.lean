module

public import CoprimeThirds

open Filter Equiv Finset

@[expose] public section

namespace CoprimeThirds

theorem coprime_thirds_max (n : ℕ) [NeZero n] (h : 2 ∣ n ∨ 3 ∣ n) :
    IsGreatest {k : ℕ | ∃ A : Finset (ZMod n), Free A ∧ A.card = k}
      (bound n) := Rank.maximum n h

theorem coprime_thirds_maximizers (n : ℕ) [NeZero n] (h : 2 ∣ n ∨ 3 ∣ n)
    (A : Finset (ZMod n)) :
    Free A ∧ A.card = bound n ↔ Listed A := classification n h A

theorem coprime_thirds_stability (ε : ℝ) (hε : 0 < ε) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ (n : ℕ) [NeZero n],
      N ≤ n → 3 < n → Odd n → 3 ∣ n → ∀ A : Finset (ZMod n),
      ((triples A).card : ℝ) ≤ δ * n^2 →
      (A.card : ℝ) ≤ bound n + ε * n ∧
      ((9 ∣ n ∨ 15 ∣ n ∨ (n / 3).minFac ≤ K) → (bound n : ℝ) ≤ A.card + δ * n →
        ∃ S : Finset (ZMod n), Listed S ∧
          ((A \ S).card : ℝ) + (S \ A).card ≤ ε * n) := by
  obtain ⟨δ,hδ,hs⟩ := stability ε hε K
  exact ⟨δ,hδ,0,fun n _ _ hn ho hd A ha => hs n hn ho hd A ha⟩

theorem imprimitive_common_divisor {n p : ℕ} (σ : Perm (Fin n))
    (hk : 1 < σ.partition.parts.card) (hp : p.Prime)
    (hd : p ∣ σ.partition.parts.gcd) : InBlocks σ p := Imprimitive.common_blocks σ hk hp hd

theorem imprimitive_criterion {n : ℕ} (σ : Perm (Fin n))
    (hg : σ.partition.parts.gcd = 1) :
    ((∃ H : Subgroup (Perm (Fin n)), MulAction.IsPretransitive H (Fin n) ∧
      ¬ MulAction.IsPreprimitive H (Fin n) ∧ σ ∈ H) ↔
      ∃ D, CellPartition σ.partition.parts D) ∧
    ∀ D, CellPartition σ.partition.parts D → InBlocks σ (D.map Multiset.sum).gcd := Imprimitive.criterion σ hg

theorem alternating_gamma_nine (classification : PrimitiveTypes) :
    ∀ᶠ n : ℕ in atTop, Odd n → 9 ∣ n → ¬ 5 ∣ n →
      gamma n = (5 * n + 9) / 18 := gamma_nine classification

theorem alternating_gamma_three_q (classification : PrimitiveTypes)
    (q : ℕ) (hq : q.Prime) (h5 : 5 ≤ q) :
    ∀ᶠ n : ℕ in atTop, Odd n → 3 ∣ n → q ∣ n →
      (∀ p ∈ n.primeFactors.erase 3, q ≤ p) → (q = 5 ∨ ¬ 9 ∣ n) →
      gamma n = n / 3 - n / (3*q) + 2 := gamma_union classification q hq h5

end CoprimeThirds
