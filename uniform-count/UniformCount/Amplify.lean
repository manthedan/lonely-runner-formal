module

public import UniformCount.DensityBoundary

/-! Grow an initial positive density past one half. Each step adds a pair
of fresh positions and uses exactly one of them in each restricted sum. -/
public section
namespace UniformCount
open Finset

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem amplify {p r : ℕ} (a : ι → G) (U : Finset ι)
    (hr : 10^18 * r ≤ p) (hp : 10^18 ≤ p)
    (hstart : ∃ T ⊆ U, T.card ≤ p / 2 ∧ ∃ k ≤ p / 4, Fintype.card G ≤
      10^15 * ((T.powersetCard k).image (fun t => ∑ i ∈ t, a i)).card)
    (hstep : ∀ T ⊆ U, T.card ≤ p → ∀ Y : Finset G, 2*Y.card ≤ Fintype.card G →
      ∃ i ∈ U \ T, ∃ j ∈ U \ T, Y.card ≤
        8*r * (Y.filter fun y => y + (a i - a j) ∉ Y).card) :
    ∃ T ⊆ U, T.card ≤ p ∧ ∃ k ≤ p / 2, Fintype.card G <
      2 * ((T.powersetCard k).image (fun s => ∑ i ∈ s, a i)).card := by
  let N := Fintype.card G
  let Y (T : Finset ι) (k : ℕ) := (T.powersetCard k).image (fun t => ∑ i ∈ t, a i)
  let c := 10^15 * (8*r)
  have aux (n : ℕ) (hn : n ≤ p/4) :
      ∃ T ⊆ U, T.card ≤ p/2 + 2*n ∧ ∃ k ≤ p/4 + n,
        N ≤ 10^15 * (Y T k).card ∧
        (N < 2 * (Y T k).card ∨ n*N ≤ c * (Y T k).card) := by
    induction n with
    | zero =>
      obtain ⟨T, hT, ht, k, hk, h⟩ := hstart
      exact ⟨T, hT, by omega, k, by omega, h, Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨T, hT, ht, k, hk, h, hn'⟩ := ih (by omega)
      by_cases hy : N < 2 * (Y T k).card
      · exact ⟨T, hT, by omega, k, by omega, h, Or.inl hy⟩
      obtain ⟨i, hi, j, hj, hstep'⟩ := hstep T hT (by omega) (Y T k) (le_of_not_gt hy)
      obtain ⟨hi, hi'⟩ := mem_sdiff.mp hi
      obtain ⟨hj, hj'⟩ := mem_sdiff.mp hj
      let T' := insert i (insert j T)
      have hg := grow_pair a T k hi' hj'
      let D := ((Y T k).filter fun y => y + (a i - a j) ∉ Y T k).card
      change (Y T k).card + D ≤ (Y T' (k+1)).card at hg
      refine ⟨T', insert_subset hi (insert_subset hj hT), ?_, k+1, by omega, ?_, Or.inr ?_⟩
      · have := card_insert_le i (insert j T)
        have := card_insert_le j T
        unfold T'
        omega
      · exact h.trans (Nat.mul_le_mul_left _ (by omega))
      · have hD : N ≤ c*D := by
          unfold c
          rw [mul_assoc]
          exact h.trans (Nat.mul_le_mul_left _ hstep')
        rw [Nat.succ_mul]
        exact (Nat.add_le_add (hn'.resolve_left hy) hD).trans
          (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hg)
  obtain ⟨T, hT, ht, k, hk, _, h⟩ := aux (p/4) le_rfl
  refine ⟨T, hT, by omega, k, by omega, ?_⟩
  change N < 2 * (Y T k).card
  rcases h with h|h
  · exact h
  have hc : c < p/4 := by unfold c; omega
  have hle : (Y T k).card ≤ N := card_le_univ _
  exact False.elim ((not_le.mpr (Nat.mul_lt_mul_of_pos_right hc
    (show 0 < N from Fintype.card_pos))) (h.trans (Nat.mul_le_mul_left c hle)))

end UniformCount
