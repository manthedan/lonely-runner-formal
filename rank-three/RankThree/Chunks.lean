module

public import RankThree.Unroll
import Mathlib.Tactic.Ring

/-! A short sum meets at most four disjoint reserves. Split off the parts
within the reserves one at a time, then unwrap the resulting bounds. -/

public section
namespace RankThree
open Finset
variable {ι : Type} [DecidableEq ι] {p e A : ℕ}

theorem unwrap_four (hp : 2 ≤ p) (he : 0 < e) (S : Finset ι) (hs : S.card ≤ A*p)
    (R : Fin 4 → Finset ι) (hr : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (c : ι → ZMod e)
    (h : ∀ I ⊆ S, 8*I.card ≤ p+6 →
      (∃ j, ∀ k, k ≠ j → Disjoint I (R k)) →
      ∃ z : ℤ, ((100000*(A+1) : ℕ) : ℤ)*|z| ≤ 3*(e:ℤ) ∧ (z : ZMod e) = ∑ i ∈ I, c i) :
    ∃ x : ι → ℤ, (∀ i ∈ S, (x i : ZMod e) = c i) ∧
      ∀ I ⊆ S, 40*|∑ i ∈ I, x i| ≤ (e:ℤ) := by
  let K : ℤ := 10000*((A:ℤ)+1)
  have hK : 24 ≤ K := by unfold K; omega
  have split_sum (T : Finset (Fin 4)) (I : Finset ι) (hi : I ⊆ S) (hn : 8*I.card ≤ p+6)
      (hd : ∀ k ∉ T, Disjoint I (R k)) :
      ∃ z : ℤ, (10*K)*|z| ≤ (T.card+1 : ℤ)*(3*e) ∧ (z : ZMod e) = ∑ i ∈ I, c i := by
    have hK' : ((100000*(A+1) : ℕ) : ℤ) = 10*K := by
      unfold K
      push_cast
      ring
    induction T using Finset.induction_on generalizing I with
    | empty =>
      obtain ⟨z, hz, hez⟩ := h I hi hn ⟨0, fun k _ => hd k (by simp)⟩
      rw [hK'] at hz
      exact ⟨z, by simpa using hz, hez⟩
    | @insert j T hj ih =>
      obtain ⟨z, hz, ez⟩ := h (I ∩ R j) (inter_subset_left.trans hi)
        (by have := card_le_card (inter_subset_left (s₁ := I) (s₂ := R j)); omega)
        ⟨j, fun k hne => (hr j k (Ne.symm hne)).mono_left inter_subset_right⟩
      have hd' (k) (hk : k ∉ T) : Disjoint (I \ R j) (R k) := by
        by_cases hkj : k = j
        · subst k; exact sdiff_disjoint
        exact (hd k (by simp [hkj, hk])).mono_left sdiff_subset
      obtain ⟨w, hw, ew⟩ := ih _ (sdiff_subset.trans hi)
        (by have := card_le_card (sdiff_subset (s := I) (t := R j)); omega) hd'
      refine ⟨z+w, ?_, by rw [Int.cast_add, ez, ew, sum_inter_add_sum_sdiff]⟩
      rw [hK'] at hz
      rw [card_insert_of_notMem hj, Nat.cast_succ, add_mul, one_mul, add_comm _ (3*e : ℤ)]
      exact (mul_le_mul_of_nonneg_left (abs_add_le z w) (by omega : 0 ≤ 10*K)).trans
        (by rw [mul_add]; exact add_le_add hz hw)
  have hsmall (I : Finset ι) (hi : I ⊆ S) (hc : 8*I.card ≤ p+6) :
      ∃ z : ℤ, K*|z| ≤ 3*(e:ℤ) ∧ (z : ZMod e) = ∑ i ∈ I, c i := by
    obtain ⟨z, hz, hez⟩ := split_sum univ I hi hc (by simp)
    rw [card_univ, Fintype.card_fin, mul_assoc 10] at hz
    norm_num only [Nat.cast_ofNat] at hz
    exact ⟨z, by omega, hez⟩
  obtain ⟨x, hx, hb⟩ := unwrap_small hK c S hp hsmall he
  refine ⟨x, hx, fun I hi => ?_⟩
  have hcount : I.card ≤ (9*(A+1))*((p+6)/8) := by
    rw [Nat.mul_comm 9, Nat.mul_assoc]
    exact (card_le_card hi).trans (hs.trans (Nat.mul_le_mul (by omega) (by omega)))
  have hbound := sum_chunks_scaled (K := K) (by omega) x S hb _ I hi hcount
  unfold K at hbound
  push_cast at hbound
  rw [mul_comm 10000, mul_assoc, mul_comm (9 : ℤ), mul_assoc] at hbound
  have := le_of_mul_le_mul_left hbound (by omega : 0 < (A : ℤ)+1)
  have := abs_nonneg (∑ i ∈ I, x i)
  omega

end RankThree
