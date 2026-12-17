module

public import RankThree.CommonCompletion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Unwrap the short translated phases, then handle the reserved positions
by completing into the rest of the tuple. -/
public section
namespace RankThree
open Finset
variable {ι : Type} [DecidableEq ι] {e p : ℕ} {D : ℤ}

theorem unwrap_small {k : ℤ} (hk : 24 ≤ k) (c : ι → ZMod e) (T : Finset ι) (hp : 2 ≤ p)
    (h : ∀ I ⊆ T, 8*I.card ≤ p+6 →
      ∃ z : ℤ, k*|z| ≤ 3*(e : ℤ) ∧ (z : ZMod e) = ∑ i ∈ I, c i) (he : 0 < e) :
    ∃ x : ι → ℤ, (∀ i ∈ T, (x i : ZMod e) = c i) ∧
      ∀ I ⊆ T, 8*I.card ≤ p+6 → k*|∑ i ∈ I, x i| ≤ 3*(e : ℤ) := by
  have hs (i : ι) : ∃ z : ℤ, k*|z| ≤ 3*(e : ℤ) ∧ (i ∈ T → (z : ZMod e) = c i) := by
    by_cases hi : i ∈ T
    · obtain ⟨z,hz,ez⟩ := h {i} (singleton_subset_iff.mpr hi) (by rw [card_singleton]; omega)
      exact ⟨z,hz,fun _ => by simpa using ez⟩
    exact ⟨0,by rw [abs_zero, mul_zero]; omega,fun h => (hi h).elim⟩
  choose x hx ex using hs
  refine ⟨x,ex,?_⟩
  intro I hi hc
  induction I using Finset.induction_on with
  | empty => rw [sum_empty, abs_zero, mul_zero]; omega
  | @insert i I hn ih =>
    obtain ⟨z,hz,ez⟩ := h _ hi hc
    have eq : (z : ZMod e) = ↑(∑ j ∈ insert i I, x j) := by
      rw [ez, Int.cast_sum]
      exact (sum_congr rfl fun j hj => ex j (hi hj)).symm
    rw [card_insert_of_notMem hn] at hc
    specialize ih ((subset_insert _ _).trans hi) (by omega)
    have bound (x : ℤ) (hh : k*|x| ≤ 3*(e : ℤ)) : 8*|x| ≤ (e : ℤ) := by
      have := (mul_le_mul_of_nonneg_right hk (abs_nonneg x)).trans hh
      omega
    have := bound _ ih
    have := bound _ hz
    have hstep : |∑ j ∈ insert i I, x j| ≤ (e : ℤ)/4 := by
      rw [sum_insert hn]
      exact (abs_add_le _ _).trans (by have := bound _ (hx i); omega)
    rwa [← small_unique (M := (e : ℤ)/4) (by omega) (by omega) hstep eq]

/-- Split a set into at most m chunks of size at most ⌊(p+6)/8⌋.
The scale K need not be independent of the number of chunks. -/
theorem sum_chunks_scaled {K : ℤ} (hk : 0 ≤ K) (x : ι → ℤ) (T : Finset ι)
    (h : ∀ I ⊆ T, 8*I.card ≤ p+6 → K*|∑ i ∈ I, x i| ≤ 3*(e : ℤ))
    (m : ℕ) (I : Finset ι) (hi : I ⊆ T) (hc : I.card ≤ m*((p+6)/8)) :
    K*|∑ i ∈ I, x i| ≤ m*(3*(e : ℤ)) := by
  let k := (p+6)/8
  have haux (m : ℕ) (J : Finset ι) (hj : J ⊆ T) (hsize : J.card ≤ m*k) :
      K*|∑ i ∈ J, x i| ≤ m*(3*(e : ℤ)) := by
    induction m generalizing J with
    | zero =>
      have he : J = ∅ := card_eq_zero.mp (by simpa using hsize)
      simp [he]
    | succ m ih =>
      by_cases hle : J.card ≤ k
      · have h' := h J hj (by unfold k at hle; omega)
        rw [Nat.cast_succ, add_mul, one_mul]
        exact h'.trans (le_add_of_nonneg_left (by positivity))
      obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (le_of_not_ge hle)
      rw [Nat.succ_mul] at hsize
      have h1 := ih (J \ B) (sdiff_subset.trans hj) (by rw [card_sdiff_of_subset hB]; omega)
      have h2 := h B (hB.trans hj) (by rw [hb]; unfold k; omega)
      rw [← sum_sdiff hB, Nat.cast_succ, add_mul, one_mul]
      exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hk).trans (by
        rw [mul_add]
        exact add_le_add h1 h2)
  exact haux m I hi hc

theorem sum_chunks (x : ι → ℤ) (T : Finset ι) (hp : 2 ≤ p)
    (h : ∀ I ⊆ T, 8*I.card ≤ p+6 → 100000*|∑ i ∈ I, x i| ≤ 3*(e : ℤ))
    (I : Finset ι) (hi : I ⊆ T) (hc : I.card ≤ 90*p) :
    40*|∑ i ∈ I, x i| ≤ (e : ℤ) := by
  have hbig := sum_chunks_scaled (K := 100000) (by decide) x T h 810 I hi (by omega)
  norm_num only [Nat.cast_ofNat] at hbig
  omega

end RankThree
