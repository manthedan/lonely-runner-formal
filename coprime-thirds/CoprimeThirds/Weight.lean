module

public import CoprimeThirds.Trials
public import CoprimeThirds.Variance

/-! Mean reciprocal load on a finite family of independent tests. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds
open Finset

variable {α : Type} [DecidableEq α] {P : Finset ℕ} {U : Finset α}
  {E : ℕ → Finset α} {p q : ℕ}

def load (P : Finset ℕ) (E : ℕ → Finset α) (x : α) :=
  ∑ p ∈ P, if x ∈ E p then (1 / (p:ℝ)) else 0

lemma load_nonneg (P : Finset ℕ) (E : ℕ → Finset α) (x : α) : 0 ≤ load P E x := by
  unfold load
  apply sum_nonneg
  intro i _
  split <;> positivity

lemma load_erase (hp : p ∈ P) (E : ℕ → Finset α) (x : α) :
    load P E x = (if x ∈ E p then (1 / (p:ℝ)) else 0) + load (P.erase p) E x :=
  (add_sum_erase _ _ hp).symm

lemma Trials.total (h : Trials P U E) :
    ∑ x ∈ U, load P E x = (U.card : ℝ) * ∑ p ∈ P, (1 / (p:ℝ))^2 := by
  unfold load
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, show U.filter (· ∈ E p) = U ∩ E p by ext; simp,
    h.card_hit hp]
  ring

lemma Trials.markov (h : Trials P U E) (Y : Finset α) (hy : Y ⊆ U) {t : ℝ}
    (ht : ∀ x ∈ Y, t ≤ load P E x) :
    (Y.card : ℝ) * t ≤ U.card * ∑ p ∈ P, (1 / (p:ℝ))^2 := by
  rw [← h.total, ← nsmul_eq_mul, ← sum_const]
  exact (sum_le_sum ht).trans (sum_le_sum_of_subset_of_nonneg hy fun x _ _ => load_nonneg ..)

lemma Trials.card_miss (h : Trials P U E) (hp : p ∈ P) :
    ((U \ E p).card : ℝ) = U.card * (1 - 1 / (p : ℝ)) := by
  have he : ((U \ E p).card : ℝ) + (U ∩ E p).card = U.card := by
    exact_mod_cast card_sdiff_add_card_inter U (E p)
  rw [h.card_hit hp] at he
  linarith

end CoprimeThirds
