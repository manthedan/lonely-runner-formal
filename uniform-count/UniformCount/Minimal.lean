module

public import UniformCount.Marks
import Mathlib.Tactic.Linarith

/-! In a failure at m, the induction at m−1 gives all m−1 marks on
every sufficiently long sublist. Positions are never identified by value. -/

public section
namespace UniformCount
open Finset

variable {n q r m : ℕ} {G : Type} [AddCommGroup G] [Finite G]

theorem residual_marks {ε : ℝ} (hε : 0 < ε) (hm : 1 ≤ m) (hq : m+1 ≤ q)
    (ih : CountAt n m (ε/2)) (ι : ZMod q →+ G)
    (π : G →+ ZMod n × ZMod n × ZMod n) (hi : Function.Injective ι)
    (hs : Function.Surjective π) (he : π.ker = ι.range)
    (a : Fin r → G) (hr : (↑(m+1 : ℕ) + 2 + ε) * n < (r : ℝ))
    (hf : ¬ Success ι a (m+1)) :
    ∃ A : Finset (ZMod q), A.card = m ∧ 0 ∉ A ∧
      (∀ c, (∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → c ∈ A) ∧
      ∀ U : Finset (Fin r), (r : ℝ) - U.card ≤ (1 + ε/2) * n →
        ∀ c ∈ A, ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c := by
  classical
  have : NeZero q := ⟨by omega⟩
  let A := univ.filter fun c : ZMod q =>
    ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c
  have h0 : 0 ∉ A := by
    intro hz
    obtain ⟨s, hne, hc⟩ := (mem_filter.mp hz).2
    exact hf (Or.inl ⟨s, hne, hc.trans (map_zero _)⟩)
  have hA : A.card ≤ m := by
    by_contra! hy
    exact hf (Or.inr ⟨A, hy, fun _ hc => (mem_filter.mp hc).2⟩)
  have sub (U : Finset (Fin r)) (hu : (r : ℝ) - U.card ≤ (1 + ε/2) * n) :
      A.card = m ∧ ∀ c ∈ A, ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c := by
    let e : Fin U.card ↪ Fin r :=
      U.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hlen : (m + 2 + ε / 2) * n < (U.card : ℝ) := by
      rw [Nat.cast_add, Nat.cast_one] at hr
      linarith
    rcases ih q (by omega) (by omega) G ι π hi hs he U.card (fun i => a (e i)) hlen with
      ⟨t, ht, hz⟩ | ⟨B, hb, hw⟩
    · exact (hf (Or.inl ⟨t.map e, ht.map, (sum_map t e a).trans hz⟩)).elim
    have hsub (c) (hc : c ∈ B) : ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c := by
      obtain ⟨t, ht, hz⟩ := hw c hc
      refine ⟨t.map e, ?_, ht.map, (sum_map t e a).trans hz⟩
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_map.mp hj
      exact (U.equivFin.symm i).property
    have hba : B ⊆ A := by
      intro c hc
      obtain ⟨s, _, hn, hz⟩ := hsub c hc
      exact mem_filter.mpr ⟨mem_univ _, s, hn, hz⟩
    have heq := eq_of_subset_of_card_le hba (hA.trans hb)
    exact ⟨le_antisymm hA (hb.trans (card_le_card hba)), heq ▸ hsub⟩
  have hu : (r : ℝ) - (univ : Finset (Fin r)).card ≤ (1 + ε/2) * n := by
    rw [card_univ, Fintype.card_fin, sub_self]
    exact mul_nonneg (by linarith) (Nat.cast_nonneg _)
  exact ⟨A, (sub _ hu).1, h0, fun _ h => mem_filter.mpr ⟨mem_univ _, h⟩,
    fun U h => (sub U h).2⟩

end UniformCount
