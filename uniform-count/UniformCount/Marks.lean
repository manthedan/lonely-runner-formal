module

public import UniformCount.Defs
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Mark counting by disjoint unions of positions. -/

@[expose] public section
namespace UniformCount
open Finset

variable {G H V : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup V]
  {q r m : ℕ}

def Success (ι : ZMod q →+ G) (a : Fin r → G) (m : ℕ) : Prop :=
  HasNonemptyZeroSum a ∨ ∃ A : Finset (ZMod q), m ≤ A.card ∧
    ∀ c ∈ A, ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c

theorem Success.all [NeZero q] {ι : ZMod q →+ G} {a : Fin r → G}
    (h : Success ι a q) : HasNonemptyZeroSum a := by
  rcases h with h | ⟨A, hc, ha⟩
  · exact h
  have he := A.eq_univ_of_card (le_antisymm A.card_le_univ (by rw [ZMod.card]; exact hc))
  obtain ⟨s, hs, hz⟩ := ha 0 (by rw [he]; exact mem_univ _)
  exact ⟨s, hs, hz.trans (map_zero _)⟩

theorem Success.transfer {k : ℕ} {ι : ZMod q →+ G} {j : ZMod q →+ H}
    {a : Fin r → G} {b : Fin k → H} (h : Success j b m)
    (lift : ∀ c, ∀ t : Finset (Fin k), t.Nonempty → ∑ i ∈ t, b i = j c →
      ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) :
    Success ι a m := by
  rcases h with ⟨t, ht, hz⟩ | ⟨A, hc, ha⟩
  · obtain ⟨s, hs, he⟩ := lift 0 t ht (hz.trans (map_zero j).symm)
    exact Or.inl ⟨s, hs, he.trans (map_zero _)⟩
  · refine Or.inr ⟨A, hc, fun c hc => ?_⟩
    obtain ⟨t, ht, he⟩ := ha c hc
    exact lift c t ht he

theorem mark_of_zero {ι : ZMod q →+ G} {π : G →+ V} (he : π.ker = ι.range)
    (a : Fin r → G) (s : Finset (Fin r)) (hz : ∑ i ∈ s, π (a i) = 0) :
    ∃ c, ∑ i ∈ s, a i = ι c := by
  rw [← map_sum, ← AddMonoidHom.mem_ker, he, AddMonoidHom.mem_range] at hz
  exact hz.imp fun _ h => h.symm

theorem one_mark {ι : ZMod q →+ G} {π : G →+ V} (he : π.ker = ι.range)
    (a : Fin r → G) (s : Finset (Fin r)) (hs : s.Nonempty)
    (hz : ∑ i ∈ s, π (a i) = 0) : Success ι a 1 := by
  obtain ⟨c, hc⟩ := mark_of_zero he a s hz
  refine Or.inr ⟨{c}, by simp, ?_⟩
  intro x hx
  rw [mem_singleton.mp hx]
  exact ⟨s, hs, hc⟩

/-- Append the removed block to the empty set and to each witness on its
complement. Translation is injective, and the empty sum is a new mark
unless the complement already contains a zero sum. -/
theorem delete_step {ι : ZMod q →+ G} {π : G →+ V} (he : π.ker = ι.range)
    (a : Fin r → G) (s : Finset (Fin r)) (hs : s.Nonempty)
    (hz : ∑ i ∈ s, π (a i) = 0)
    (ih : ∀ b : Fin (r - s.card) → G, Success ι b m) : Success ι a (m+1) := by
  classical
  obtain ⟨c, hc⟩ := mark_of_zero he a s hz
  let U := univ \ s
  have hU : U.card = r - s.card := by
    unfold U
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  let e : Fin (r - s.card) ↪ Fin r :=
    (equivFinOfCardEq hU).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hd (t : Finset (Fin (r - s.card))) : Disjoint s (t.map e) := by
    refine disjoint_left.mpr ?_
    intro i hi hit
    obtain ⟨j, _, rfl⟩ := mem_map.mp hit
    exact (mem_sdiff.mp ((equivFinOfCardEq hU).symm j).property).2 hi
  let b := fun i => a (e i)
  by_cases hb : HasNonemptyZeroSum b
  · obtain ⟨t, ht, ht0⟩ := hb
    exact Or.inl ⟨t.map e, ht.map, (sum_map t e a).trans ht0⟩
  obtain ⟨A, hA, hw⟩ := (ih b).resolve_left hb
  have h0 : 0 ∉ A := by
    intro h
    obtain ⟨t, ht, ht0⟩ := hw 0 h
    exact hb ⟨t, ht, ht0.trans (map_zero _)⟩
  refine Or.inr ⟨(insert 0 A).image (c + ·), ?_, ?_⟩
  · rw [card_image_of_injective _ (add_right_injective _), card_insert_of_notMem h0]
    exact Nat.succ_le_succ hA
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
  rcases mem_insert.mp hy with rfl | hy
  · exact ⟨s, hs, by rw [add_zero, hc]⟩
  obtain ⟨t, _, ht⟩ := hw y hy
  refine ⟨s ∪ t.map e, hs.mono subset_union_left, ?_⟩
  rw [sum_union (hd t), hc, sum_map, map_add]
  exact congrArg (ι c + ·) ht

end UniformCount
