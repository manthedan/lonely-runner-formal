module

public import UniformCount.DensityBoundary
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Field.ZMod

/-! Growth by a direction from a spanning set, using small integer combinations
of the directions in a basis. -/

public section

namespace UniformCount
open Finset Module
variable {p : ℕ} [Fact p.Prime] {G ι : Type} [AddCommGroup G]
  [Module (ZMod p) G] [Fintype G] [DecidableEq G]

omit [Fintype G] in
/-- A basis of almost-periods produces many almost-periods. -/
private theorem basis_box [Fintype ι] (b : Basis ι (ZMod p) G)
    (hd : Fintype.card ι ≤ 3) {t : ℕ} (ht : t ≤ p)
    (Y : Finset G) (hY : Y.Nonempty)
    (h : ∀ i, 6 * t * (Y.filter fun y => y + b i ∉ Y).card ≤ Y.card) :
    t ^ Fintype.card ι ≤ 2 * Y.card := by
  classical
  let shift (u : ι → Fin t) := ∑ i, (u i).val • b i
  have hinj : Function.Injective shift := by
    intro u v huv
    have he : ∑ i, ((u i).val : ZMod p) • b i = ∑ i, ((v i).val : ZMod p) • b i := by
      simpa only [Nat.cast_smul_eq_nsmul] using (show shift u = shift v from huv)
    funext i
    have hv := congrArg ZMod.val
      ((Fintype.linearIndependent_iffₛ.mp b.linearIndependent) _ _ he i)
    rw [ZMod.val_natCast_of_lt ((u i).isLt.trans_le ht),
      ZMod.val_natCast_of_lt ((v i).isLt.trans_le ht)] at hv
    exact Fin.ext hv
  rw [← Fintype.card_fin t, ← Fintype.card_fun]
  apply many_shifts Y hY shift hinj
  intro u
  have hb : 6 * (Y.filter fun y => y + shift u ∉ Y).card ≤ 3 * Y.card := by
    calc
      _ ≤ 6 * ∑ i, (Y.filter fun y => y + (u i).val • b i ∉ Y).card :=
        Nat.mul_le_mul_left _ (boundary_sum Y _ _)
      _ ≤ ∑ _i : ι, Y.card := by
        rw [mul_sum]
        apply sum_le_sum
        intro i _
        apply (Nat.mul_le_mul_left 6 (boundary_nsmul Y (b i) (u i).val)).trans
        rw [← Nat.mul_assoc]
        exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (u i).isLt.le)).trans (h i)
      _ ≤ 3 * Y.card := by simpa using Nat.mul_le_mul_right Y.card hd
  omega

/-- Some spanning direction enlarges a small set significantly. -/
theorem spanning_growth (hd : finrank (ZMod p) G ≤ 3) {t : ℕ} (ht : t ≤ p)
    (Y : Finset G) (hY : Y.Nonempty) (hsize : 2 * Y.card < t ^ finrank (ZMod p) G)
    (A : Set G) (hA : Submodule.span (ZMod p) A = ⊤) :
    ∃ x ∈ A, Y.card < 6 * t * (Y.filter fun y => y + x ∉ Y).card := by
  classical
  by_contra! h
  obtain ⟨B, hs, he, hi⟩ := exists_linearIndependent (ZMod p) A
  let b : Basis B (ZMod p) G := Basis.mk hi (by
    rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, he, hA])
  rw [finrank_eq_card_basis b] at hd hsize
  refine hsize.not_ge (basis_box b hd ht Y hY ?_)
  intro i
  unfold b
  rw [Basis.coe_mk]
  exact h _ (hs i.property)

variable [DecidableEq ι]

omit [Fintype G] [DecidableEq G] in
/-- Deleting at most p positions still leaves a spanning family of differences
with respect to any chosen reference point. -/
theorem span_after_erase (a : ι → G) (S T : Finset ι) (ht : T.card ≤ p)
    (h : ∀ l : G →ₗ[ZMod p] ZMod p, l ≠ 0 → ∀ b, p < (S.filter fun i => l (a i) ≠ b).card)
    (z : G) : Submodule.span (ZMod p) ((fun i => a i - z) '' ↑(S \ T)) = ⊤ := by
  by_contra hne
  obtain ⟨l, hl, hl'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hne) inferInstance
  apply (h l hl (l z)).not_ge
  refine (card_le_card ?_).trans ht
  intro i hi
  obtain ⟨his, hil⟩ := mem_filter.mp hi
  by_contra hit
  apply hil
  have hz : l (a i - z) ∈ (⊥ : Submodule (ZMod p) (ZMod p)) := by
    rw [← hl']
    exact Submodule.mem_map.mpr ⟨a i - z, Submodule.subset_span
      ⟨i, mem_sdiff.mpr ⟨his, hit⟩, rfl⟩, rfl⟩
  rw [Submodule.mem_bot, map_sub, sub_eq_zero] at hz
  exact hz

end UniformCount
