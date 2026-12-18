module

public import UniformCount.ExtendRow
import Mathlib.GroupTheory.Index

/-! The Fourier alternative in either phase of Projection §4. The exceptional
weight is measured in the original exchange distribution. -/

public section
namespace UniformCount
open Finset

theorem row_or_descent {G V I : Type} [DecidableEq I] [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup V] [Finite V] {n b r : ℕ} [NeZero n] (hb : 0 < b)
    (hn : ∀ v : V, n • v = 0) (π : G →+ V) (hk : ∀ x, π x = 0 → b • x = 0)
    (Y : Finset G) (hY : 2*Y.card ≤ Fintype.card G)
    (s : Finset I) (hs : s.Nonempty) (a : I → G) (w : I → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    {δ : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hx : ∀ i ∈ s, 4 * r * ((Y.filter fun y => y + a i ∉ Y).card : ℝ) < δ * Y.card) :
    ∃ T ⊆ s, (∑ i ∈ s \ T, w i) < δ * ∑ i ∈ s, w i ∧
      ((∃ K : AddSubgroup G, 2 * Nat.card K ≤ Nat.card G ∧ ∀ i ∈ T, a i ∈ K) ∨
       ∃ L : V →+ ZMod n, r ≤ b * Nat.card (L.comp π).range ∧
         ∀ i ∈ T, ∃ t : ℤ, L (π (a i)) = t ∧ r*t.natAbs ≤ b*n) := by
  classical
  let : NeZero (b*n) := ⟨Nat.mul_ne_zero hb.ne' (NeZero.ne n)⟩
  have hN (x : G) : (b*n) • x = 0 := by
    rw [mul_smul]
    exact hk _ (by rw [map_nsmul, hn])
  obtain ⟨f,hf,hsmall⟩ := fourier_projection hN Y hY s hs a w hw hδ hr hx
  let T := s.filter fun i => r * (f (a i)).valMinAbs.natAbs ≤ b*n
  refine ⟨T, filter_subset .., ?_, ?_⟩
  · have he : s \ T = s.filter fun i => b*n < r * (f (a i)).valMinAbs.natAbs := by
      ext i
      by_cases hi : i ∈ s <;> simp [T, hi]
    rwa [he]
  by_cases hz : ∀ i ∈ T, f (a i) = 0
  · have hlt : f.ker < ⊤ := lt_top_iff_ne_top.mpr (mt f.ker_eq_top_iff.mp hf)
    have hcard := AddSubgroup.card_lt_of_lt hlt
    rw [AddSubgroup.card_top] at hcard
    obtain ⟨j,hj⟩ := f.ker.card_addSubgroup_dvd_card
    have ht : 2 ≤ j := by
      by_contra! h
      have := Nat.mul_le_mul_left (Nat.card f.ker) (show j ≤ 1 by omega)
      omega
    refine Or.inl ⟨f.ker, ?_, fun i hi => AddMonoidHom.mem_ker.mpr (hz i hi)⟩
    rw [hj, mul_comm]
    exact Nat.mul_le_mul_left _ ht
  push Not at hz
  obtain ⟨i,hi,hne⟩ := hz
  obtain ⟨L,hL⟩ := reduce_row hb hn π hk f
  refine Or.inr ⟨L, ?_, fun i hi => ⟨_,hL _,(mem_filter.mp hi).2⟩⟩
  have ht := mt (ZMod.valMinAbs_eq_zero _).mp hne
  have hsize := row_size π L (a i) _ ht (hL _)
  apply Nat.le_of_mul_le_mul_right _ (Int.natAbs_pos.mpr ht)
  rw [Nat.mul_assoc]
  exact (mem_filter.mp hi).2.trans (Nat.mul_le_mul_left _ hsize)

end UniformCount
