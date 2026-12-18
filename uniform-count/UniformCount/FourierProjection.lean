module

public import UniformCount.CharacterHeight
public import UniformCount.Expansion
public import UniformCount.DensityBoundary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Projection §4. Use unnormalized Fourier mass, removing the trivial
character. Arbitrary positive weights allow equal weight per exchange type
even when the types have very different numbers of realizations. -/

public section
namespace UniformCount
open Finset Expansion
variable {G I : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] {N r : ℕ}

private theorem loss_identity (Y : Finset G) (x : G) :
    ∑ ψ : AddChar G ℂ, mass Y ψ * (1 - (ψ x).re) =
      ((Y.filter fun y => y + x ∉ Y).card : ℝ) * Fintype.card G := by
  simp only [mul_sub, mul_one, sum_sub_distrib, mass_sum, stay_count]
  have h := congrArg (Nat.cast : ℕ → ℝ)
    (card_filter_add_card_filter_not (s := Y) (fun y => y + x ∈ Y))
  rw [Nat.cast_add] at h
  rw [← h, add_mul, add_sub_cancel_left]

private theorem loss_bound (Y : Finset G) (x : G) {δ : ℝ} (hr : 0 < r)
    (hx : 4 * r * ((Y.filter fun y => y + x ∉ Y).card : ℝ) < δ * Y.card) :
    ∑ ψ : AddChar G ℂ, mass Y ψ * (4 * ∑ j ∈ range r, (1 - (ψ (j • x)).re)) <
      (r : ℝ) * (δ * Y.card * Fintype.card G) := by
  simp_rw [mul_left_comm (mass Y _) 4, mul_sum]
  rw [sum_comm]
  have h (j) (hj : j ∈ range r) :
      ∑ ψ : AddChar G ℂ, 4 * (mass Y ψ * (1 - (ψ (j • x)).re)) <
        δ * Y.card * Fintype.card G := by
    rw [← mul_sum, loss_identity, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ (by exact_mod_cast Fintype.card_pos)
    have hl := (boundary_nsmul Y x j).trans
      (Nat.mul_le_mul_right _ (mem_range.mp hj).le)
    rw [mul_assoc] at hx
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hl)
      (by norm_num : (0 : ℝ) ≤ 4)) hx
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hr.ne') h

omit [DecidableEq G] in
private theorem weighted_swap {A B : Type} (s : Finset A) (t : Finset B)
    (u : A → ℝ) (w : B → ℝ) (f : A → B → ℝ) :
    ∑ a ∈ s, u a * (∑ b ∈ t, w b * f a b) =
      ∑ b ∈ t, w b * (∑ a ∈ s, u a * f a b) := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

private theorem small_loss (Y : Finset G) (hY : 2*Y.card ≤ Fintype.card G)
    (s : Finset I) (hs : s.Nonempty) (a : I → G) (w : I → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    {δ : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hx : ∀ i ∈ s, 4 * r * ((Y.filter fun y => y + a i ∉ Y).card : ℝ) < δ * Y.card) :
    ∃ ψ : AddChar G ℂ, ψ ≠ 0 ∧
      ∑ i ∈ s, w i * (4 * ∑ j ∈ range r, (1 - (ψ (j • a i)).re)) <
        2 * r * δ * (∑ i ∈ s, w i) := by
  classical
  let L (ψ : AddChar G ℂ) (i : I) := 4 * ∑ j ∈ range r, (1 - (ψ (j • a i)).re)
  let W := ∑ i ∈ s, w i
  have hW : 0 < W := sum_pos hw hs
  have htotal : ∑ ψ : AddChar G ℂ, mass Y ψ * (∑ i ∈ s, w i * L ψ i) <
      W * ((r : ℝ) * (δ * Y.card * Fintype.card G)) := by
    rw [weighted_swap univ s (mass Y) w L]
    unfold W
    rw [sum_mul]
    exact sum_lt_sum_of_nonempty hs fun i hi =>
      mul_lt_mul_of_pos_left (loss_bound Y (a i) hr (hx i hi)) (hw i hi)
  have ht : ∑ ψ : AddChar G ℂ, mass Y ψ * (∑ i ∈ s, w i * L ψ i) <
      ∑ ψ : AddChar G ℂ, mass Y ψ * (if ψ = 0 then 0 else 2 * r * δ * W) := by
    refine htotal.trans_le ?_
    have hcard : 2*(Y.card : ℝ) ≤ Fintype.card G := by exact_mod_cast hY
    have h0 : mass Y 0 = (Y.card : ℝ)^2 := by simp [mass]
    have hif (ψ : AddChar G ℂ) : mass Y ψ * (if ψ = 0 then 0 else 2 * r * δ * W) =
        mass Y ψ * (2 * r * δ * W) - if ψ = 0 then mass Y 0 * (2 * r * δ * W) else 0 := by
      split <;> simp_all only [mul_zero, sub_self, sub_zero]
    simp_rw [hif]
    rw [sum_sub_distrib, ← sum_mul, mass_sum, sum_ite_eq', ite_eq_left (mem_univ _), h0]
    linarith only [mul_le_mul_of_nonneg_right hcard
      (show 0 ≤ (Y.card : ℝ) * W * r * δ by positivity)]
  obtain ⟨ψ,_,hψ⟩ := exists_lt_of_sum_lt ht
  have hlt := lt_of_mul_lt_mul_left hψ (show 0 ≤ mass Y ψ from sq_nonneg _)
  split at hlt
  · subst ψ
    simp [L] at hlt
  · exact ⟨ψ, by assumption, hlt⟩

/-- A set of density at most half with small boundary for every exchange
forces a nonzero residue row with small height on almost all exchanges. -/
theorem fourier_projection [NeZero N] (hN : ∀ x : G, N • x = 0)
    (Y : Finset G) (hY : 2*Y.card ≤ Fintype.card G)
    (s : Finset I) (hs : s.Nonempty) (a : I → G) (w : I → ℝ) (hw : ∀ i ∈ s, 0 < w i)
    {δ : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (hx : ∀ i ∈ s, 4 * r * ((Y.filter fun y => y + a i ∉ Y).card : ℝ) < δ * Y.card) :
    ∃ f : G →+ ZMod N, f ≠ 0 ∧
      ∑ i ∈ s with N < r * (f (a i)).valMinAbs.natAbs, w i < δ * ∑ i ∈ s, w i := by
  obtain ⟨ψ,hψ,hlt⟩ := small_loss Y hY s hs a w hw hδ hr hx
  obtain ⟨f,hf⟩ := character_exponent hN ψ
  refine ⟨f, ?_, ?_⟩
  · intro hz
    apply hψ
    apply AddChar.ext
    intro x
    rw [← hf, hz, AddMonoidHom.zero_apply, map_zero]
    rfl
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 2 * (r : ℝ))
    rw [← mul_assoc, sum_filter, mul_sum]
    apply lt_of_le_of_lt _ hlt
    refine sum_le_sum fun i hi => ?_
    split
    next h =>
      rw [mul_comm (2 * (r : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (hw i hi).le
      linarith only [orbit_tail ψ (a i) _ (hf _) h]
    next =>
      rw [mul_zero]
      exact mul_nonneg (hw i hi).le (mul_nonneg (by norm_num) (orbit_loss ..))

end UniformCount
