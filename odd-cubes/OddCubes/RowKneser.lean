module

public import OddCubes.Kneser
public import Mathlib.Basic.Real.Basic

/-!
# The Kneser step for three occupied rows (§4)

Work in the group of one row after translating the output by the carry.
Saturating the output row by the period of the sumset preserves avoidance.
Thus all three cardinalities can be measured in full period cosets.
-/

public section

namespace OddCubes

open Kneser Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A B C : Finset G}

omit [AddCommGroup G] in
private theorem card_disjoint_le {X Y : Finset G} (hd : Disjoint X Y) :
    #X + #Y ≤ Fintype.card G := by
  rw [← card_union_of_disjoint hd]
  exact card_le_univ _

/-- Fix a point in the remaining row to obtain each of the three estimates.
These also apply if two or all three rows coincide. -/
theorem row_pair_bounds (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hd : Disjoint (A + B) C) :
    #A + #B ≤ Fintype.card G ∧ #A + #C ≤ Fintype.card G ∧ #B + #C ≤ Fintype.card G := by
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  have h₁ : Disjoint A ({c} + -B) := by
    refine disjoint_left.mpr fun x hx hmem ↦ ?_
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hmem
    obtain ⟨w, hw, rfl⟩ := mem_neg.mp hz
    rw [mem_singleton.mp hy] at hx
    exact disjoint_left.mp hd (mem_add.mpr ⟨_, hx, w, hw, by simp⟩) hc
  have h₂ : Disjoint (A + {b}) C := hd.mono_left (add_subset_add_left (singleton_subset_iff.mpr hb))
  have h₃ : Disjoint ({a} + B) C := hd.mono_left (add_subset_add_right (singleton_subset_iff.mpr ha))
  exact ⟨by simpa using card_disjoint_le h₁, by simpa using card_disjoint_le h₂,
    by simpa using card_disjoint_le h₃⟩

/-- The nonperiodic part of the profile estimate. The overlap lower bounds
are required only for positive profile values. If the estimate fails, all
three values are positive and the Kneser step applies. -/
theorem row_profile_small (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hd : Disjoint (A + B) C) {δ : ℝ} (hδ : 0 ≤ δ)
    {x y z : ℝ}
    (hx : 0 < x → (x + δ) * Fintype.card G ≤ #A)
    (hy : 0 < y → (y + δ) * Fintype.card G ≤ #B)
    (hz : 0 < z → (z + δ) * Fintype.card G ≤ #C)
    (hs : x ≤ 0 ∨ y ≤ 0 ∨ z ≤ 0 ∨
      (#A : ℝ) + #B + #C ≤ (1 + δ) * Fintype.card G) : x + y + z ≤ 1 := by
  obtain ⟨hab, hac, hbc⟩ := row_pair_bounds ha hb hc hd
  have hp : (0 : ℝ) < Fintype.card G := by positivity
  have hd' := mul_nonneg hδ hp.le
  have aux (u : ℝ) (s : ℕ) (h : 0 < u → (u + δ) * Fintype.card G ≤ s) :
      u * Fintype.card G ≤ s := by
    rcases le_or_gt u 0 with h' | h'
    · exact (mul_nonpos_of_nonpos_of_nonneg h' hp.le).trans (by positivity)
    · linarith [h h']
  have hx' := aux _ _ hx
  have hy' := aux _ _ hy
  have hz' := aux _ _ hz
  apply le_of_mul_le_mul_right _ hp
  by_cases hx0 : x ≤ 0
  · have hr : (#B : ℝ) + #C ≤ Fintype.card G := by exact_mod_cast hbc
    linarith [mul_nonpos_of_nonpos_of_nonneg hx0 hp.le]
  by_cases hy0 : y ≤ 0
  · have hr : (#A : ℝ) + #C ≤ Fintype.card G := by exact_mod_cast hac
    linarith [mul_nonpos_of_nonpos_of_nonneg hy0 hp.le]
  by_cases hz0 : z ≤ 0
  · have hr : (#A : ℝ) + #B ≤ Fintype.card G := by exact_mod_cast hab
    linarith [mul_nonpos_of_nonpos_of_nonneg hz0 hp.le]
  have hr := ((hs.resolve_left hx0).resolve_left hy0).resolve_left hz0
  linarith [hx (lt_of_not_ge hx0)]

/-- Saturating all three rows introduces at most one period of excess. -/
theorem row_saturation_bound (ha : A.Nonempty) (hb : B.Nonempty)
    (hd : Disjoint (A + B) C) :
    let H := period (A + B)
    #(A + H) + #(B + H) + #(C + H) ≤ Fintype.card G + #H := by
  have h : Disjoint (A + B) (C + period (A + B)) := by
    refine disjoint_left.mpr fun x hx hmem ↦ ?_
    obtain ⟨c, hc, y, hy, rfl⟩ := mem_add.mp hmem
    apply disjoint_left.mp hd _ hc
    simpa using mem_period.mp (period_neg hy) _ hx
  have h₁ := card_disjoint_le h
  have h₂ := kneser ha hb
  dsimp only
  omega

private theorem coset_count {S : Finset G} (ha : A.Nonempty) :
    ∃ a : ℕ, 0 < a ∧ #(A + period S) = a * #(period S) := by
  obtain ⟨a, he⟩ := dvd_thickening A S
  rw [mul_comm] at he
  have hp := card_pos.mpr (ha.mono (extend A (zero_period S)))
  rw [he] at hp
  exact ⟨a, Nat.pos_of_mul_pos_right hp, he⟩

/-- When the sum of densities exceeds `1 + δ`, the full stabilizer has
bounded index. The numbers of occupied cosets satisfy the integral
inequality used in the matching argument. -/
theorem row_kneser (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hd : Disjoint (A + B) C) {δ : ℝ} (_hδ : 0 < δ)
    (hbig : (1 + δ) * Fintype.card G < (#A : ℝ) + #B + #C) :
    let H := period (A + B)
    ∃ q a b c : ℕ, 0 < q ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧ δ * q ≤ 1 ∧
      Fintype.card G = q * #H ∧ #(A + H) = a * #H ∧ #(B + H) = b * #H ∧
      #(C + H) = c * #H ∧ a + b + c ≤ q + 1 := by
  let H := period (A + B)
  have hp : 0 < #H := card_pos.mpr ⟨0, zero_period _⟩
  obtain ⟨q, hq, he⟩ := coset_count (S := A+B) (univ_nonempty : (univ : Finset G).Nonempty)
  have hu : univ + H = univ := eq_univ_of_forall fun x ↦ extend univ (zero_period _) (mem_univ x)
  rw [hu, card_univ] at he
  obtain ⟨a, hpa, ea⟩ := coset_count (S := A+B) ha
  obtain ⟨b, hpb, eb⟩ := coset_count (S := A+B) hb
  obtain ⟨c, hpc, ec⟩ := coset_count (S := A+B) hc
  refine ⟨q, a, b, c, hq, hpa, hpb, hpc, ?_, he, ea, eb, ec, ?_⟩
  · have hsat := row_saturation_bound ha hb hd
    have hA := card_le_card (extend A (zero_period (A+B)))
    have hB := card_le_card (extend B (zero_period (A+B)))
    have hC := card_le_card (extend C (zero_period (A+B)))
    have hnat : #A + #B + #C ≤ Fintype.card G + #H :=
      le_trans (Nat.add_le_add (Nat.add_le_add hA hB) hC) hsat
    have hreal : (#A : ℝ) + #B + #C ≤ Fintype.card G + (#H : ℝ) := by exact_mod_cast hnat
    have hm : δ * (Fintype.card G : ℝ) < (#H : ℝ) := by linarith
    rw [he, Nat.cast_mul, ← mul_assoc] at hm
    exact le_of_mul_le_mul_right (by simpa using hm.le) (by exact_mod_cast hp : (0 : ℝ) < #H)
  · have hsat := row_saturation_bound ha hb hd
    dsimp only at hsat
    rw [he, ea, eb, ec] at hsat
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [add_mul, add_mul, add_mul, one_mul]
    exact hsat

end OddCubes
