module

public import EvenCubes.MidpointTests

/-! # Midpoints at multiples of six

The weight and candidate count are unnormalized. The square root
error in counting coprime tests is absorbed into a prescribed tolerance. -/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset

variable {n y : ℕ} {A : Finset ℕ}

/-- The unnormalized form of (12), with explicit errors from
inclusion-exclusion and repeated cubes. -/
theorem weighted_bound (hn : 6 ∣ n) (hA : Symmetric n A) (hy : y ∈ candidates n A) :
    (y : ℝ) * rho n y ≤ 3 * weight n A + 6 * (#(fiber n A y) + Real.sqrt n) := by
  obtain ⟨ha,ho,h3,_⟩ := mem_filter.mp hy
  obtain ⟨hp,hlt,_⟩ := hA y ha
  have hl := tests_lower hp hlt.le ho h3
  have hu := Nat.cast_le (α := ℝ) |>.mpr (tests_upper hn hA hy)
  push_cast at hu
  linarith

theorem weight_bound (hn : 6 ∣ n) (hA : Symmetric n A) {ε : ℝ}
    (hd : (2/3+ε) * (n : ℝ) ≤ #A) :
    (weight n A : ℝ) ≤ 2 * (2 * #(candidates n A) - ε*n) := by
  have hc : weight n A ≤ 2 * #(other n \ A) := by
    rw [weight,two_mul]
    exact Nat.add_le_add_left (card_filter_le ..) _
  have h := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at h
  linarith [budget hn hA hd]

private theorem fiber_bound {ξ : ℝ} (hξ : 0 < ξ) (hn : 0 < n)
    (hr : (#(repeated n A) : ℝ) ≤ ξ * (ξ/2) * (n : ℝ)^2) :
    ∃ B : Finset ℕ, (#B : ℝ) ≤ ξ * n ∧
      ∀ y ∈ candidates n A \ B, (#(fiber n A y) : ℝ) ≤ ξ/2 * n := by
  let B := (candidates n A).filter fun y => ξ/2 * n < (#(fiber n A y) : ℝ)
  refine ⟨B,?_,?_⟩
  · have hc : ∑ y ∈ B, #(fiber n A y) ≤ #(repeated n A) := by
      unfold fiber
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le ..
    have hc' : ∑ y ∈ B, (#(fiber n A y) : ℝ) ≤ #(repeated n A) := by exact_mod_cast hc
    have hu : ∑ _ ∈ B, ξ/2 * n ≤ ∑ y ∈ B, (#(fiber n A y) : ℝ) :=
      sum_le_sum fun _ h => (mem_filter.mp h).2.le
    rw [sum_const,nsmul_eq_mul] at hu
    apply le_of_mul_le_mul_right _ (by positivity : 0 < ξ/2 * n)
    linarith
  · intro y hy
    obtain ⟨h,hn⟩ := mem_sdiff.mp hy
    exact le_of_not_gt (fun h' => hn (mem_filter.mpr ⟨h,h'⟩))

/-- For each tolerance, all but at most ξn midpoints satisfy the
single-variable bound needed for the final count. -/
theorem midpoint_bound (ε ξ : ℝ) (hξ : 0 < ξ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n ≥ N, 6 ∣ n → ∀ A : Finset ℕ,
      Symmetric n A → (2/3+ε) * (n : ℝ) ≤ #A → (#(cubes n A) : ℝ) ≤ δ * (n : ℝ)^3 →
      ∃ B : Finset ℕ, (#B : ℝ) ≤ ξ*n ∧ ∀ y ∈ candidates n A \ B,
        (y : ℝ) * rho n y ≤ 6 * (2 * (#(candidates n A) : ℝ) - ε*n + ξ*n) := by
  obtain ⟨δ,hδ,h⟩ := repeated_bound (ξ * (ξ/2)) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_gt ((2/ξ)^2)
  refine ⟨δ,hδ,N,?_⟩
  intro n hn hn6 A hA hd hsmall
  have hlarge := hN.trans_le (Nat.cast_le (α := ℝ) |>.mpr hn)
  have hn0 : 0 < n := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hlarge)
  have hs : Real.sqrt n ≤ ξ/2 * n := by
    have hsq := (Real.le_sqrt (by positivity) (by positivity)).mpr hlarge.le
    have hξ' := (div_le_iff₀ hξ).mp hsq
    have hp := mul_le_mul_of_nonneg_right hξ' (Real.sqrt_nonneg n)
    nlinarith [congrArg (ξ * ·) (Real.sq_sqrt (by positivity : (0:ℝ) ≤ n))]
  obtain ⟨B,hB,hb⟩ := fiber_bound hξ hn0 (h n hn0 A hA hsmall)
  refine ⟨B,hB,?_⟩
  intro y hy
  linarith only [hb y hy,hs,weighted_bound hn6 hA (mem_sdiff.mp hy).1,weight_bound hn6 hA hd]

end EvenCubes.Midpoint
