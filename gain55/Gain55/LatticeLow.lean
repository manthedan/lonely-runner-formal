module

import all Mathlib.Data.List.Sort
public import Gain55.LatticeLowTransport

@[expose] public section

/-!
The estimate (20a) for the auxiliary profile. The hypotheses are the two integer comparisons of
gain55/low.cpp, `LowFinite` for 9 ≤ m ≤ 2215 and `LowContinuous` for N ≥ 2100, and the bounds (7),
of which only the cap 1.001 on K⁺ is used. The smallest sizes are checked in the kernel.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The estimate (20a) for every m ≥ 9, from the two finite computations. -/
theorem lattice_low (h₁ : LowFinite) (h₂ : LowContinuous) (hA : AuxBounds auxF) :
    ∀ (m : ℕ) (N : ℝ) (L : Finset ℕ) (a : ℕ → ℝ), 9 ≤ m → N = m/1.055 →
      (∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1) → (∑ u ∈ L, a u)/N = 0.72 →
      (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
        0.403 := by
  intro m N L a hm hN hL hs
  rcases le_or_gt m 2215 with h|h
  · exact low_finite (by omega) (h₁ m (mem_Icc.mpr ⟨hm, h⟩)) hN hL hs
  · refine low_cells hA.kernel (by norm_num) (by norm_num) h₂ ?_ hL hs
    have h' : (2216:ℝ) ≤ m := by exact_mod_cast h
    rw [hN, le_div_iff₀ (by norm_num)]
    norm_num
    linarith

/-- The inequality of `LowFinite` at the smallest sizes, including the peak m = 9. -/
theorem lowFinite_small : ∀ m ∈ Finset.Icc 9 20, LowFiniteAt m := by decide +kernel

/-- The total of *finite(9)* as in the program. After division it is 0.39865. -/
theorem lowFinite_peak : lowFiniteValue 9 = 80724698478125 ∧
    upDiv (lowFiniteValue 9) ((200*9)^2*25^2) = 39865 := by decide +kernel

end LonelyRunner.Gain55
