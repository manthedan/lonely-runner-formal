module

public import EvenCubes.HolePairs

@[expose] public section
namespace EvenCubes.Counts
open Finset
variable {M k : ℕ}

noncomputable def count (B : Finset ℕ) (r : ZMod k) : ℝ := #(row B r)

/-- Conditional density of the current unmarked set in a row modulo a divisor of M. -/
noncomputable def base (E : Finset (ZMod M)) (i : ZMod k) : ℝ :=
  (k : ℝ) * #(E.filter fun v => (v.cast : ZMod k) = i) / M

/-- Normalized holes above the prefix baseline, including uniform finite slack. -/
noncomputable def H (n x : ℕ) (A : Finset ℕ) (κ : ℝ) (a : ZMod k → ℝ) (i : ZMod k) : ℝ :=
  ((k : ℝ) * count (holes n A) i - x * a i) / ((n : ℝ) - x) + κ

/-- Normalized deletions, always measured against the current link length. -/
noncomputable def C (n x : ℕ) (D : Finset ℕ) (i : ZMod k) : ℝ :=
  (k : ℝ) * count D i / ((n : ℝ) - x)

end EvenCubes.Counts
