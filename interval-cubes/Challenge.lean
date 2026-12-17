module

public import Mathlib

@[expose] public section

namespace IntervalCubes

/-- Ordered positive generators with distinct nonempty subset sums in A. -/
def cubes (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A).filter fun (x, y, z) =>
    0 < x ∧ 0 < y ∧ 0 < z ∧ x + y ∈ A ∧ x + z ∈ A ∧ y + z ∈ A ∧
    x + y + z ∈ A ∧ [x, y, z, x + y, x + z, y + z, x + y + z].Nodup

/-- Prefix discrepancy from density two thirds, including the empty prefix. -/
noncomputable def excess (A : Finset ℕ) (t : ℕ) : ℝ :=
  ((A ∩ Finset.Icc 1 t).card : ℝ) - 2 * t / 3

/-- Largest prefix discrepancy through N. -/
noncomputable def record (A : Finset ℕ) (N : ℕ) : ℝ :=
  (Finset.range (N + 1)).sup' (by simp) (excess A)

/-- Quantitative bound (1) for proper three-cubes. -/
theorem supersaturation (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (hK : 10^12 ≤ record A N) :
    (1 / 10^6 : ℝ) * (record A N)^3 < (cubes A).card := by sorry

/-- The size bound including its error term for sets containing cubes. -/
theorem size_bound (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) :
    (A.card : ℝ) ≤ 2 * N / 3 + 10^12 + 100 * (cubes A).card ^ (1 / 3 : ℝ) := by sorry

/-- The terminal interval gives the sharp leading density. -/
theorem sharp (N : ℕ) :
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card = N - N / 3 ∧ cubes A = ∅ := by sorry

end IntervalCubes
