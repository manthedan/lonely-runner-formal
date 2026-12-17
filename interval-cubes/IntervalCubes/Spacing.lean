module

public import IntervalCubes.Definitions

@[expose] public section

namespace IntervalCubes

/-- The three frequencies delivered by the short progression argument. -/
structure Spacing (K : ℝ) (T : ℕ) (d u : ℕ → ℕ) (i j k : ℕ) : Prop where
  left : freq d u i < freq d u j
  right : freq d u j < freq d u k
  width : (freq d u k - freq d u i) * T ≤ 1 / 3
  gap₁ : freq d u k - freq d u i ≤ 200000 * (freq d u j - freq d u i)
  gap₂ : freq d u k - freq d u i ≤ 200000 * (freq d u k - freq d u j)
  sep : ∀ m ∈ [i,j,k], 3 * K * ((m / d m : ℕ) : ℝ) <
    (freq d u k - freq d u i) * (T : ℝ)^2

end IntervalCubes
