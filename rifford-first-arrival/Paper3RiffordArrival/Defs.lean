module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Fin.Basic

/-!
# The first arrival time

Paper 3 is `paper/rifford-first-arrival/manuscript.tex`. The `k` runners are indexed by `Fin k`, so
runner `i` of the manuscript is `i - 1` here and `v 0` is the slowest speed. Distances to the nearest
integer are norms in Mathlib's `UnitAddCircle = ℝ / ℤ` (`UnitAddCircle.norm_eq`).
-/

@[expose] public section
noncomputable section

namespace Paper3

/-- At time `t` every runner is at distance at least `δ` from the integers. -/
def Clear {k : ℕ} (δ : ℝ) (v : Fin k → ℝ) (t : ℝ) : Prop :=
  ∀ i, δ ≤ ‖((v i * t : ℝ) : UnitAddCircle)‖

/-- The good times of `v`: positive times at which `‖vᵢ t‖ ≥ 1 / (k + 1)` for every `i`. -/
def IsGood {k : ℕ} (v : Fin k → ℝ) (t : ℝ) : Prop :=
  0 < t ∧ Clear (1 / ((k : ℝ) + 1)) v t

/-- The good times of `v`, measured in laps of the slowest runner. -/
def arrivals {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Set ℝ :=
  {x | ∃ t, IsGood v t ∧ x = v 0 * t}

/-- Equation (1.1): `τ(v) = v₁ · inf {t > 0 : ‖vᵢ t‖ ≥ 1 / (k + 1) for all i}`, which is `⊤` if `v`
has no good time. -/
def tau {k : ℕ} [NeZero k] (v : Fin k → ℝ) : EReal := ⨅ x ∈ arrivals v, (x : EReal)

/-- Distinct positive speeds in increasing order. -/
def IsSpeeds {k : ℕ} [NeZero k] (v : Fin k → ℝ) : Prop := 0 < v 0 ∧ StrictMono v

/-- `S_k`, the supremum of `τ` over all vectors of `k` distinct positive real speeds. -/
def S (k : ℕ) [NeZero k] : EReal := ⨆ (v : Fin k → ℝ) (_ : IsSpeeds v), tau v

/-- The supremum of `τ` over all vectors of `k` distinct positive integer speeds. -/
def SInt (k : ℕ) [NeZero k] : EReal :=
  ⨆ (v : Fin k → ℕ) (_ : IsSpeeds fun i => (v i : ℝ)), tau fun i => (v i : ℝ)

end Paper3
