module

public import Gain55.SelectionProfile
public import Gain55.PairCost

@[expose] public section

/-!
Shared definitions for §§7 and 8: the parameters of one row, the local prices of a prime
power, the exponents of (32) and the factors of the Euler product in (33) and (34).
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55

/-- The parameters λ, T, d₀, ξ, Y, P_s of Section 7 and the lower bound ℓ₀ on the low mass. -/
structure EulerParams where
  (lam T d0 xi ell : ℝ)
  (Y Ps : ℕ)

namespace EulerParams
variable (E : EulerParams)

/-- ρ = 4/(3(P_*+1)) with P_* = min(P_s, ⌊0.95Y⌋). -/
def reserve : ℝ := 4/(3*(((min E.Ps (19*E.Y/20) : ℕ) : ℝ)+1))

/-- x₀ = 1.9Y. -/
def x0 : ℝ := 1.9*E.Y

/-- The function B of Section 6. -/
def B (x : ℝ) : ℝ := selectionProfile E.ell E.reserve x

/-- L(x) = log₊(x/x₀). -/
def L (x : ℝ) : ℝ := Real.posLog (x/E.x0)

/-- γ = d₀/(λ+B(x₀)). -/
def gam : ℝ := E.d0/(E.lam+E.B E.x0)

/-- b₀' = T - γ log Y. -/
def base : ℝ := E.T - E.gam*Real.log E.Y

/-! ### Local prices -/

/-- G_{pj}, the full price. -/
def full (p j : ℕ) : ℝ := max E.T (E.base + E.gam*(j*Real.log p))

/-- A_{p1}. -/
def low1 (p : ℕ) : ℝ :=
  max (max (E.full p 1 - E.xi*E.T) (E.T/2)) (E.gam*Real.log p + E.base/2)

/-- A_{pj}, the price far from the diagonal. -/
def low (p j : ℕ) : ℝ := max (E.low1 p) (E.gam*(j*Real.log p) + E.base/2)

/-- M_{pj}. -/
def mid (p j : ℕ) : ℝ :=
  max (E.low p j) (0.732*(E.T + E.gam*Real.posLog (4*(p:ℝ)^j/E.x0)))

/-- F_{pj}(x) for p ≤ P_s. -/
def small (p j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 0 else if x ≤ 1.9*(p:ℝ)^j then E.full p j
  else if x ≤ 4*(p:ℝ)^j then E.mid p j else E.low p j

/-- d_p^* = max(1, ⌊log Y/log p⌋). -/
def level (p : ℕ) : ℕ := max 1 (Nat.log p E.Y)

/-- The increment Γ_{pj}, for j ≥ 1. -/
def inc (p j : ℕ) : ℝ :=
  if j = 1 then E.full p 1 else if j ≤ E.level p then 0 else E.gam*Real.log p

/-- F_{pj} for p > P_s. -/
def large (p j : ℕ) : ℝ := ∑ i ∈ Icc 1 j, E.inc p i

/-- F_{pj}(x) at every prime. -/
def price (p j : ℕ) (x : ℝ) : ℝ := if p ≤ E.Ps then E.small p j x else E.large p j

/-! ### Exponents and factors. Here a p is the cap α_p and θ p is the tilt. -/

/-- H_{pj}(x). -/
def expo (θ a : ℕ → ℝ) (p j : ℕ) (x : ℝ) : ℝ :=
  if j = 0 then 0
  else if p ≤ E.Ps then θ p + a p*(E.small p j x - E.low1 p)
  else θ p + a p*(E.large p j - E.full p 1)

/-- D_j, subtracted from the next term. -/
def floorPrev (a : ℝ) (p : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => Real.exp (a*(E.low p (j+1) - E.low1 p))

/-- V_p(x) for p ≤ P_s. -/
def smallFactor (θ a : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  1 - 1/p + Real.exp θ * ∑' j : ℕ,
    (Real.exp (a*(E.small p (j+1) x - E.low1 p)) - E.floorPrev a p j)/(p:ℝ)^(j+1)

/-- B_p(a) for p > P_s. -/
def largeBase (a : ℝ) (p : ℕ) : ℝ :=
  1 + ((p:ℝ)^(E.gam*a) - 1)*((p:ℝ)^E.level p)⁻¹/(1 - (p:ℝ)^(E.gam*a-1))

/-- V_p for p > P_s. -/
def largeFactor (θ a : ℝ) (p : ℕ) : ℝ := 1 + (E.largeBase a p*Real.exp θ - 1)/p

/-- W(x) = exp(-d₀L(x) - TB(x)). -/
def spatial (x : ℝ) : ℝ := Real.exp (-E.d0*E.L x - E.T*E.B x)

/-- The primes up to P_s. -/
def smallPrimes : Finset ℕ := (Icc 1 E.Ps).filter Nat.Prime

/-- Z₀. -/
def volume (θ a : ℕ → ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), E.spatial x * ∏ p ∈ E.smallPrimes, E.smallFactor (θ p) (a p) p x

/-- R_p^*. -/
def residual (θ a : ℝ) (p : ℕ) : ℝ := max 0 (E.low1 p*a^2 - θ*a)

/-- The conditions on a row in (27), with the ranges of the parameters. -/
structure Valid (a : ℕ → ℝ) : Prop where
  lam_mem : E.lam ∈ Set.Icc (0:ℝ) 0.7
  T_pos : 0 < E.T
  d0_gt : 1 < E.d0
  xi_mem : E.xi ∈ Set.Icc (0:ℝ) (1/2)
  ell_nonneg : 0 ≤ E.ell
  Y_mem : E.Y ∈ Set.Icc 64 1024
  Ps_mem : E.Ps ∈ Set.Icc 11 300
  den_pos : 0 < E.lam + E.B E.x0
  base_nonneg : 0 ≤ E.base
  mid_le : 0.732*(1 + E.gam/E.T*Real.log (4/1.9)) ≤ 1
  cap_nonneg : ∀ p, p.Prime → 0 ≤ a p
  cap_lt : ∀ p, p.Prime → E.gam*a p < 1

/-- An upper bound on Ω_p(s): for each mass q on the multiples of p some tilt gives at most ω. -/
def OmegaLe (a s : ℝ) (p : ℕ) (ω : ℝ) : Prop :=
  ∀ q ∈ Set.Icc 0 a, ∃ θ, 0 ≤ θ ∧
    E.full p 1*q^2 - q*θ + s*Real.log (E.largeFactor θ a p) ≤ ω

/-- The penalty Π_u = B(u/N) - E_u. -/
def penalty (N : ℝ) (e : ℕ → ℝ) (u : ℕ) : ℝ :=
  E.B (u/N) - selectionDiscount N E.x0 E.ell E.reserve E.smallPrimes e u

end EulerParams

/-- The consequences (25) of the profile bounds for an edge weight on the high integers. -/
structure EdgeBounds (N : ℝ) (f : ℕ → ℕ → ℝ) (S : Finset ℕ) : Prop where
  nonneg : ∀ u ∈ S, ∀ v ∈ S, 0 ≤ f u v
  le_one : ∀ u ∈ S, ∀ v ∈ S, f u v ≤ 1
  gcd_two : ∀ u ∈ S, ∀ v ∈ S, 0 < f u v → 2 ≤ u.gcd v
  near : ∀ u ∈ S, ∀ v ∈ S, 0 < f u v → (max u v : ℕ)/N < 4*(u.gcd v)
  middle : ∀ u ∈ S, ∀ v ∈ S, 1.9*(u.gcd v) ≤ (max u v : ℕ)/N → f u v ≤ 0.732

end LonelyRunner.Gain55
