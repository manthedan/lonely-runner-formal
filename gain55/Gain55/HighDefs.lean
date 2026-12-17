module

public import Gain55.ChargeTests
public import Gain55.ProfileData
public import Gain55.WeightedDivisibility
public import Gain55.SelectionProfile
public import Gain55.Core

@[expose] public section

/-!
Shared statements for Section 6. The profile bounds (6) and (7) and the lattice estimates
(20a), (20b) are recorded here as propositions, to be used as explicit hypotheses. The masses
h, ℓ and z are those of the high quotients, the low quotients and the exceptional speeds.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

/-! ### Numerical inputs -/

/-- The bounds (6) on a main profile, for 0 < x ≤ y. -/
structure MainBounds (F : ℝ → ℝ) : Prop where
  kernel : ∀ x y, 0 < x → x ≤ y → kernelK F 1 x y ≤ 1.0004
  row : ∀ x y, 0 < x → x ≤ y → pairingR F 1 1 x y ≤ 1.0004
  reverse : ∀ x y, 0 < x → x ≤ y → pairingR F 1 1 y x ≤ 1.475
  far : ∀ x y, 0 < x → x ≤ y → 4/3 ≤ x ∨ 4 ≤ y → kernelK F 1 x y ≤ 0.627
  middle : ∀ x y, 0 < x → x ≤ y → 1.9 ≤ y → kernelK F 1 x y ≤ 0.90
  near : ∀ x y, 0 < x → x ≤ y → y ≤ 2/3 → kernelK F 1 x y ≤ 0.55
  mixed : ∀ x y, 0 < x → x ≤ 4/3 → 2 ≤ y → pairingR F 1 1 x y ≤ 0.40

/-- The bounds (7) on an auxiliary profile, for 0 < x ≤ y. -/
structure AuxBounds (F : ℝ → ℝ) : Prop where
  kernel : ∀ x y, 0 < x → x ≤ y → kernelKPlus F x y ≤ 1.001
  row : ∀ x y, 0 < x → x ≤ y → pairingR F 1 1 x y ≤ 1.001
  reverse : ∀ x y, 0 < x → x ≤ y → pairingRPlus F y x ≤ 1.38
  mixed : ∀ x y, 0 < x → x ≤ 4/3 → 2 ≤ y → pairingR F 1 1 x y ≤ 0.58

/-- The columns (r₀, e) of (20b). -/
def mixedColumns : List (ℝ × ℝ) := [(0.55, 0.010), (0.60, 0.0045), (0.65, 0.0016), (0.70, 0.0003)]

/-- The estimates (20a) and (20b) at the scales N = m/1.055 with m ≥ 9 speeds, for distinct
positive integers on the two sides of the cutoff 4N/3. -/
structure LatticeBounds (F A : ℝ → ℝ) : Prop where
  low : ∀ (m : ℕ) (N : ℝ) (L : Finset ℕ) (a : ℕ → ℝ), 9 ≤ m → N = m/1.055 →
    (∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1) → (∑ u ∈ L, a u)/N = 0.72 →
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus A (pairingX N u w) (pairingY N u w))/N^2 ≤ 0.403
  mixed : ∀ (m : ℕ) (N : ℝ) (U L : Finset ℕ), 9 ≤ m → N = m/1.055 →
    (∀ u ∈ U, 4*N/3 < (u:ℝ)) → (∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) → ∀ c ∈ mixedColumns,
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR F 1 1 (pairingX N u w) (pairingY N u w) - c.1))/N^2 ≤
      c.2 + 0.05/N
  auxMixed : ∀ (m : ℕ) (N : ℝ) (U L : Finset ℕ), 9 ≤ m → N = m/1.055 →
    (∀ u ∈ U, 4*N/3 < (u:ℝ)) → (∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) →
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR A 1 1 (pairingX N u w) (pairingY N u w) - 0.58))/N^2 ≤
      0.0075 + 0.05/N

/-- The profile F of the main test and the profile of the auxiliary test. -/
def mainF : ℝ → ℝ := tableProfile mainTable
def auxF : ℝ → ℝ := tableProfile auxTable

/-! ### Masses and scales -/

variable {n : ℝ} {V : Finset ℕ} {G : ℕ}

/-- h, the mass of the high regular speeds. -/
def highMass (n : ℝ) (V : Finset ℕ) (G : ℕ) : ℝ := fracN n (highQuotients n V G)

/-- ℓ, the mass of the low regular speeds. -/
def lowMass (n : ℝ) (V : Finset ℕ) (G : ℕ) : ℝ := fracN n (lowQuotients n V G)

/-- z, the mass of the exceptional speeds. -/
def excMass (n : ℝ) (V : Finset ℕ) (G : ℕ) : ℝ := fracN n (exc G V)

/-- C₀ of (11). -/
def coreCost (n : ℝ) (V : Finset ℕ) (G : ℕ) : ℝ := 0.110001 - J n V - 0.874*excMass n V G

/-- C_L, the charge of the low regular speeds. -/
def lowCost (n : ℝ) (V : Finset ℕ) (G : ℕ) : ℝ := ∑ w ∈ lowQuotients n V G, row n V (G*w)

/-- The scale is m/1.055 for the number m ≥ 9 of speeds, as in LatticeBounds. -/
theorem Almost.card_scale (H : Almost n V) : 9 ≤ V.card ∧ n = V.card/1.055 := by
  have hm := H.mass
  rw [fracN, div_eq_iff H.nz.ne'] at hm
  refine ⟨?_, by rw [hm]; ring⟩
  by_contra! h
  have : (V.card:ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp h
  linarith [H.large]

theorem quotient_split (n : ℝ) (V : Finset ℕ) (G : ℕ) :
    Disjoint (highQuotients n V G) (lowQuotients n V G) ∧
      highQuotients n V G ∪ lowQuotients n V G = regularQuotients V G := by
  constructor
  · refine disjoint_left.mpr fun u hu hl => ?_
    exact absurd (mem_filter.mp hl).2 (not_le.mpr (mem_filter.mp hu).2)
  · ext u
    simp only [highQuotients, lowQuotients, mem_union, mem_filter, ← and_or_left, lt_or_ge,
      and_true]

/-- h + ℓ = μ - z. -/
theorem Almost.high_low (H : Almost n V) (G : ℕ) :
    highMass n V G + lowMass n V G = 1.055 - excMass n V G := by
  have hinj : Set.InjOn (fun v => v/G) (↑(mult G V) : Set ℕ) := by
    intro v hv w hw h
    have hv' := (mem_filter.mp (mem_coe.mp hv)).2
    have hw' := (mem_filter.mp (mem_coe.mp hw)).2
    rw [← Nat.mul_div_cancel' hv', ← Nat.mul_div_cancel' hw']
    exact congrArg (G * ·) h
  have hc : (regularQuotients V G).card = (mult G V).card := card_image_of_injOn hinj
  obtain ⟨hd, hu⟩ := quotient_split n V G
  have h := split_frac n G V
  rw [H.mass] at h
  unfold highMass lowMass excMass
  have hs : fracN n (highQuotients n V G) + fracN n (lowQuotients n V G) = fracN n (mult G V) := by
    unfold fracN
    rw [← add_div, ← Nat.cast_add, ← card_union_of_disjoint hd, hu, hc]
  linarith

/-- The regular quotients are positive, and their multiples by G are speeds. -/
theorem Almost.quotient_pos (H : Almost n V) {u : ℕ} (hu : u ∈ regularQuotients V G) :
    0 < u ∧ G*u ∈ V := by
  have h := regularQuotients_mem hu
  exact ⟨Nat.pos_of_mul_pos_left (H.pos _ h), h⟩

/-- The reduced coordinates do not change when both speeds are divided by G. -/
theorem pairing_scale {n : ℝ} (hG : 0 < G) (u w : ℕ) :
    pairingX n (G*u) (G*w) = pairingX n u w ∧ pairingY n (G*u) (G*w) = pairingY n u w := by
  have hG' : (G:ℝ) ≠ 0 := by exact_mod_cast hG.ne'
  unfold pairingX pairingY
  rw [Nat.gcd_mul_left]
  push_cast
  constructor <;> rw [mul_left_comm, mul_div_mul_left _ _ hG']

/-! ### The graph on the high integers -/

/-- The edge weight f = (K - 0.627)₊/κ with κ = 0.3734. -/
def highEdge (F : ℝ → ℝ) (N : ℝ) (u u' : ℕ) : ℝ :=
  max 0 (kernelK F 1 (pairingX N u u') (pairingY N u u') - 0.627)/0.3734

/-- ρ = 4/(3(P_*+1)) with P_* = min(P_s, ⌊0.95Y⌋). -/
def cutoffRho (Y Ps : ℕ) : ℝ := 4/(3*((min Ps ⌊0.95*(Y:ℝ)⌋₊ : ℕ)+1))

/-- Π_u = B(u/N) - E_u of (24), with x₀ = 1.9Y. -/
def highPenalty (n : ℝ) (V : Finset ℕ) (G Y Ps : ℕ) (ℓ₀ : ℝ) (u : ℕ) : ℝ :=
  selectionProfile ℓ₀ (cutoffRho Y Ps) (u/n) -
    selectionDiscount n (1.9*Y) ℓ₀ (cutoffRho Y Ps) ((range (Ps+1)).filter Nat.Prime)
      (lowPrimeMass n V G) u

/-- 𝓓/κ of (28) for the column (r₀, e). The maximum defining A_* is one of these. -/
def graphLoss (J ℓ z r₀ e : ℝ) : ℝ :=
  ((1.055-z-ℓ)*(0.055422+0.4746*z) + (0.110001 - J - 0.874*z) + 0.000005 -
    ((1.0004-r₀)*(1.055-z-ℓ)*ℓ - e))/0.3734

end LonelyRunner.Gain55
