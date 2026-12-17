module

public import Gain55.PairingQuadrature

@[expose] public section

/-!
Shared definitions for §§3, 5, 6 and 9. A profile table lists ordinates in millionths
at the equally spaced knots 2i/k of [0,2]. The kernels take the reduced coordinates
x = w/(Ng), y = v/(Ng) of a primary speed v and a partner w.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Profiles from tables -/

/-- The number of linear pieces. -/
def tablePieces (a : List ℕ) : ℕ := a.length - 1

/-- The increment on piece i, as a real number in units of one. -/
def tableStep (a : List ℕ) (i : ℕ) : ℝ := ((a.getD (i+1) 0 : ℝ) - a.getD i 0)/1000000

/-- Linear interpolation of the table at the knots 2i/k, constant outside [0,2]. -/
def tableProfile (a : List ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (tablePieces a), tableStep a i * max 0 (min 1 (tablePieces a * t/2 - i))

/-- The mass F(2) of a table. -/
def tableMass (a : List ℕ) : ℝ := (a.getD (tablePieces a) 0 : ℝ)/1000000

/-- The checks on a table: it has a piece, starts at zero, increases and has positive mass. -/
def TableValid (a : List ℕ) : Prop :=
  0 < tablePieces a ∧ a.getD 0 0 = 0 ∧ 0 < a.getD (tablePieces a) 0 ∧
    ∀ i < tablePieces a, a.getD i 0 ≤ a.getD (i+1) 0

instance (a : List ℕ) : Decidable (TableValid a) := by unfold TableValid; infer_instance

/-! ### Row kernels -/

/-- The symmetric kernel K of a profile of mass one, for the test with parameter r. -/
def kernelK (F : ℝ → ℝ) (r x y : ℝ) : ℝ := (pairingR F 1 r x y + pairingR F 1 r y x)/2

/-- The symmetric kernel K⁺. The row of the slower speed omits the linear term. -/
def kernelKPlus (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x ≤ y then (pairingR F 1 1 x y + pairingRPlus F y x)/2
  else (pairingR F 1 1 y x + pairingRPlus F x y)/2

/-- The row of the second test of (4): the partner w is slower exactly when x < y. -/
def rowSlower (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if x ≤ y then pairingR F 1 1 x y else pairingRPlus F x y

/-- A joint row at a primary speed whose p-valuation is at most that of the partner. -/
def jointRo (B E : ℝ → ℝ) (β ε r x y : ℝ) : ℝ := pairingR B β r x y + pairingR E ε r x y

/-- A joint row at a primary speed of strictly larger p-valuation than the partner. -/
def jointRz (p : ℕ) (B E : ℝ → ℝ) (β ε r x y : ℝ) : ℝ :=
  pairingR B β r (x/p) (y/p) +
    (p*pairingR E ε r x y - pairingR E ε r (x/p) (y/p))/((p:ℝ)-1)

/-- φ(a) = {a}(1-{a}) from (2). -/
def fractPhi (a : ℝ) : ℝ := Int.fract a * (1 - Int.fract a)

/-- d_p(t) = pφ(t) - φ(pt) from (9). -/
def shiftD (p : ℕ) (t : ℝ) : ℝ := p*fractPhi t - fractPhi (p*t)

/-- The remainder of a prime shift in (9), with A = (x+y)/2 and B = |x-y|/2. -/
def shiftKernel (p : ℕ) (x y : ℝ) : ℝ :=
  (shiftD p (|x-y|/2) - shiftD p ((x+y)/2))/(p*((p:ℝ)-1)*x*y)

/-- A double sum of a kernel over ordered pairs, primary speeds in A and partners in B,
divided by N². -/
def kernelSum (N : ℝ) (K : ℝ → ℝ → ℝ) (A B : Finset ℕ) : ℝ :=
  (∑ v ∈ A, ∑ w ∈ B, K (pairingX N v w) (pairingY N v w))/N^2

/-- The common allowance Δ for transported errors and multiples of δ. -/
def pairingAllowance : ℝ := 0.000005

/-- The reverse pair exchanges the coordinates. -/
theorem pairing_swap (N : ℝ) (v w : ℕ) :
    pairingX N w v = pairingY N v w ∧ pairingY N w v = pairingX N v w := by
  unfold pairingX pairingY
  rw [Nat.gcd_comm w v]
  exact ⟨rfl, rfl⟩

theorem kernelK_symm (F : ℝ → ℝ) (r x y : ℝ) : kernelK F r x y = kernelK F r y x := by
  unfold kernelK; ring

theorem kernelKPlus_symm (F : ℝ → ℝ) {x y : ℝ} (h : x ≠ y) :
    kernelKPlus F x y = kernelKPlus F y x := by
  unfold kernelKPlus
  rcases lt_or_gt_of_ne h with h|h
  · rw [ite_eq_left h.le, ite_eq_right (not_le.mpr h)]
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h.le]

/-! ### Facts about tables -/

theorem tableStep_nonneg {a : List ℕ} (h : TableValid a) {i : ℕ} (hi : i < tablePieces a) :
    0 ≤ tableStep a i := by
  have : (a.getD i 0 : ℝ) ≤ a.getD (i+1) 0 := by exact_mod_cast h.2.2.2 i hi
  exact div_nonneg (by linarith) (by norm_num)

theorem tableMass_pos {a : List ℕ} (h : TableValid a) : 0 < tableMass a :=
  div_pos (by exact_mod_cast h.2.2.1) (by norm_num)

theorem tableStep_sum {a : List ℕ} (h0 : a.getD 0 0 = 0) (m : ℕ) :
    ∑ i ∈ range m, tableStep a i = (a.getD m 0 : ℝ)/1000000 := by
  unfold tableStep
  rw [← sum_div, sum_range_sub (fun i => (a.getD i 0 : ℝ)), h0, Nat.cast_zero, sub_zero]

end LonelyRunner.Gain55
