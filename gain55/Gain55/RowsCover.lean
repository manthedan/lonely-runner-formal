module

public import Gain55.RowsGeometry
public import Gain55.RowsValid

@[expose] public section

/-!
The rows of the parameter file, collected: every point (J, ℓ) of the domain of Section 8, with an
exceptional mass z as in (22), lies in a row with (27), (28), (29) and the comparisons at 2048.
Nine rows have an empty interval in (29). They are excluded by the mass s of a selection, so the
exclusion is stated for each such s.
-/

noncomputable section
namespace LonelyRunner.Gain55

/-- The primes up to the largest P_s, for the order of the tilts. -/
def rowPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
   101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

theorem mem_rowPrimes : ∀ p ≤ 173, p ∈ rowPrimes ↔ p.Prime := by decide +kernel

/-- A row that is not excluded has one tilt, at most 15, for each prime p ≤ P_s. -/
theorem boxRows_tilts : ∀ r ∈ boxRows, r.Ps ≤ 173 ∧
    (r.Excluded ∧ r.theta = [] ∨ ¬ r.Excluded ∧
      r.theta.length = (rowPrimes.filter (· ≤ r.Ps)).length ∧ ∀ t ∈ r.theta, t ≤ 15000) := by
  decide +kernel

/-- Exactly nine rows are excluded. -/
theorem boxRows_excluded : (boxRows.filter fun r => r.Excluded).map BoxRow.line =
    [180, 292, 382, 423, 446, 458, 459, 471, 472] := by decide +kernel

/-- What a row provides at a point (J, ℓ) of its rectangle with exceptional mass z. -/
structure BoxRow.Facts (r : BoxRow) (J l z : ℝ) : Prop where
  /-- (J, ℓ) lies in the rectangle. -/
  contains : r.box.Contains J l
  /-- The caps at 2, 3, 5 and 7 are tabulated at J₀. -/
  start : r.jLo ∈ capStarts
  /-- 0 < m and λ/2 < m. -/
  mass_pos : 0 < rowMass J l z
  mass_gt : r.params.lam/2 < rowMass J l z
  /-- Display (28) with b₀ > 0. -/
  b0_pos : (0:ℝ) < r.b0/1000000
  lower : ∃ c ∈ mixedColumns, (r.b0:ℝ)/1000000 ≤
    (rowMass J l z)^2 - r.params.lam*rowMass J l z - graphLoss J l z c.1 c.2
  /-- Display (27) at every prime. -/
  valid : r.params.Valid r.cap
  /-- The comparisons at 2048, with a common cap for the larger primes. -/
  tail : EulerTailOK r.params r.tailCap
  cap_le : ∀ p, 2048 < p → r.cap p ≤ r.tailCap
  /-- Display (29): a mass s as there lies in [sLo, sHi] ⊆ [0, 1], and the row is not excluded. -/
  mass : ∀ s, 0 ≤ s → (r.b0:ℝ)/1000000 ≤ s^2 - r.params.lam*s → s ≤ rowMass J l z →
    ¬ r.Excluded ∧ (r.sLo:ℝ)/1000000 ≤ s ∧ s ≤ (r.sHi:ℝ)/1000000
  sHi_le : (r.sHi:ℝ)/1000000 ≤ 1

/-- The facts for one row of the file. -/
theorem BoxRow.facts {r : BoxRow} (hr : r ∈ boxRows) {J l z : ℝ} (hb : r.box.Contains J l)
    (hz : 0 ≤ z) (hz' : z < 0.126)
    (hf : 0 < l → 1.055 - l - (0.056055*(1.055-l) + 0.0625 + 0.000005)/(0.421*l) ≤ z) :
    r.Facts J l z where
  contains := hb
  start := capStarts_boxes _ (boxRows_mem r hr)
  mass_pos := (r.mass_pos hr hb hz').1
  mass_gt := (r.mass_pos hr hb hz').2
  b0_pos := r.b0_pos hr
  lower := r.lower_bound hr hb hz hz' hf
  valid := r.valid hr
  tail := r.tailOK hr
  cap_le := fun _ hp => r.cap_le_tailCap hp
  mass := fun _ hs h hm => ⟨r.not_excluded hr hb hz hs h hm, r.mass_interval hr hb hz hs h hm⟩
  sHi_le := r.sHi_le hr

/-- Section 8: (27), (28), (29) and the comparisons at 2048 hold on some row at every (J, ℓ) in
[0, 0.055] × [0, 0.46], for 0 ≤ z < 0.126 subject to the first bound in (22). -/
theorem rows_cover {J l z : ℝ} (hJ : 0 ≤ J) (hJ' : J ≤ 0.055) (hl : 0 ≤ l) (hl' : l ≤ 0.46)
    (hz : 0 ≤ z) (hz' : z < 0.126)
    (hf : 0 < l → 1.055 - l - (0.056055*(1.055-l) + 0.0625 + 0.000005)/(0.421*l) ≤ z) :
    ∃ r ∈ boxRows, r.Facts J l z := by
  obtain ⟨r, hr, hb⟩ := boxRows_cover hJ hJ' hl hl'
  exact ⟨r, hr, BoxRow.facts hr hb hz hz' hf⟩

end LonelyRunner.Gain55
