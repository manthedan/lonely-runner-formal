module

public import Gain55.ArrangeCaps
public import Gain55.ArrangeMain
public import Gain55.HighEntry
public import Gain55.LatticeLowMeshSize
public import Gain55.LatticeMixedSize
public import Gain55.RowsCover
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

/-! Reduction to a selection on one of the parameter rows. Comparison.lean
proves the required row comparison using (34), (35) and the scalar bounds. -/

open MeasureTheory Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ}

/-- The second inequality of (26) at every prime, for the caps of the strip containing J. -/
theorem Almost.weighted_caps {G : ℕ} (H : Almost n V) (HG : Core n V G) {J₀ J₁ : ℕ}
    (h₀ : J₀ ∈ capStarts) (hJ₀ : (J₀:ℝ)/1000000 ≤ J n V) (hJ₁ : J n V ≤ (J₁:ℝ)/1000000)
    {S : Finset ℕ} (hS : S ⊆ highQuotients n V G) {w : ℕ → ℝ}
    (hw : ∀ u ∈ S, w u ≤ weight n V (G*u)) (cutoff : ℕ) {p : ℕ} (hp : p.Prime) :
    selMass n w (mult p S) + (if p ≤ cutoff then lowPrimeMass n V G p else 0) ≤
      stripCap J₀ J₁ p :=
  H.strip_weighted_cap HG jointBounds largeBounds h₀ hJ₀ hJ₁ hS hw cutoff hp

/-- The lattice estimates (20a) and (20b) for every size. -/
theorem latticeBounds : LatticeBounds mainF auxF :=
  latticeBounds_of_low_all mainBounds auxBounds (lattice_low_kernel auxBounds)

/-- What Sections 2 to 6 and the choice of a row provide for a putative counterexample: weights w
on the high integers and a selected set S with (26), (29) and (30), the caps α_p of the row, its
parameters with (27), and the mass s of S in the interval of the row. -/
structure RowSelection (n : ℝ) (V : Finset ℕ) (G : ℕ) (r : BoxRow) (c : ℝ × ℝ) (w : ℕ → ℝ)
    (S : Finset ℕ) : Prop where
  almost : Almost n V
  core : Core n V G
  facts : r.Facts (J n V) (lowMass n V G) (excMass n V G)
  included : ¬ r.Excluded
  column : c ∈ mixedColumns
  selection : HighSelection n V G r.Y r.Ps r.params.ell r.params.lam
    (graphLoss (J n V) (lowMass n V G) (excMass n V G) c.1 c.2) (r.b0/1000000) w S
  caps : ∀ p : ℕ, p.Prime →
    selMass n w (mult p S) + (if p ≤ r.Ps then lowPrimeMass n V G p else 0) ≤ r.cap p
  mass : (r.sLo:ℝ)/1000000 ≤ selMass n w S ∧ selMass n w S ≤ (r.sHi:ℝ)/1000000

/-- The remaining step: no selection exists on any of the 463 rows that are not excluded. The paper
derives this from (31) to (35) and the numerical comparisons of Section 8. `rowComparison_of` in
Comparison.lean derives it from (34). -/
def RowComparison : Prop :=
  ∀ (n : ℝ) (V : Finset ℕ) (G : ℕ) (c : ℝ × ℝ) (w : ℕ → ℝ) (S : Finset ℕ), ∀ r ∈ boxRows,
    ¬ RowSelection n V G r c w S

/-- The two forms of ρ agree. -/
theorem cutoffRho_eq (E : EulerParams) : cutoffRho E.Y E.Ps = E.reserve := by
  have h : ⌊0.95*(E.Y:ℝ)⌋₊ = 19*E.Y/20 := by
    rw [show 0.95*(E.Y:ℝ) = ((19*E.Y : ℕ):ℝ)/((20 : ℕ):ℝ) by push_cast; ring, Nat.floor_div_eq_div]
  rw [cutoffRho, EulerParams.reserve, h]

/-- A putative counterexample gives a selection on one of the rows. -/
theorem Almost.row_selection (H : Almost n V) :
    ∃ G c w S, ∃ r ∈ boxRows, RowSelection n V G r c w S := by
  obtain ⟨G, HG⟩ := H.core
  obtain ⟨_, hl, hz⟩ := H.highMass_nonneg G
  have hcut := (H.high_cutoffs HG auxBounds latticeBounds).2
  have hJ := H.J_bounds
  obtain ⟨r, hr, F⟩ := rows_cover hJ.1 hJ.2.1 hl hcut.le hz HG.small fun h => by
    have h' := H.exc_lower HG auxBounds latticeBounds h
    rwa [add_assoc (_ : ℝ) 0.055 0.0075, show (0.055:ℝ) + 0.0075 = 0.0625 by norm_num] at h'
  obtain ⟨c, hc, hb⟩ := F.lower
  have hm : highMass n V G - coreCost n V G = rowMass (J n V) (lowMass n V G) (excMass n V G) := by
    rw [rowMass, coreCost]
    linarith [H.high_low G]
  have hY := F.valid.Y_mem
  have hP := F.valid.Ps_mem
  have hden := F.valid.den_pos
  rw [EulerParams.B, ← cutoffRho_eq] at hden
  obtain ⟨hb₁, hb₂, hb₃, -⟩ := F.contains
  obtain ⟨w, S, hs, hcap⟩ := H.selection_with_caps HG mainBounds auxBounds latticeBounds jointBounds
    largeBounds F.start hb₁ hb₂ hP.1 hY.1 F.valid.ell_nonneg hb₃ hc F.b0_pos hden (by
      rw [hm]; linarith)
  have hmass := F.mass _ hs.mass_pos.le hs.square (by
    rw [rowMass_eq]; linarith [hs.mass_le])
  exact ⟨G, c, w, S, r, hr, H, HG, F, hmass.1, hc, hs, hcap, hmass.2⟩

/-- The general bound, assuming `RowComparison`. -/
theorem general_of_comparison (C : RowComparison) (h2 : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    1/100000000000000 <
      volume.real {t ∈ Set.Icc (0:ℝ) 1 | ∀ v ∈ V,
        211/(400*V.card) < |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)|} := by
  by_contra! h
  obtain ⟨G, c, w, S, r, hr, hs⟩ := (almost_of_small h2 hp h).row_selection
  exact C _ V G c w S r hr hs

end LonelyRunner.Gain55
