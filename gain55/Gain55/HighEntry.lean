module

public import Gain55.HighGraph
public import Gain55.HighMass
public import Gain55.PrimeCapRows

@[expose] public section

/-!
The results of Sections 2 through 6 combined: (26), (29) and (30) for one selected set, with the
prime caps of the strip containing J. The numerical inputs are (6), (7), (16), (18), (20a), (20b)
and the comparison (28) for one column of (20b).
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {G Y Ps : ℕ}

/-- (26), both parts, (29) and (30) for the same weights and the same selected set. -/
theorem Almost.selection_with_caps (H : Almost n V) (HG : Core n V G)
    (hM : MainBounds mainF) (hA : AuxBounds auxF) (hL : LatticeBounds mainF auxF)
    (hs : ∀ t ∈ jointTables, t.Bounds) (hl : ∀ t ∈ largeTables, t.Bounds) {J₀ J₁ : ℕ}
    (h₀ : J₀ ∈ capStarts) (hJ₀ : (J₀:ℝ)/1000000 ≤ J n V) (hJ₁ : J n V ≤ (J₁:ℝ)/1000000)
    (hPs : 11 ≤ Ps) (hY : 64 ≤ Y) {ℓ₀ lam b₀ : ℝ} (h0 : 0 ≤ ℓ₀) (hl₀ : ℓ₀ ≤ lowMass n V G)
    {c : ℝ × ℝ} (hc : c ∈ mixedColumns) (hb : 0 < b₀)
    (hden : 0 < lam + selectionProfile ℓ₀ (cutoffRho Y Ps) (1.9*Y))
    (h28 : b₀ ≤ (highMass n V G - coreCost n V G)^2 -
      graphLoss (J n V) (lowMass n V G) (excMass n V G) c.1 c.2 -
        lam*(highMass n V G - coreCost n V G)) :
    ∃ w S, HighSelection n V G Y Ps ℓ₀ lam
      (graphLoss (J n V) (lowMass n V G) (excMass n V G) c.1 c.2) b₀ w S ∧
      ∀ p : ℕ, p.Prime → selMass n w (mult p S) + (if p ≤ Ps then lowPrimeMass n V G p else 0) ≤
        stripCap J₀ J₁ p := by
  obtain ⟨w, S, h⟩ := H.high_selection HG hM hL hPs hY h0 hl₀
    (by linarith [(H.high_cutoffs HG hA hL).1]) hc hb hden h28
  exact ⟨w, S, h, fun p hp => H.strip_weighted_cap HG hs hl h₀ hJ₀ hJ₁ h.subset
    (fun u hu => h.le_weight u (h.subset hu)) Ps hp⟩

end LonelyRunner.Gain55
