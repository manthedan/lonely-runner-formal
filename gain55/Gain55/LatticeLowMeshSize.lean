module

import all Mathlib.Data.List.Sort
public import Gain55.LatticeLow
public import Gain55.LatticeLowMeshData
public import Gain55.LatticeLowMeshSizeA

@[expose] public section

/-!
The estimate (20a) at the sizes 329 ≤ m ≤ 632, checked in the kernel with the certificate of
`LatticeLowMeshSizeA`. The sizes 9 ≤ m ≤ 23 are those of *finite(m)* in gain55/low.cpp. Together
with `LatticeLowMeshData` this proves (20a) for every m ≥ 9, and neither `LowFinite` nor
`LowContinuous` is needed.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

private theorem sizeData_d :
    treeRun sizeMesh sizeData 48 (meshScan 72 48 287819586 329 102) = 0 := by
  decide +kernel

private theorem sizeData_e :
    treeRun sizeMesh sizeData 48 (meshScan 72 48 287819586 431 101) = 0 := by
  decide +kernel

private theorem sizeData_f :
    treeRun sizeMesh sizeData 48 (meshScan 72 48 287819586 532 101) = 0 := by
  decide +kernel

/-- The estimate (20a) at the sizes 24 ≤ m ≤ 632, from the cap in (7) alone. -/
theorem low_size (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001)
    {m : ℕ} (h₁ : 24 ≤ m) (h₂ : m ≤ 632) {N : ℝ} (hN : N = m/1.055) {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 := by
  obtain h|h|h|h : m ≤ 328 ∨ 329 ≤ m ∧ m < 431 ∨ 431 ≤ m ∧ m < 532 ∨ 532 ≤ m := by omega
  · exact low_size_first hcap h₁ h hN hL hs
  · exact low_size_of hcap sizeData_d (by omega) (by omega) (by omega) hN hL hs
  · exact low_size_of hcap sizeData_e (by omega) (by omega) (by omega) hN hL hs
  · exact low_size_of hcap sizeData_f (by omega) (by omega) (by omega) hN hL hs

/-- The inequality of `LowFinite` at the sizes between `lowFinite_small` and `low_size`. -/
theorem lowFinite_next : ∀ m ∈ Finset.Icc 21 23, LowFiniteAt m := by decide +kernel

/-- The estimate (20a) for every m ≥ 9, the field `low` of `LatticeBounds`. There is no
hypothesis on a computation. From (7) only the cap on K⁺ is used. -/
theorem lattice_low_kernel (hA : AuxBounds auxF) :
    ∀ (m : ℕ) (N : ℝ) (L : Finset ℕ) (a : ℕ → ℝ), 9 ≤ m → N = m/1.055 →
      (∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1) → (∑ u ∈ L, a u)/N = 0.72 →
      (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
        0.403 := by
  intro m N L a hm hN hL hs
  obtain h|h|h|h : m ≤ 20 ∨ 21 ≤ m ∧ m ≤ 23 ∨ 24 ≤ m ∧ m ≤ 632 ∨ 633 ≤ m := by omega
  · exact low_finite (by omega) (lowFinite_small m (mem_Icc.mpr ⟨hm, h⟩)) hN hL hs
  · exact low_finite (by omega) (lowFinite_next m (mem_Icc.mpr h)) hN hL hs
  · exact low_size hA.kernel h.1 h.2 hN hL hs
  · refine low_scale hA.kernel ?_ hL hs
    have h' : (633:ℝ) ≤ m := by exact_mod_cast h
    rw [hN, le_div_iff₀ (by norm_num)]
    norm_num
    linarith

end LonelyRunner.Gain55
