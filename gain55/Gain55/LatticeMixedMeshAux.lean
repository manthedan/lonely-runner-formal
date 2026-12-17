module

public import Gain55.LatticeMixedMesh

@[expose] public section

/-!
Kernel proof of the auxiliary column of `MixedContinuous`, and the full comparison. With it the
bounds for mixed pairs depend only on the finite comparison `MixedFinite`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The auxiliary table in one number, 20 bits per entry. -/
def mixPackAux : ℕ := 1461503008423783475808891208136027505420739203364290560

theorem mixPack_aux : MixTable auxTable ∧ MixPacked auxTable mixPackAux 4 := by
  decide +kernel

private theorem mAux_1_0 :
    MixCheck mixPackAux 4 58000 1 16800 1403 0 952 1 187564284 := by decide +kernel

private theorem mAux_1_952 :
    MixCheck mixPackAux 4 58000 1 16800 1403 952 1120 1 441136784 := by decide +kernel

private theorem mAux_1_1120 :
    MixCheck mixPackAux 4 58000 1 16800 1403 1120 1344 1 698722544 := by decide +kernel

private theorem mAux_1_1344 :
    MixCheck mixPackAux 4 58000 1 16800 1403 1344 2802 1 384054228 := by decide +kernel

private theorem mAux_2_0 :
    MixCheck mixPackAux 4 58000 2 8400 2803 0 952 1 187564284 := by decide +kernel

private theorem mAux_2_952 :
    MixCheck mixPackAux 4 58000 2 8400 2803 952 1096 1 379378364 := by decide +kernel

private theorem mAux_2_1096 :
    MixCheck mixPackAux 4 58000 2 8400 2803 1096 1200 1 510953924 := by decide +kernel

private theorem mAux_2_1200 :
    MixCheck mixPackAux 4 58000 2 8400 2803 1200 1280 1 595346020 := by decide +kernel

private theorem mAux_2_1280 :
    MixCheck mixPackAux 4 58000 2 8400 2803 1280 1344 1 650326552 := by decide +kernel

private theorem mAux_2_1344 :
    MixCheck mixPackAux 4 58000 2 8400 2803 1344 1402 1 763051204 := by decide +kernel

private theorem mAux_3_0 :
    MixCheck mixPackAux 4 58000 3 5600 3270 0 768 0 19616473 := by decide +kernel

private theorem mAux_3_768 :
    MixCheck mixPackAux 4 58000 3 5600 3270 768 840 0 36002065 := by decide +kernel

private theorem mAux_3_840 :
    MixCheck mixPackAux 4 58000 3 5600 3270 840 896 0 50673663 := by decide +kernel

private theorem mAux_3_896 :
    MixCheck mixPackAux 4 58000 3 5600 3270 896 935 0 50465353 := by decide +kernel

private theorem mAux_4_0 :
    MixCheck mixPackAux 4 58000 4 4200 3503 0 702 0 5318704 := by decide +kernel

theorem mixContinuous_Aux :
    mixContinuous ⟨auxTable,58000,750,4⟩ 2100 ≤ 4960174446 := by
  have e := mixContinuous_four (c := ⟨auxTable,58000,750,4⟩) rfl
  have e1_952 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 1)
    (by norm_num : 0 ≤ 952) (by norm_num : 952 ≤ 2802)
  have e1_1120 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 1)
    (by norm_num : 952 ≤ 1120) (by norm_num : 1120 ≤ 2802)
  have e1_1344 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 1)
    (by norm_num : 1120 ≤ 1344) (by norm_num : 1344 ≤ 2802)
  have e2_952 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 2)
    (by norm_num : 0 ≤ 952) (by norm_num : 952 ≤ 1402)
  have e2_1096 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 2)
    (by norm_num : 952 ≤ 1096) (by norm_num : 1096 ≤ 1402)
  have e2_1200 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 2)
    (by norm_num : 1096 ≤ 1200) (by norm_num : 1200 ≤ 1402)
  have e2_1280 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 2)
    (by norm_num : 1200 ≤ 1280) (by norm_num : 1280 ≤ 1402)
  have e2_1344 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 2)
    (by norm_num : 1280 ≤ 1344) (by norm_num : 1344 ≤ 1402)
  have e3_768 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 3)
    (by norm_num : 0 ≤ 768) (by norm_num : 768 ≤ 935)
  have e3_840 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 3)
    (by norm_num : 768 ≤ 840) (by norm_num : 840 ≤ 935)
  have e3_896 := mixStrip_split (d := ⟨auxTable,58000,750,4⟩) (g := 3)
    (by norm_num : 840 ≤ 896) (by norm_num : 896 ≤ 935)
  have h1_0 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_1_0
  have h1_952 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_1_952
  have h1_1120 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_1_1120
  have h1_1344 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_1_1344
  have h2_0 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_2_0
  have h2_952 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_2_952
  have h2_1096 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_2_1096
  have h2_1200 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_2_1200
  have h2_1280 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_2_1280
  have h2_1344 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_2_1344
  have h3_0 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_3_0
  have h3_768 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_3_768
  have h3_840 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_3_840
  have h3_896 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_3_896
  have h4_0 := mixStrip_tree ⟨auxTable,58000,750,4⟩ mixPack_aux mAux_4_0
  omega

/-- The continuous comparison of grids.cpp for mixed pairs at R = 2100, proved in the kernel. -/
theorem mixedContinuous : MixedContinuous := by
  have h₁ := mixContinuous_55
  have h₂ := mixContinuous_60
  have h₃ := mixContinuous_65
  have h₄ := mixContinuous_70
  have h₅ := mixContinuous_Aux
  intro c hc
  simp only [mixColumns, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega

/-- `LatticeBounds` from its field *low* (20a) and the finite comparison `MixedFinite`. -/
theorem latticeBounds_of_low (h : MixedFinite) (hF : MainBounds mainF) (hA : AuxBounds auxF)
    (low : ∀ (m : ℕ) (N : ℝ) (L : Finset ℕ) (a : ℕ → ℝ), 9 ≤ m → N = m/1.055 →
      (∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1) → (∑ u ∈ L, a u)/N = 0.72 →
      (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2
        ≤ 0.403) : LatticeBounds mainF auxF :=
  ⟨low, lattice_mixed h mixedContinuous hF, lattice_auxMixed h mixedContinuous hA⟩

end LonelyRunner.Gain55
