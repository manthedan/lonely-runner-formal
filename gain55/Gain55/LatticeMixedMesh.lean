module

public import Gain55.LatticeMixedTree
public import Gain55.LatticeMixed

@[expose] public section

/-!
Kernel proof of the four main columns of `MixedContinuous`, the comparison of grids.cpp at
R = 2100 for mixed pairs. Each theorem evaluates the block tree on one strip of rectangles.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The rectangles of gcd g with lo ≤ i < hi in the comparison at R = 2100. -/
def mixStrip (c : MixColumn) (g lo hi : ℕ) : ℕ :=
  ∑ i ∈ Ico lo hi, ∑ j ∈ range ((25223-16800/g)/6), mixSquare c 2100 g i j

theorem mixContinuous_strips (c : MixColumn) : mixContinuous c 2100 =
    ∑ g ∈ range c.rects, mixStrip c (g+1) 0 ((16800/(g+1)+14)/6) := by
  simp only [mixContinuous, mixSum_eq, mixStrip, range_eq_Ico, Nat.reduceMul, Nat.reduceAdd]

theorem mixStrip_split {d : MixColumn} {g a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    mixStrip d g a c = mixStrip d g a b + mixStrip d g b c :=
  (sum_Ico_consecutive _ h₁ h₂).symm

/-- The tree of a strip has value at most v. Here k = 8R/g and ny is the number of rows. -/
def MixCheck (B h fl g k ny lo hi stop v : ℕ) : Prop :=
  (16800/g = k ∧ 0 < k ∧ k ≤ 25200) ∧ ((25223-k)/6 = ny ∧ ny ≤ 4096 ∧ hi ≤ 4096) ∧
    Nat.ble (mixTree B h 12600 25200 50400 k fl stop lo hi ny 13 0 0) v = true

instance (B h fl g k ny lo hi stop v : ℕ) : Decidable (MixCheck B h fl g k ny lo hi stop v) := by
  unfold MixCheck; infer_instance

/-- A strip is bounded by the value of its tree. -/
theorem mixStrip_tree (c : MixColumn) {B h : ℕ} (hB : MixTable c.table ∧ MixPacked c.table B h)
    {g k ny lo hi stop v : ℕ} (H : MixCheck B h c.floor g k ny lo hi stop v) :
    mixStrip c g lo hi ≤ v := by
  obtain ⟨⟨rfl,hk0,hk1⟩,⟨rfl,hn,hh⟩,hv⟩ := H
  exact (mixStrip_le (R := 2100) (m := 12) hB.1 hB.2 (k := 16800/g) rfl hk0 hk1 (by omega) hh hn
    stop).trans (Nat.le_of_ble_eq_true hv)

theorem mixContinuous_seven {c : MixColumn} (h : c.rects = 7) : mixContinuous c 2100 =
    mixStrip c 1 0 2802 + mixStrip c 2 0 1402 + mixStrip c 3 0 935 + mixStrip c 4 0 702 +
      mixStrip c 5 0 562 + mixStrip c 6 0 469 + mixStrip c 7 0 402 := by
  rw [mixContinuous_strips, h]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, Nat.reduceDiv]

theorem mixContinuous_four {c : MixColumn} (h : c.rects = 4) : mixContinuous c 2100 =
    mixStrip c 1 0 2802 + mixStrip c 2 0 1402 + mixStrip c 3 0 935 + mixStrip c 4 0 702 := by
  rw [mixContinuous_strips, h]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceAdd, Nat.reduceDiv]

attribute [irreducible] mixStrip

/-- The main table in one number, 20 bits per entry. -/
def mixPackMain : ℕ :=
  0xf4240f3282f11eeed670e8670e1226d6d94c30beb6940abb449bc6c8212266634496242c63c10cb600000

theorem mixPack_main : MixTable mainTable ∧ MixPacked mainTable mixPackMain 8 := by
  decide +kernel

private theorem m55_1_0 :
    MixCheck mixPackMain 8 55000 1 16800 1403 0 2802 3 2599318976 := by decide +kernel

private theorem m55_2_0 :
    MixCheck mixPackMain 8 55000 2 8400 2803 0 1264 2 1904375040 := by decide +kernel

private theorem m55_2_1264 :
    MixCheck mixPackMain 8 55000 2 8400 2803 1264 1402 2 1478314192 := by decide +kernel

private theorem m55_3_0 :
    MixCheck mixPackMain 8 55000 3 5600 3270 0 935 3 385263104 := by decide +kernel

private theorem m55_4_0 :
    MixCheck mixPackMain 8 55000 4 4200 3503 0 702 3 69834944 := by decide +kernel

private theorem m55_5_0 :
    MixCheck mixPackMain 8 55000 5 3360 3643 0 562 3 14316928 := by decide +kernel

private theorem m55_6_0 :
    MixCheck mixPackMain 8 55000 6 2800 3737 0 469 3 2325376 := by decide +kernel

private theorem m55_7_0 :
    MixCheck mixPackMain 8 55000 7 2400 3803 0 402 3 164288 := by decide +kernel

theorem mixContinuous_55 :
    mixContinuous ⟨mainTable,55000,1000,7⟩ 2100 ≤ 6453912848 := by
  have e := mixContinuous_seven (c := ⟨mainTable,55000,1000,7⟩) rfl
  have e2_1264 := mixStrip_split (d := ⟨mainTable,55000,1000,7⟩) (g := 2)
    (by norm_num : 0 ≤ 1264) (by norm_num : 1264 ≤ 1402)
  have h1_0 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_1_0
  have h2_0 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_2_0
  have h2_1264 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_2_1264
  have h3_0 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_3_0
  have h4_0 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_4_0
  have h5_0 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_5_0
  have h6_0 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_6_0
  have h7_0 := mixStrip_tree ⟨mainTable,55000,1000,7⟩ mixPack_main m55_7_0
  omega

private theorem m60_1_0 :
    MixCheck mixPackMain 8 60000 1 16800 1403 0 2802 3 1159565696 := by decide +kernel

private theorem m60_2_0 :
    MixCheck mixPackMain 8 60000 2 8400 2803 0 1402 3 1750862656 := by decide +kernel

private theorem m60_3_0 :
    MixCheck mixPackMain 8 60000 3 5600 3270 0 935 3 57320704 := by decide +kernel

private theorem m60_4_0 :
    MixCheck mixPackMain 8 60000 4 4200 3503 0 702 3 23360 := by decide +kernel

private theorem m60_5_0 :
    MixCheck mixPackMain 8 60000 5 3360 3643 0 562 3 0 := by decide +kernel

private theorem m60_6_0 :
    MixCheck mixPackMain 8 60000 6 2800 3737 0 469 3 0 := by decide +kernel

private theorem m60_7_0 :
    MixCheck mixPackMain 8 60000 7 2400 3803 0 402 3 0 := by decide +kernel

theorem mixContinuous_60 :
    mixContinuous ⟨mainTable,60000,450,7⟩ 2100 ≤ 2967772416 := by
  have e := mixContinuous_seven (c := ⟨mainTable,60000,450,7⟩) rfl
  have h1_0 := mixStrip_tree ⟨mainTable,60000,450,7⟩ mixPack_main m60_1_0
  have h2_0 := mixStrip_tree ⟨mainTable,60000,450,7⟩ mixPack_main m60_2_0
  have h3_0 := mixStrip_tree ⟨mainTable,60000,450,7⟩ mixPack_main m60_3_0
  have h4_0 := mixStrip_tree ⟨mainTable,60000,450,7⟩ mixPack_main m60_4_0
  have h5_0 := mixStrip_tree ⟨mainTable,60000,450,7⟩ mixPack_main m60_5_0
  have h6_0 := mixStrip_tree ⟨mainTable,60000,450,7⟩ mixPack_main m60_6_0
  have h7_0 := mixStrip_tree ⟨mainTable,60000,450,7⟩ mixPack_main m60_7_0
  omega

private theorem m65_1_0 :
    MixCheck mixPackMain 8 65000 1 16800 1403 0 2802 3 375855808 := by decide +kernel

private theorem m65_2_0 :
    MixCheck mixPackMain 8 65000 2 8400 2803 0 1402 3 664667264 := by decide +kernel

private theorem m65_3_0 :
    MixCheck mixPackMain 8 65000 3 5600 3270 0 935 3 0 := by decide +kernel

private theorem m65_4_0 :
    MixCheck mixPackMain 8 65000 4 4200 3503 0 702 3 0 := by decide +kernel

private theorem m65_5_0 :
    MixCheck mixPackMain 8 65000 5 3360 3643 0 562 3 0 := by decide +kernel

private theorem m65_6_0 :
    MixCheck mixPackMain 8 65000 6 2800 3737 0 469 3 0 := by decide +kernel

private theorem m65_7_0 :
    MixCheck mixPackMain 8 65000 7 2400 3803 0 402 3 0 := by decide +kernel

theorem mixContinuous_65 :
    mixContinuous ⟨mainTable,65000,160,7⟩ 2100 ≤ 1040523072 := by
  have e := mixContinuous_seven (c := ⟨mainTable,65000,160,7⟩) rfl
  have h1_0 := mixStrip_tree ⟨mainTable,65000,160,7⟩ mixPack_main m65_1_0
  have h2_0 := mixStrip_tree ⟨mainTable,65000,160,7⟩ mixPack_main m65_2_0
  have h3_0 := mixStrip_tree ⟨mainTable,65000,160,7⟩ mixPack_main m65_3_0
  have h4_0 := mixStrip_tree ⟨mainTable,65000,160,7⟩ mixPack_main m65_4_0
  have h5_0 := mixStrip_tree ⟨mainTable,65000,160,7⟩ mixPack_main m65_5_0
  have h6_0 := mixStrip_tree ⟨mainTable,65000,160,7⟩ mixPack_main m65_6_0
  have h7_0 := mixStrip_tree ⟨mainTable,65000,160,7⟩ mixPack_main m65_7_0
  omega

private theorem m70_1_0 :
    MixCheck mixPackMain 8 70000 1 16800 1403 0 2802 3 56148480 := by decide +kernel

private theorem m70_2_0 :
    MixCheck mixPackMain 8 70000 2 8400 2803 0 1402 3 140234624 := by decide +kernel

private theorem m70_3_0 :
    MixCheck mixPackMain 8 70000 3 5600 3270 0 935 3 0 := by decide +kernel

private theorem m70_4_0 :
    MixCheck mixPackMain 8 70000 4 4200 3503 0 702 3 0 := by decide +kernel

private theorem m70_5_0 :
    MixCheck mixPackMain 8 70000 5 3360 3643 0 562 3 0 := by decide +kernel

private theorem m70_6_0 :
    MixCheck mixPackMain 8 70000 6 2800 3737 0 469 3 0 := by decide +kernel

private theorem m70_7_0 :
    MixCheck mixPackMain 8 70000 7 2400 3803 0 402 3 0 := by decide +kernel

theorem mixContinuous_70 :
    mixContinuous ⟨mainTable,70000,30,7⟩ 2100 ≤ 196383104 := by
  have e := mixContinuous_seven (c := ⟨mainTable,70000,30,7⟩) rfl
  have h1_0 := mixStrip_tree ⟨mainTable,70000,30,7⟩ mixPack_main m70_1_0
  have h2_0 := mixStrip_tree ⟨mainTable,70000,30,7⟩ mixPack_main m70_2_0
  have h3_0 := mixStrip_tree ⟨mainTable,70000,30,7⟩ mixPack_main m70_3_0
  have h4_0 := mixStrip_tree ⟨mainTable,70000,30,7⟩ mixPack_main m70_4_0
  have h5_0 := mixStrip_tree ⟨mainTable,70000,30,7⟩ mixPack_main m70_5_0
  have h6_0 := mixStrip_tree ⟨mainTable,70000,30,7⟩ mixPack_main m70_6_0
  have h7_0 := mixStrip_tree ⟨mainTable,70000,30,7⟩ mixPack_main m70_7_0
  omega

end LonelyRunner.Gain55
