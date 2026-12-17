module

public import Gain55.LatticeLowMesh

@[expose] public section

/-!
The estimate (20a) at the sizes 24 ≤ m ≤ 328, checked in the kernel. One certificate on a mesh of
72 blocks of length 1/54 serves all sizes. Only the numbers of integers in the blocks depend on m.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The mesh for the single sizes. -/
def sizeMesh : TreeMesh := ⟨216, 288, 4, 0, 72⟩

/-- The certificate. A block has 4 x 24 bits, for its classes 0, 1, 2, 3 from the lowest bits on.
Each entry is 32 t + σ with the threshold t and the share σ of the row. -/
def sizeList : List ℕ :=
  [0x3683f00001200001e000006, 0x5ca9f000018043b1f000009, 0x6635f00001a05babf00000b,
    0x6f9bf00001e0705ff00000d, 0x823ff02ae1f09297f000011, 0x9299f05567f0acbdf000014,
    0x9d51f06f9bf0baf7f000017, 0xa595f08211f0bdb9f000019, 0xab65f08f49f0c95bf00001b,
    0xaff3f0994df0cec3f00001c, 0xb335f0a0f3f0d33df00001e, 0xb5d1f0a70ff0d4edf00001f,
    0xb7bff0abbff0d2c7f00b05f, 0xb903f0aeedf0d14df01687f, 0xb9a3f0b087f0d2e5f01d49f,
    0xb95ff0b03bf0d45ff01e69f, 0xb843f0ae21f0d583f019d9f, 0xb681f0aa69f0d989f0101ff,
    0xb421f0a533f0dacff00001f, 0xb149f09eddf0d785f00001e, 0xae17f0976bf0d355f00001d,
    0xaaa1f08efbf0ce41f00001b, 0xa6e9f085c9f0c8bbf00001a, 0xa32ff07bebf0c30df000018,
    0x9f25f0715bf0bcc5f000017, 0x9b41f0663ff0b679f000015, 0x974ff05a4df0afd9f000014,
    0x935df04c23f0a8fdf003e52, 0x8f7ff039e9f0a1f7f00c650, 0x8bd5f0266df09ab5f01976e,
    0x87edf00d89f091e7f03000c, 0x81ddf00001e08685f047c09, 0x7c0ff00001c07a09f060d06,
    0x8877f00001a06ba9f080442, 0xa9abf00001805a45f088b40, 0xbdd3f000015032a1f07e320,
    0xb691f00001300a75f078640, 0xada7f00001200001d073160, 0xa2b1f00001100001b097c80,
    0x917bf00000f0000180bd140, 0x7d6ff01a16d0000160ec1a0, 0x6b31f03dbc900001511d720,
    0x5527f05bf0600001313e5c0, 0x4233f07974200001215c180, 0x30ebf08ac0000001016cea0,
    0x21f3f0883c0000010181540, 0x14dff0862c000000f184880, 0xa05f08494000000e189800,
    0xd7f08358000000e189800, 0x1e08286000000d189800, 0x1e081fa000000d184880, 0x1d081c2000000d181860,
    0x1d081e4000000d17aba0, 0x1d08244000000d174300, 0x1d082d600024cd16caa0, 0x1d0839800056ac1682a0,
    0x1d0848600091cc163f40, 0x1d085b4000f46c15fea0, 0x1d0870600166ac159460, 0x1d08866001d1ab1527e0,
    0x1c089e0002460b14bea0, 0x1c08b66002df0a147120, 0x1c08cf8003b74a140f40, 0x1c08eac004a0e91392c0,
    0x1c090a600573c8133000, 0x1c092dc0063cc712c1c0, 0x1c095300073666124f20, 0x1c0979e0081f8411c1c0,
    0x1b09a0e0092363113880, 0x1b09c7800a1fe110b340, 0x1b09ece00ac160102f40, 0x1a0a12400ad5600fd060]

/-- The certificate in one number. -/
def sizeData : ℕ := treePack 96 (fun i => sizeList.getD i 0) 72

/-- The estimate (20a) at one of the k sizes from m₀ on, from a check in the kernel. -/
theorem low_size_of (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001)
    {m₀ k m : ℕ} (h : treeRun sizeMesh sizeData 48 (meshScan 72 48 287819586 m₀ k) = 0)
    (h₁ : m₀ ≤ m) (h₂ : m < m₀+k) (h₃ : 0 < m ∧ m < 633) {N : ℝ} (hN : N = m/1.055)
    {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 := by
  have e : sizeMesh.n = 72 := rfl
  refine mesh_size (M := sizeMesh) (C := 12) hcap rfl rfl rfl rfl (by decide) h₃.1 ?_ ?_
    (meshScan_zero h h₁ h₂) hN hL hs
  · rw [e]; omega
  · rw [e]; norm_num; omega

private theorem sizeData_a :
    treeRun sizeMesh sizeData 48 (meshScan 72 48 287819586 24 102) = 0 := by
  decide +kernel

private theorem sizeData_b :
    treeRun sizeMesh sizeData 48 (meshScan 72 48 287819586 126 102) = 0 := by
  decide +kernel

private theorem sizeData_c :
    treeRun sizeMesh sizeData 48 (meshScan 72 48 287819586 228 101) = 0 := by
  decide +kernel

/-- The estimate (20a) at the sizes 24 ≤ m ≤ 328, from the cap in (7) alone. -/
theorem low_size_first (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001)
    {m : ℕ} (h₁ : 24 ≤ m) (h₂ : m ≤ 328) {N : ℝ} (hN : N = m/1.055) {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 := by
  obtain h|h|h : m < 126 ∨ 126 ≤ m ∧ m < 228 ∨ 228 ≤ m := by omega
  · exact low_size_of hcap sizeData_a (by omega) (by omega) (by omega) hN hL hs
  · exact low_size_of hcap sizeData_b (by omega) (by omega) (by omega) hN hL hs
  · exact low_size_of hcap sizeData_c (by omega) (by omega) (by omega) hN hL hs

end LonelyRunner.Gain55
