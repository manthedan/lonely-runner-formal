module

public import Gain55.LatticeLowMesh

@[expose] public section

/-!
The estimate (20a) for N ≥ 600, checked in the kernel. This replaces the computation
*continuous(2100)* of gain55/low.cpp, so that `LowContinuous` is no longer needed. The mesh has 101
blocks of 8 cells of length 1/600. The total of the certificate is 0.40188, below 0.403.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The mesh for all scales N ≥ 600. -/
def scaleMesh : TreeMesh := ⟨600, 800, 8, 6, 101⟩

/-- The certificate. A block has 4 x 24 bits, for its classes 0, 1, 2, 3 from the lowest bits on.
Each entry is 32 t + σ with the threshold t and the share σ of the row. -/
def scaleList : List ℕ :=
  [0x419bf0000130008bf000007, 0x4c65f0000140165bf000008, 0x6075f0000180447df000009,
    0x6ae1f00001a05c51f00000b, 0x6f81f00001c06883f00000c, 0x7363f00001d07111f00000d,
    0x7a85f002aff07f49f00000e, 0x8553f022e5f09213f000010, 0x91d9f0438bf0a581f000012,
    0x9bb1f05c19f0ae29f000015, 0xa3d3f06e6df0a9bff000017, 0xaa45f07d0ff0aee7f000018,
    0xaf77f0889bf0b2a7f00001a, 0xb3c3f0923bf0b3fbf00001b, 0xb729f09a27f0b707f00001c,
    0xba09f0a0c9f0baf3f00001d, 0xbc55f0a67bf0b82bf00001e, 0xbe2df0ab23f0b731f00001f,
    0xbf93f0aec9f0b587f0047df, 0xc091f0b187f0b4edf00e95f, 0xc119f0b2fbf0b625f01487f,
    0xc129f0b365f0b769f01771f, 0xc0b7f0b2b1f0b907f016dff, 0xbfd5f0b107f0ba7ff0135bf,
    0xbe9ff0ae6df0bc25f00c79f, 0xbd19f0ab17f0bec7f00259f, 0xbb47f0a713f0c131f00001f,
    0xb953f0a267f0c5f7f00001e, 0xb719f09d2ff0c9e7f00001d, 0xb4b7f0977df0cce5f00001c,
    0xb235f09151f0cf21f00001b, 0xaf93f08ab9f0ce67f00001a, 0xacf5f083bdf0cc35f000019,
    0xaa4df07c79f0c857f000018, 0xa771f074dbf0c3ddf000017, 0xa4b7f06cf5f0bf69f000016,
    0xa1cdf064b3f0bac5f000015, 0x9f01f05bf3f0b603f000014, 0x9c1df05201f0b113f003993,
    0x9949f045d7f0ac17f00aa51, 0x96a1f03875f0a717f00fdd0, 0x93f7f02abdf0a1f3f01d10f,
    0x913bf01a01f09c03f02f00c, 0x8e13f00503f09543f04126a, 0x896df00001e08cddf054fe8,
    0x8517f00001d08415f068e06, 0x8343f00001b07afff07ee83, 0x9a09f00001a06f8df094900,
    0xb01df000019063c1f0924c0, 0xc7c5f000016044e3f08ac20, 0xc135f00001402109f084d00,
    0xbaedf00001300001f080a20, 0xb477f00001200001d07d080, 0xac55f00001100001b0954c0,
    0xa151f00583000001a0b3aa0, 0x92c1f01fb4e0000180d3fa0, 0x83e1f03ce6b0000170f84e0,
    0x752ff0591680000151198c0, 0x6599f0731a5000014131bc0, 0x56bff08d32100001314a400,
    0x4903f0977c000001215f160, 0x3ce3f09548000001116e440, 0x3121f09330000001117e220,
    0x2603f0914a00000101833e0, 0x1ba5f08f92000000f1833e0, 0x1315f08e46000000f187040,
    0xbcff08d4a000000f18aca0, 0x571f08c7c000000e18aca0, 0x1f08be4000000e18aca0,
    0x1f08b72000000e1885c0, 0x1e08b1c000000e184c20, 0x1e08af4000000d1833e0, 0x1e08af2000000d17f180,
    0x1d08b1c000000d17a2a0, 0x1d08b68000000d175600, 0x1d08bd20002b6d170c00, 0x1d08c54000548d16c500,
    0x1d08cea0007b8d168200, 0x1d08d9a000a06d165020, 0x1d08e6a000cbad161fe0, 0x1d08f460011c8c15f0e0,
    0x1d090300016dec15bae0, 0x1d09120001c26c156ca0, 0x1d0921e0020fec152ac0, 0x1d093280025c2b14dfe0,
    0x1d0943e002deab14ab80, 0x1d0955800379aa147ae0, 0x1c09678004144a142c40, 0x1c097ae004ad6913cc00,
    0x1c098fc0055048138760, 0x1c09a5e005f368134400, 0x1c09bd80068dc7130200, 0x1c09d66007354612ae60,
    0x1c09f00007ea851254c0, 0x1c0a0aa00899a411ee80, 0x1c0a2620094963118ae0, 0x1b0a41a009f8821129c0,
    0x1b0a5ca00aaa6110c920, 0x1b0a77c00b4880107fc0, 0x1a0a93200b5c40103060, 0x1c0ae3200badc00f7540]

/-- The certificate in one number. -/
def scaleData : ℕ := treePack 96 (fun i => scaleList.getD i 0) 101

/-- The certificate, checked in the kernel. The thresholds and shares need no justification. -/
theorem scaleData_check :
    meshScale scaleMesh scaleData 48 133580764793 ≤ 40300*(31*25^2*36*600^2) := by
  decide +kernel

/-- The estimate (20a) at every scale N ≥ 600, from the cap in (7) alone. -/
theorem low_scale (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001) {N : ℝ}
    (hN : 600 ≤ N) {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 :=
  mesh_scale (M := scaleMesh) hcap (by decide) (by decide) (by decide) rfl (by decide)
    (by decide +kernel) scaleData_check (by simpa [scaleMesh] using hN) hL hs

/-- The estimate (20a) for every m ≥ 9, from the finite computation for 9 ≤ m ≤ 2215. -/
theorem lattice_low_of_finite (h₁ : LowFinite) (hA : AuxBounds auxF) :
    ∀ (m : ℕ) (N : ℝ) (L : Finset ℕ) (a : ℕ → ℝ), 9 ≤ m → N = m/1.055 →
      (∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1) → (∑ u ∈ L, a u)/N = 0.72 →
      (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
        0.403 := by
  intro m N L a hm hN hL hs
  rcases le_or_gt m 2215 with h|h
  · exact low_finite (by omega) (h₁ m (mem_Icc.mpr ⟨hm, h⟩)) hN hL hs
  · refine low_scale hA.kernel ?_ hL hs
    have h' : (2216:ℝ) ≤ m := by exact_mod_cast h
    rw [hN, le_div_iff₀ (by norm_num)]
    norm_num
    linarith

end LonelyRunner.Gain55
