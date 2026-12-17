module

public import Gain55.LatticeMixedSizeRunA
public import Gain55.LatticeMixedSizeRunB
public import Gain55.LatticeMixedChecks

@[expose] public section

/-!
The lattice estimate (20b) for every m ≥ 9, without the hypothesis `MixedFinite`. The sizes
9 ≤ m ≤ 16 use the direct sum of grids.cpp, the sizes 17 ≤ m ≤ 2215 the table on the mesh 1/216 with
exact counts of lattice points, and larger sizes the comparison at R = 2100.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- The finite sizes of (20b): the excess sum of each column over the coprime pairs. -/
theorem mixedSmall : ∀ m : ℕ, 9 ≤ m → m ≤ 2215 → ∀ c ∈ mixColumns, ∀ N : ℝ, N = m/1.055 →
    mixCoprime c N/N^2 ≤ c.goal/100000 + 0.05/N := by
  intro m hm hm' c hc N hN
  by_cases h₁ : m < 17
  · exact mixed_small hc (by omega) (mixedFinite_small m (mem_Icc.mpr ⟨hm,by omega⟩)) hN
  by_cases h₂ : m < 1117
  · exact mixedSizesA (by omega) h₂ hc hN
  · exact mixedSizesB (by omega) (by omega) hc hN

/-- (20b) for one column and every m ≥ 9. -/
theorem mixed_column_all {c : MixColumn} (hc : c ∈ mixColumns)
    (hy : ∀ x y, 0 < x → x ≤ 4/3 → 2 ≤ y →
      pairingR (tableProfile c.table) 1 1 x y ≤ c.floor/100000)
    {m : ℕ} {N : ℝ} {U L : Finset ℕ} (hm : 9 ≤ m) (hN : N = m/1.055)
    (hU : ∀ u ∈ U, 4*N/3 < (u:ℝ)) (hL : ∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) :
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR (tableProfile c.table) 1 1 (pairingX N u w)
      (pairingY N u w) - c.floor/100000))/N^2 ≤ c.goal/100000 + 0.05/N := by
  have hm' : (9:ℝ) ≤ m := by exact_mod_cast hm
  have hN0 : 0 < N := by rw [hN]; positivity
  refine (div_le_div_of_nonneg_right (mixed_le_coprime hc hN0 hy hU hL) (by positivity)).trans ?_
  rcases le_or_gt m 2215 with h|h
  · exact mixedSmall m hm h c hc N hN
  · have : (2216:ℝ) ≤ m := by exact_mod_cast h
    have hR : ((2100:ℕ):ℝ) ≤ N := by
      rw [hN, le_div_iff₀ (by norm_num)]; norm_num; linarith
    have h0 : 0 < 0.05/N := by positivity
    linarith [mixed_large hc (by norm_num) (by norm_num) mixedContinuous hR]

/-- The field *mixed* of `LatticeBounds`: (20b) for the main profile. -/
theorem lattice_mixed_all (hF : MainBounds mainF) :
    ∀ (m : ℕ) (N : ℝ) (U L : Finset ℕ), 9 ≤ m → N = m/1.055 →
    (∀ u ∈ U, 4*N/3 < (u:ℝ)) → (∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) → ∀ c ∈ mixedColumns,
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR mainF 1 1 (pairingX N u w) (pairingY N u w) - c.1))/N^2 ≤
      c.2 + 0.05/N := by
  intro m N U L hm hN hU hL c hc
  have key (f e : ℕ) (hf : (40000:ℝ) ≤ f)
      (hmem : (⟨mainTable, f, e, 7⟩ : MixColumn) ∈ mixColumns) :=
    mixed_column_all hmem (fun x y hx hx' hy => (hF.mixed x y hx hx' hy).trans (by
      dsimp only; linarith)) hm hN hU hL
  simp only [mixedColumns, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · convert key 55000 1000 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]
  · convert key 60000 450 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]
  · convert key 65000 160 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]
  · convert key 70000 30 (by norm_num) (by simp [mixColumns]) using 3 <;> norm_num [mainF]

/-- The field *auxMixed* of `LatticeBounds`: (20b) for the auxiliary profile. -/
theorem lattice_auxMixed_all (hA : AuxBounds auxF) :
    ∀ (m : ℕ) (N : ℝ) (U L : Finset ℕ), 9 ≤ m → N = m/1.055 →
    (∀ u ∈ U, 4*N/3 < (u:ℝ)) → (∀ w ∈ L, 0 < w ∧ (w:ℝ) ≤ 4*N/3) →
    (∑ u ∈ U, ∑ w ∈ L, max 0 (pairingR auxF 1 1 (pairingX N u w) (pairingY N u w) - 0.58))/N^2 ≤
      0.0075 + 0.05/N := by
  intro m N U L hm hN hU hL
  have key := mixed_column_all (c := ⟨auxTable, 58000, 750, 4⟩) (by simp [mixColumns])
    (fun x y hx hx' hy => (hA.mixed x y hx hx' hy).trans (by norm_num)) hm hN hU hL
  convert key using 3 <;> norm_num [auxF]

/-- `LatticeBounds` from (6), (7) and its field *low*, the estimate (20a). -/
theorem latticeBounds_of_low_all (hF : MainBounds mainF) (hA : AuxBounds auxF)
    (low : ∀ (m : ℕ) (N : ℝ) (L : Finset ℕ) (a : ℕ → ℝ), 9 ≤ m → N = m/1.055 →
      (∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1) → (∑ u ∈ L, a u)/N = 0.72 →
      (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2
        ≤ 0.403) : LatticeBounds mainF auxF :=
  ⟨low, lattice_mixed_all hF, lattice_auxMixed_all hA⟩

end LonelyRunner.Gain55
