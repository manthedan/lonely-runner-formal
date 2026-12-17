module

public import Gain55.LatticeMixedSizeData

@[expose] public section

/-!
The finite sizes 1117 ≤ m < 2216 of (20b), by kernel evaluation of the signed quadratic forms of the
table. The theorems are elaborated one after the other, which keeps the memory below 5 GB.
-/

noncomputable section
namespace LonelyRunner.Gain55

set_option Elab.async false

private theorem run_1117 : sizeRange mixedSizeData 1117 100 = true := by decide +kernel

private theorem run_1217 : sizeRange mixedSizeData 1217 100 = true := by decide +kernel

private theorem run_1317 : sizeRange mixedSizeData 1317 100 = true := by decide +kernel

private theorem run_1417 : sizeRange mixedSizeData 1417 100 = true := by decide +kernel

private theorem run_1517 : sizeRange mixedSizeData 1517 100 = true := by decide +kernel

private theorem run_1617 : sizeRange mixedSizeData 1617 100 = true := by decide +kernel

private theorem run_1717 : sizeRange mixedSizeData 1717 100 = true := by decide +kernel

private theorem run_1817 : sizeRange mixedSizeData 1817 100 = true := by decide +kernel

private theorem run_1917 : sizeRange mixedSizeData 1917 100 = true := by decide +kernel

private theorem run_2017 : sizeRange mixedSizeData 2017 100 = true := by decide +kernel

private theorem run_2117 : sizeRange mixedSizeData 2117 99 = true := by decide +kernel

/-- (20b) at the coprime pairs for 1117 ≤ m < 2216. -/
theorem mixedSizesB {m : ℕ} (h₁ : 1117 ≤ m) (h₂ : m < 2216) {c : MixColumn} (hc : c ∈ mixColumns)
    {N : ℝ} (hN : N = m/1.055) : mixCoprime c N/N^2 ≤ c.goal/100000 + 0.05/N := by
  have key {a n : ℕ} (h : sizeRange mixedSizeData a n = true) (hn : a+n ≤ 2216) (ha : a ≤ m)
      (hm : m < a+n) :=
    mixed_of_size mixedSizeData_fits mixedSizeData_table h hn (by omega) ha hm hc hN
  by_cases h1217 : m < 1217
  · exact key run_1117 (by omega) (by omega) (by omega)
  by_cases h1317 : m < 1317
  · exact key run_1217 (by omega) (by omega) (by omega)
  by_cases h1417 : m < 1417
  · exact key run_1317 (by omega) (by omega) (by omega)
  by_cases h1517 : m < 1517
  · exact key run_1417 (by omega) (by omega) (by omega)
  by_cases h1617 : m < 1617
  · exact key run_1517 (by omega) (by omega) (by omega)
  by_cases h1717 : m < 1717
  · exact key run_1617 (by omega) (by omega) (by omega)
  by_cases h1817 : m < 1817
  · exact key run_1717 (by omega) (by omega) (by omega)
  by_cases h1917 : m < 1917
  · exact key run_1817 (by omega) (by omega) (by omega)
  by_cases h2017 : m < 2017
  · exact key run_1917 (by omega) (by omega) (by omega)
  by_cases h2117 : m < 2117
  · exact key run_2017 (by omega) (by omega) (by omega)
  exact key run_2117 (by omega) (by omega) (by omega)

end LonelyRunner.Gain55
