module

public import Gain55.LatticeMixedSizeData

@[expose] public section

/-!
The finite sizes 17 ≤ m < 1117 of (20b), by kernel evaluation of the signed quadratic forms of the
table. The theorems are elaborated one after the other, which keeps the memory below 5 GB.
-/

noncomputable section
namespace LonelyRunner.Gain55

set_option Elab.async false

private theorem run_17 : sizeRange mixedSizeData 17 100 = true := by decide +kernel

private theorem run_117 : sizeRange mixedSizeData 117 100 = true := by decide +kernel

private theorem run_217 : sizeRange mixedSizeData 217 100 = true := by decide +kernel

private theorem run_317 : sizeRange mixedSizeData 317 100 = true := by decide +kernel

private theorem run_417 : sizeRange mixedSizeData 417 100 = true := by decide +kernel

private theorem run_517 : sizeRange mixedSizeData 517 100 = true := by decide +kernel

private theorem run_617 : sizeRange mixedSizeData 617 100 = true := by decide +kernel

private theorem run_717 : sizeRange mixedSizeData 717 100 = true := by decide +kernel

private theorem run_817 : sizeRange mixedSizeData 817 100 = true := by decide +kernel

private theorem run_917 : sizeRange mixedSizeData 917 100 = true := by decide +kernel

private theorem run_1017 : sizeRange mixedSizeData 1017 100 = true := by decide +kernel

/-- (20b) at the coprime pairs for 17 ≤ m < 1117. -/
theorem mixedSizesA {m : ℕ} (h₁ : 17 ≤ m) (h₂ : m < 1117) {c : MixColumn} (hc : c ∈ mixColumns)
    {N : ℝ} (hN : N = m/1.055) : mixCoprime c N/N^2 ≤ c.goal/100000 + 0.05/N := by
  have key {a n : ℕ} (h : sizeRange mixedSizeData a n = true) (hn : a+n ≤ 2216) (ha : a ≤ m)
      (hm : m < a+n) :=
    mixed_of_size mixedSizeData_fits mixedSizeData_table h hn (by omega) ha hm hc hN
  by_cases h117 : m < 117
  · exact key run_17 (by omega) (by omega) (by omega)
  by_cases h217 : m < 217
  · exact key run_117 (by omega) (by omega) (by omega)
  by_cases h317 : m < 317
  · exact key run_217 (by omega) (by omega) (by omega)
  by_cases h417 : m < 417
  · exact key run_317 (by omega) (by omega) (by omega)
  by_cases h517 : m < 517
  · exact key run_417 (by omega) (by omega) (by omega)
  by_cases h617 : m < 617
  · exact key run_517 (by omega) (by omega) (by omega)
  by_cases h717 : m < 717
  · exact key run_617 (by omega) (by omega) (by omega)
  by_cases h817 : m < 817
  · exact key run_717 (by omega) (by omega) (by omega)
  by_cases h917 : m < 917
  · exact key run_817 (by omega) (by omega) (by omega)
  by_cases h1017 : m < 1017
  · exact key run_917 (by omega) (by omega) (by omega)
  exact key run_1017 (by omega) (by omega) (by omega)

end LonelyRunner.Gain55
