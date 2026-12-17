module

public import Gain55.LatticeMixedDefs

@[expose] public section

/-!
Kernel evaluation of the finite comparison of §10 at the smallest sizes. The remaining sizes up to
2215 stay in the hypothesis `MixedFinite`.
-/

namespace LonelyRunner.Gain55

/-- The inequalities of `MixedFinite` for 9 ≤ m ≤ 16. -/
theorem mixedFinite_small : ∀ m ∈ Finset.Icc 9 16, MixedFiniteAt m := by decide +kernel

/-- At m = 9 the five integer sums agree with the transcript of grids.cpp. -/
theorem mixFinite_nine :
    mixColumns.map (fun c => mixFinite c 9) = [82721, 38181, 12443, 1216, 57991] := by
  decide +kernel

end LonelyRunner.Gain55
