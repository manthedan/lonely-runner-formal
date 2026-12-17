module

public import Gain55.Comparison

@[expose] public section

open MeasureTheory

theorem LonelyRunner.gain55 {V : Finset ℕ} (h2 : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    1 / 100000000000000 <
      volume.real {t ∈ Set.Icc (0 : ℝ) 1 | ∀ v ∈ V,
        211 / (400 * V.card) < |(v : ℝ) * t - (round ((v : ℝ) * t) : ℝ)|} :=
  LonelyRunner.Gain55.general h2 hp
