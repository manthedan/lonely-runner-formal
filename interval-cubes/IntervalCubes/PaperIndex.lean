module

public import IntervalCubes.Record
public import IntervalCubes.Model
public import IntervalCubes.Orders
public import IntervalCubes.Fourier
public import IntervalCubes.Gaps
public import IntervalCubes.Crossing

/-!
# Proper three-cubes in an interval

The public statements are in Solution. This module joins the six parts
of the proof of (1).

* §1. `make_window` selects a maximizing prefix and deletes expensive
  totals. `Clean` records sum-freeness in the cyclic group and the cost
  of removing residues from the link.
* §2. `cover` reduces modulo the index of the sumset stabilizer.
  `Kneser.kneser` gives a critical set in this quotient.
  `Kneser.Critical.step` and `Kneser.progression` prove the interval
  assertion directly, using minimal boundary sets of size at least two.
  `model` converts the result back to interval representatives.
* §3. `large_orders` uses all retained totals before restricting to odd ones.
* §4. `cluster` finds one frequency interval with at least H/14000 totals.
* §5. `gaps` selects three frequencies with the separation in `Spacing`.
* §6. `crossing` counts representatives just below the middle arc and
  contradicts the two outer hole bounds and the middle loss bound.
-/

@[expose] public section

namespace IntervalCubes

theorem contradiction_of_window {A : Finset ℕ} {K : ℝ} {T H : ℕ} {M : Finset ℕ}
    (W : Window A K T H M) (C : ∀ m ∈ M, Clean A K m) : False := by
  choose! d u D using fun m hm => model W.big (C m hm)
  have large := large_orders W d u D
  obtain ⟨β,B,hB,hb⟩ := cluster W d u D large
  obtain ⟨i,j,k,hi,hj,hk,hs⟩ := gaps W d u D large β B hB hb
  exact crossing W d u D hi hj hk hs

end IntervalCubes
