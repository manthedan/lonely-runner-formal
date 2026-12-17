module

public import Gain55.EulerProductVolume
public import Gain55.ScalarLocalChecksA
public import Gain55.ScalarLocalChecksB

@[expose] public section

/-!
The second half of the numerical comparison of Section 8 on all rows that are not excluded: for
every mass s in the interval of the row, bounds on Ω_p(s) at the primes P_s < p ≤ 2048 leave the
room needed by the proposed bounds on Z₀ and on the residual terms. Together with the first half
(`VolumeOK`) this is the full comparison.
-/

noncomputable section
namespace LonelyRunner.Gain55

private theorem rowTest {r : BoxRow} (hr : r ∈ boxRows) : ScalarLocal.RowTest r := by
  unfold boxRows at hr
  simp only [List.mem_append] at hr
  rcases hr with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact ScalarLocal.rowTests0 r h
  · exact ScalarLocal.rowTests1 r h
  · exact ScalarLocal.rowTests2 r h
  · exact ScalarLocal.rowTests3 r h
  · exact ScalarLocal.rowTests4 r h
  · exact ScalarLocal.rowTests5 r h
  · exact ScalarLocal.rowTests6 r h
  · exact ScalarLocal.rowTests7 r h

/-- The comparison of Section 8 with the proposed bounds on Z₀ and on the residual terms, on every
row that is not excluded. -/
theorem localOK : ∀ r ∈ boxRows, ¬ r.Excluded → r.LocalOK :=
  fun _ hr he => ScalarLocal.localOK_of_test hr he (rowTest hr)

/-- The comparison of Section 8 on a row, once the proposed bounds are known to hold. -/
theorem scalarOK_of {r : BoxRow} (hr : r ∈ boxRows) (he : ¬ r.Excluded) (hv : r.VolumeOK) :
    r.ScalarOK := by
  intro s hs
  obtain ⟨ω, h₁, h₂⟩ := localOK r hr he s hs
  have hlo : (0:ℝ) < r.sLo := by exact_mod_cast (rowTest hr he).1.2.1
  have hs0 : 0 < s := (show (0:ℝ) < r.sLo/1000000 by positivity).trans_le hs.1
  have hpos : 0 < r.params.volume r.tilt r.cap :=
    EulerProduct.volume_pos (BoxRow.valid hr) fun p _ => by unfold BoxRow.tilt; positivity
  have hlog := mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hv.1 hs0.le)) hs0.le
  exact ⟨ω, h₁, by linarith [hv.2]⟩

end LonelyRunner.Gain55
