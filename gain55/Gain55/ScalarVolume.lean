module

public import Gain55.ScalarVolumeRow
public import Gain55.ScalarVolumeRows0
public import Gain55.ScalarVolumeRows1
public import Gain55.ScalarVolumeRows2
public import Gain55.ScalarVolumeRows3
public import Gain55.ScalarVolumeRows4
public import Gain55.ScalarVolumeRows5
public import Gain55.ScalarVolumeRows6
public import Gain55.ScalarVolumeRows7

@[expose] public section

/-!
The first half of the numerical comparison of Section 8: the bounds of `scalarCert` on Z₀ in (33)
and on the sum of the residual terms R_p hold on every row that is not excluded.
-/

namespace LonelyRunner.Gain55

/-- Z₀ ≤ cert.1/10⁶ and ∑ R_p ≤ cert.2/10⁶ on each of the 463 rows that are not excluded. -/
theorem volumeOK : ∀ r ∈ boxRows, ¬ r.Excluded → r.VolumeOK := by
  have key : ∀ l, (∀ r ∈ l, r ∈ boxRows) → (∃ a b c, SvCheck l a b c) →
      ∀ r ∈ l, ¬ r.Excluded → r.VolumeOK :=
    fun _ hl ⟨_, _, _, h⟩ _ hr hx => h.sound hl hr hx
  simp only [boxRows, List.mem_append] at key ⊢
  rintro r (((((((h|h)|h)|h)|h)|h)|h)|h)
  · exact key _ (by tauto) svRows0 r h
  · exact key _ (by tauto) svRows1 r h
  · exact key _ (by tauto) svRows2 r h
  · exact key _ (by tauto) svRows3 r h
  · exact key _ (by tauto) svRows4 r h
  · exact key _ (by tauto) svRows5 r h
  · exact key _ (by tauto) svRows6 r h
  · exact key _ (by tauto) svRows7 r h

end LonelyRunner.Gain55
