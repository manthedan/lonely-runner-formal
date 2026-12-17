module

public import IntervalCubes.OrdRows
public import IntervalCubes.Quotient

/-! Transfer a cyclic covering to the interval. The retained residues
lie in both the link and the middle third, so one count controls the
two directed differences. -/

@[expose] public section

namespace IntervalCubes

open Finset
open scoped Pointwise

private lemma missed {U V W : Finset ℕ} (hu : W ⊆ U) (hv : W ⊆ V) :
    (#(U \ V) : ℝ) + #W ≤ #U := by
  have h : U \ V ⊆ U \ W := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨hx, fun hw => hn (hv hw)⟩
  exact_mod_cast (Nat.add_le_add_right (card_le_card h) #W).trans
    (card_sdiff_add_card_eq_card hu).le

/-- The covering lemma supplies the unit, and the cardinality of
the band supplies a lower bound on the number of full periods. -/
theorem model {A : Finset ℕ} {K : ℝ} {m : ℕ} (hK : 10^12 ≤ K)
    (hc : Clean A K m) : ∃ d u : ℕ, Model A K m d u := by
  have : NeZero m := ⟨hc.pos.ne'⟩
  obtain ⟨S,hf,_,hlink,hcard,hloss⟩ := hc.exists_set
  have h : m < 3 * #S := by
    exact_mod_cast (show (m : ℝ) < 3 * #S by linarith)
  obtain ⟨d,u,hd,hdm,hu,hud,hcover⟩ := cover hf h
  have hband : S.image ZMod.val ⊆ band m d u := by
    intro x hx
    have hi := (mem_filter.mp (hlink hx)).1
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨hi,hcover v hv⟩
  have he : 3 * (#(band m d u) : ℝ) = m + ↑(m / d : ℕ) := by
    exact_mod_cast band_card hd hdm hu
  have h₁ := missed hband hlink
  have h₂ := missed hlink hband
  have h₃ : (#(S.image ZMod.val) : ℝ) ≤ #(band m d u) :=
    Nat.cast_le.mpr (card_le_card hband)
  rw [card_image_of_injective _ (ZMod.val_injective m)] at h₁ h₂ h₃
  refine ⟨d,u,hc.pos,by omega,hd,hdm,hu,hud,?_,?_,?_⟩ <;> linarith

end IntervalCubes
