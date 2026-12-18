module

public import UniformCount.Marks
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A minimal failure has no nonzero period. Quotienting by a period
preserves the vector group and merges at least two allowed marks. -/

public section
namespace UniformCount
open Finset

variable {n q m r : ℕ} {δ : ℝ} {G : Type} [AddCommGroup G]

/-- A cyclic image need not be parametrized injectively. Reparametrize it by
its actual order, and count up to that order if the image is small. -/
private theorem count_image [Finite G] (hm : 2 ≤ m)
    (ih : ∀ l : ℕ, 1 ≤ l → l < m → CountAt n l δ)
    (f : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n)
    (hs : Function.Surjective π) (he : π.ker = f.range)
    (a : Fin r → G) (hr : (↑(m-1 : ℕ) + 2 + δ) * n < (r : ℝ))
    (B : Finset G) (h0 : 0 ∉ B)
    (ha : ∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, π (a i) = 0 → ∑ i ∈ s, a i ∈ B) :
    m - 1 ≤ B.card := by
  classical
  let d := Nat.card f.range
  have hd : 0 < d := Nat.card_pos
  let : NeZero d := ⟨hd.ne'⟩
  let e : ZMod d ≃+ f.range :=
    zmodAddCyclicAddEquiv (isAddCyclic_of_surjective f.rangeRestrict f.rangeRestrict_surjective)
  let j := f.range.subtype.comp e.toAddMonoidHom
  have hj : Function.Injective j := f.range.subtype_injective.comp e.injective
  have hjr : π.ker = j.range := by
    rw [he]
    ext g
    constructor
    · intro hg
      exact ⟨e.symm ⟨g, hg⟩, congrArg Subtype.val (e.apply_symm_apply ⟨g, hg⟩)⟩
    · rintro ⟨x, rfl⟩
      exact (e x).property
  let l := min (m-1) d
  have hl : l ≤ m-1 := min_le_left _ _
  have hlen : ((l : ℝ) + 2 + δ) * n < (r : ℝ) := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) hr
    exact add_le_add_left (add_le_add_left (Nat.cast_le.mpr hl) _) _
  have h : Success j a l :=
    ih l (le_min (by omega) hd) (by omega) d hd (min_le_right _ _) G j π hj hs hjr r a hlen
  have hfree : ¬ HasNonemptyZeroSum a := by
    rintro ⟨s, hne, hz⟩
    exact h0 (hz ▸ ha s hne (by rw [← map_sum, hz, map_zero]))
  by_cases hdm : d ≤ m-1
  · rw [show l = d from min_eq_right hdm] at h
    exact (hfree h.all).elim
  obtain ⟨C, hc, hw⟩ := h.resolve_left hfree
  rw [show l = m-1 from min_eq_left (le_of_not_ge hdm)] at hc
  refine hc.trans (card_le_card_of_injOn j ?_ hj.injOn)
  intro c hc'
  obtain ⟨s, hne, hz⟩ := hw c hc'
  rw [← hz]
  apply ha s hne
  rw [← map_sum, hz, ← AddMonoidHom.mem_ker, hjr]
  exact ⟨c, rfl⟩

/-- Forward invariance under one period gives invariance under every
integral multiple by reducing the multiplier modulo the cyclic order. -/
private theorem period_translate [NeZero q] (A : Finset (ZMod q)) (x : ZMod q)
    (hx : ∀ c ∈ A, c + x ∈ A) (c : ZMod q) (hc : c ∈ A) (k : ℤ) : c + k • x ∈ A := by
  have h (j : ℕ) : c + j • x ∈ A := by
    induction j with
    | zero => simpa using hc
    | succ j hj => rw [succ_nsmul, ← add_assoc]; exact hx _ hj
  have hh := h (k : ZMod q).val
  rw [nsmul_eq_mul, ZMod.natCast_zmod_val, ← zsmul_eq_mul] at hh
  exact hh

theorem aperiodic (hq : 0 < q) (hm : 2 ≤ m)
    (ih : ∀ l : ℕ, 1 ≤ l → l < m → CountAt n l δ)
    {G : Type} [AddCommGroup G] [Finite G] (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n)
    (hi : Function.Injective ι) (hs : Function.Surjective π) (he : π.ker = ι.range)
    (a : Fin r → G) (hr : (↑(m-1 : ℕ) + 2 + δ) * n < (r : ℝ))
    (A : Finset (ZMod q)) (hA : A.card = m-1) (h0 : 0 ∉ A)
    (ha : ∀ c, (∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → c ∈ A)
    (x : ZMod q) (hx : ∀ c ∈ A, c + x ∈ A) : x = 0 := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let H := AddSubgroup.zmultiples (ι x)
  have hH : H ≤ π.ker := AddSubgroup.zmultiples_le.mpr (he.symm ▸ (show ι x ∈ ι.range from ⟨x, rfl⟩))
  let p := QuotientAddGroup.mk' H
  let f := p.comp ι
  let P := QuotientAddGroup.lift H π hH
  have hp (y : G) : P (p y) = π y := rfl
  have hP : Function.Surjective P := by
    intro y
    obtain ⟨z, rfl⟩ := hs y
    exact ⟨p z, hp z⟩
  have hker : P.ker = f.range := by
    ext y
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    change p z ∈ P.ker ↔ p z ∈ f.range
    rw [AddMonoidHom.mem_ker, hp, ← AddMonoidHom.mem_ker, he]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, rfl⟩
    · rintro ⟨c, hc⟩
      rw [← he, AddMonoidHom.mem_ker, ← hp, ← hc]
      change π (ι c) = 0
      rw [← AddMonoidHom.mem_ker, he]
      exact ⟨c, rfl⟩
  have hz : 0 ∉ A.image f := by
    intro h
    obtain ⟨c, hc, hfc⟩ := mem_image.mp h
    change p (ι c) = 0 at hfc
    rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk'] at hfc
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hfc
    rw [← map_zsmul] at hk
    have hb := period_translate A x hx c hc (-k)
    rw [neg_smul, hi hk, add_neg_cancel] at hb
    exact h0 hb
  have hbound : m - 1 ≤ (A.image f).card := by
    apply count_image hm ih f P hP hker (p ∘ a) hr _ hz
    intro s hne hv
    change ∑ i ∈ s, π (a i) = 0 at hv
    obtain ⟨c, hc⟩ := mark_of_zero he a s hv
    exact mem_image.mpr ⟨c, ha c ⟨s, hne, hc⟩, (congrArg p hc).symm.trans (map_sum p a s)⟩
  have inj := card_image_iff.mp (le_antisymm card_image_le (hA ▸ hbound))
  obtain ⟨c, hc⟩ := card_pos.mp (show 0 < A.card by omega)
  have hfx : f x = 0 := (QuotientAddGroup.eq_zero_iff (N := H) (ι x)).mpr
    (AddSubgroup.mem_zmultiples _)
  exact add_left_cancel (a := c) ((inj (hx c hc) hc (by rw [map_add, hfx, add_zero])).trans
    (add_zero c).symm)

end UniformCount
