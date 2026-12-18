module

public import UniformCount.SelectionWitness
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Minimal failures for supported selection. Minimize the size of the
allowed set across all cyclic orders. The period and cost arguments
require neither an ambient character nor any boundary regularity. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
  {q m : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

def Smaller (m : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (y : I → XYZ) (w : I → ℝ), (∀ i, 0 < w i) →
    ∀ (q : ℕ), 0 < q → ∀ (c : I → ZMod q) (A : Finset (ZMod q)),
      A.card < m → 0 ∉ A → 3+(A.card:ℝ) < ∑ i, w i → Trapped y w c A → False

theorem selection_period (hq : 0 < q) (hw : ∀ i, 0 < w i) (hA : A.Nonempty) (h0 : 0 ∉ A)
    (hm : 3+(A.card:ℝ) < ∑ i, w i) (h : Trapped y w c A) (ih : Smaller A.card)
    (x : ZMod q) (hx : ∀ a ∈ A, a + x ∈ A) : x = 0 := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  let H := AddSubgroup.zmultiples x
  let d := Nat.card (ZMod q ⧸ H)
  let e : ZMod d ≃+ ZMod q ⧸ H := zmodAddCyclicAddEquiv
    (isAddCyclic_of_surjective (QuotientAddGroup.mk' H) (QuotientAddGroup.mk'_surjective H))
  let f := e.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' H)
  have hfx : f x = 0 := by
    have hh : QuotientAddGroup.mk' H x = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples _)
    rw [AddMonoidHom.comp_apply,hh,map_zero]
  have hn : 0 ∉ A.image f := by
    intro hz
    obtain ⟨a,ha,he⟩ := mem_image.mp hz
    have ha' : a ∈ H := (QuotientAddGroup.eq_zero_iff _).mp
      (e.symm.injective (he.trans (map_zero e.symm).symm))
    obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha'
    have add (j : ℕ) : k • x + j • x ∈ A := by
      induction j with
      | zero => simpa using ha
      | succ j hj => rw [succ_nsmul,← add_assoc]; exact hx _ hj
    have hh := add (- (k : ZMod q)).val
    rw [nsmul_eq_mul,ZMod.natCast_zmod_val,neg_mul,← zsmul_eq_mul,add_neg_cancel] at hh
    exact h0 hh
  have le : (A.image f).card ≤ A.card := card_image_le
  have eq : (A.image f).card = A.card := by
    by_contra hne
    apply ih I y w hw d Nat.card_pos (f ∘ c) _ (lt_of_le_of_ne le hne) hn
      (lt_of_le_of_lt (add_le_add_right (Nat.cast_le.mpr le) _) hm)
    intro t z hz
    refine mem_image.mpr ⟨_,h t z hz,?_⟩
    simp only [eval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_zsmul,Function.comp_apply]
  obtain ⟨a,ha⟩ := hA
  have he : a+x = a := card_image_iff.mp eq (hx a ha) ha (by rw [map_add,hfx,add_zero])
  exact add_left_cancel (he.trans (add_zero a).symm)

theorem survival_gap (hq : 0 < q) (h0 : 0 ∉ A)
    (h : Trapped y w c A) (ih : Smaller A.card)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i < w i) (hcost : 2+(A.card:ℝ)+(∑ i, r i) < ∑ i, w i)
    (x : ZMod q) (hx : x ∈ A) : ∃ t z, Witness y (w-r) t z ∧ eval c z = x := by
  classical
  by_contra! hf
  have hle := card_lt_card (erase_ssubset hx)
  have hh : ((A.erase x).card:ℝ) + 1 ≤ A.card := by exact_mod_cast hle
  apply ih I y (w-r) (fun i => sub_pos.mpr (hr i).2) q hq c (A.erase x) hle
    (fun h => h0 (mem_erase.mp h).2) (by simp only [Pi.sub_apply,sum_sub_distrib]; linarith)
  intro t z hz
  refine mem_erase.mpr ⟨hf _ _ hz,h _ _ ⟨fun i => ⟨(hz.1 i).1,fun hne => ?_,(hz.1 i).2.2⟩,hz.2⟩⟩
  exact ((hz.1 i).2.1 hne).trans_le (sub_le_self _ (hr i).1)

theorem Witness.plus {s t : I → ℝ} {u z : I → ℤ} (hs : Witness y w s u)
    (ht : Witness y (w-s) t z) : Witness y w (t+s) (z+u) := by
  refine ⟨fun i => ?_,by rw [Pi.add_def,sum_add_distrib]; exact add_pos ht.2.1 hs.2.1,fun j => ?_⟩
  · obtain ⟨h₁,h₂,h₃⟩ := hs.1 i
    obtain ⟨h₄,h₅,h₆⟩ := ht.1 i
    simp only [Pi.add_apply,Pi.sub_apply] at *
    refine ⟨add_nonneg h₄ h₁,fun h => ?_,fun h => ?_⟩
    · by_cases h' : t i = 0
      · rw [h',zero_add] at h ⊢; exact h₂ h
      exact (lt_sub_iff_add_lt.mp (h₅ h'))
    rw [h₃ (by linarith),h₆ (by linarith),add_zero]
  simp only [Pi.add_apply,add_mul,sum_add_distrib,ht.2.2,hs.2.2,map_add,Int.cast_add]

theorem cost_gap (hq : 0 < q) (hw : ∀ i, 0 < w i) (h0 : 0 ∉ A)
    (hm : 3+(A.card:ℝ) < ∑ i, w i) (h : Trapped y w c A) (ih : Smaller A.card)
    (s : I → ℝ) (u : I → ℤ) (hs : Witness y w s u) : (∑ i, w i) ≤ 2+(A.card:ℝ)+(∑ i, s i) := by
  by_contra! hl
  have hu := h s u hs
  apply h0
  suffices he : eval c u = 0 by rwa [he] at hu
  apply selection_period hq hw ⟨_,hu⟩ h0 hm h ih
  intro x hx
  have hr (i) : 0 ≤ s i ∧ s i < w i := by
    refine ⟨(hs.1 i).1,?_⟩
    by_cases e : s i = 0
    · rw [e]; exact hw _
    exact (hs.1 i).2.1 e
  obtain ⟨t,z,ht,rfl⟩ := survival_gap hq h0 h ih s hr hl x hx
  rw [← map_add]
  exact h _ _ (hs.plus ht)

theorem selection_survival (hq : 0 < q) (h0 : 0 ∉ A)
    (hm : 3+(A.card:ℝ) < ∑ i, w i) (h : Trapped y w c A) (ih : Smaller A.card)
    (r : I → ℝ) (hr : ∀ i, 0 ≤ r i ∧ r i < w i) (hcost : ∑ i, r i ≤ 1)
    (x : ZMod q) (hx : x ∈ A) : ∃ t z, Witness y (w-r) t z ∧ eval c z = x :=
  survival_gap hq h0 h ih r hr (by linarith) x hx

theorem selection_cost (hq : 0 < q) (hw : ∀ i, 0 < w i) (h0 : 0 ∉ A)
    (hm : 3+(A.card:ℝ) < ∑ i, w i) (h : Trapped y w c A) (ih : Smaller A.card)
    (s : I → ℝ) (u : I → ℤ) (hs : Witness y w s u) : 1 < ∑ i, s i := by
  linarith [cost_gap hq hw h0 hm h ih s u hs]

end UniformCount.Columns
