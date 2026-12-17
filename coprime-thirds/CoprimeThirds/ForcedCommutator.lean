module

public import CoprimeThirds.ForcedOverlap

/-! # From an intersection of size one to a three-cycle

When the supports intersect in one point, the commutator moves precisely
that point and its two preimages. Jordan's theorem then applies.
-/

@[expose] public section
namespace CoprimeThirds.Forced
open Equiv Equiv.Perm Finset MulAction
variable {n : ℕ} {σ τ : Perm (Fin n)} {H : Subgroup (Perm (Fin n))}
    {S : Finset (Fin n)} {a : Fin n}

private lemma overlap (h : σ.supportFinset ∩ τ.supportFinset = {a}) (x : Fin n) :
    σ x ≠ x ∧ τ x ≠ x ↔ x = a := by
  rw [← mem_supportFinset_iff,← mem_supportFinset_iff,← mem_inter,h,mem_singleton]

private lemma separate (h : σ.supportFinset ∩ τ.supportFinset = {a}) : σ a ≠ τ a := by
  obtain ⟨hu,hv⟩ := (overlap h a).mpr rfl
  intro he
  apply hu
  apply (overlap h _).mp
  exact ⟨σ.injective.ne hu,he.symm ▸ τ.injective.ne hv⟩

private lemma commutator_support (h : σ.supportFinset ∩ τ.supportFinset = {a}) :
    ((τ * σ)⁻¹ * (σ * τ)).supportFinset = {a,σ⁻¹ a,τ⁻¹ a} := by
  ext x
  rw [mem_supportFinset_iff,Perm.mul_apply,ne_eq,Perm.inv_eq_iff_eq,Perm.mul_apply,
    Perm.mul_apply,mem_insert,mem_insert,mem_singleton,Perm.eq_inv_iff_eq,Perm.eq_inv_iff_eq]
  obtain ⟨hu,hv⟩ := (overlap h a).mpr rfl
  by_cases he : x = a
  · subst x
    have hσ : σ (τ a) = τ a := by
      by_contra hb
      exact hv ((overlap h _).mp ⟨hb,τ.injective.ne hv⟩)
    have hτ : τ (σ a) = σ a := by
      by_contra hb
      exact hu ((overlap h _).mp ⟨σ.injective.ne hu,hb⟩)
    rw [hσ,hτ]
    exact iff_of_true (separate h).symm (.inl rfl)
  by_cases hx : σ x = x
  · rw [hx,or_iff_right he,or_iff_right he]
    by_cases hy : τ x = x
    · simp [hy,hx,he]
    · exact ⟨fun he' => (overlap h _).mp ⟨he',τ.injective.ne hy⟩,
        fun he' => ((overlap h _).mpr he').1⟩
  · have hy : τ x = x := by
      by_contra hy
      exact he ((overlap h _).mp ⟨hx,hy⟩)
    rw [hy,or_iff_right he,or_iff_left he,eq_comm]
    exact ⟨fun he' => (overlap h _).mp ⟨σ.injective.ne hx,he'⟩,
      fun he' => ((overlap h _).mpr he').2⟩

lemma commutator_three (h : #(σ.supportFinset ∩ τ.supportFinset) = 1) :
    ((τ * σ)⁻¹ * (σ * τ)).IsThreeCycle := by
  obtain ⟨a,he⟩ := card_eq_one.mp h
  have hi : σ⁻¹.supportFinset ∩ τ⁻¹.supportFinset = {a} := by
    rwa [supportFinset_inv,supportFinset_inv]
  obtain ⟨hu,hv⟩ := (overlap hi a).mpr rfl
  have ha : a ∉ ({σ⁻¹ a,τ⁻¹ a} : Finset (Fin n)) := by
    rw [mem_insert,mem_singleton]; exact not_or.mpr ⟨hu.symm,hv.symm⟩
  have hb : σ⁻¹ a ∉ ({τ⁻¹ a} : Finset (Fin n)) := by
    rw [mem_singleton]; exact separate hi
  rw [← card_supportFinset_eq_three_iff,commutator_support he,card_insert_of_notMem ha,
      card_insert_of_notMem hb,card_singleton]

lemma contains_alternating (hp : IsPreprimitive H (Fin n)) (hn : 441 ≤ n)
    (hs : σ ∈ H) (h : Rotation σ S 3)
    (ht : τ ∈ H) (hne : τ.supportFinset.Nonempty) (hc : #τ.supportFinset ≤ 12) :
    alternatingGroup (Fin n) ≤ H := by
  obtain ⟨u,hu,v,hv,hinter⟩ := singleton_inter hp hn hs h ht hne hc
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hp (commutator_three hinter)
    (H.mul_mem (H.inv_mem (H.mul_mem hv hu)) (H.mul_mem hu hv))

end CoprimeThirds.Forced
