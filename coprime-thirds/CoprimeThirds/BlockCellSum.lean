module

public import CoprimeThirds.Definitions

/-! # Cycle partitions on disjoint unions

The two extensions of the given permutations move disjoint sets of
points. Their cycle types add, as do the counts of fixed points.
-/

@[expose] public section
namespace CoprimeThirds.Imprimitive

open Equiv Equiv.Perm Finset
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem cycleType_sumCongr (σ : Perm α) (τ : Perm β) :
    (Perm.sumCongr σ τ).cycleType = σ.cycleType + τ.cycleType := by
  classical
  let l := Equiv.ofInjective (Sum.inl : α → α ⊕ β) Sum.inl_injective
  let r := Equiv.ofInjective (Sum.inr : β → α ⊕ β) Sum.inr_injective
  have hl (y : β) : (σ.extendDomain l) (Sum.inr y) = Sum.inr y :=
    extendDomain_apply_not_subtype _ _ (by simp)
  have hr (x : α) : (τ.extendDomain r) (Sum.inl x) = Sum.inl x :=
    extendDomain_apply_not_subtype _ _ (by simp)
  have hd : Perm.Disjoint (σ.extendDomain l) (τ.extendDomain r) := by
    rintro (x|y)
    · exact .inr (hr x)
    · exact .inl (hl y)
  have he : Perm.sumCongr σ τ = σ.extendDomain l * τ.extendDomain r := by
    ext i
    cases i with
    | inl x =>
      rw [Perm.mul_apply,hr]
      exact (extendDomain_apply_image σ l x).symm
    | inr y =>
      rw [Perm.mul_apply,show τ.extendDomain r (Sum.inr y) = Sum.inr (τ y)
        from extendDomain_apply_image τ r y,hl]
      rfl
  rw [he,hd.cycleType_mul,cycleType_extendDomain,cycleType_extendDomain]

theorem parts_sumCongr (σ : Perm α) (τ : Perm β) :
    (Perm.sumCongr σ τ).partition.parts = σ.partition.parts + τ.partition.parts := by
  have hc : Fintype.card (α ⊕ β) - #(Perm.sumCongr σ τ).supportFinset =
      Fintype.card α - #σ.supportFinset + (Fintype.card β - #τ.supportFinset) := by
    rw [Fintype.card_sum,← sum_cycleType,cycleType_sumCongr,Multiset.sum_add,
      sum_cycleType,sum_cycleType]
    have ha := card_le_univ σ.supportFinset
    have hb := card_le_univ τ.supportFinset
    omega
  rw [parts_partition,parts_partition,parts_partition,cycleType_sumCongr,hc,
    Multiset.replicate_add]
  ac_rfl

omit [DecidableEq α] [DecidableEq β] in
theorem card_sum_filter (P : α ⊕ β → Prop) [DecidablePred P] :
    #{x | P x} = #{x : α | P (Sum.inl x)} + #{y : β | P (Sum.inr y)} := by
  simp only [card_filter,Fintype.sum_sum_type]

end CoprimeThirds.Imprimitive
