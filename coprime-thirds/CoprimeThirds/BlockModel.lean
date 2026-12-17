module

public import CoprimeThirds.BlockCellSum

/-! # Transporting permutation models and their fibers -/

@[expose] public section
namespace CoprimeThirds.Imprimitive
open Equiv Equiv.Perm Finset

/-- Equal complete partitions determine an isomorphism even when the permutations
are presented on different finite types. -/
theorem perm_intertwiner {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (σ : Perm α) (τ : Perm β) (h : σ.partition.parts = τ.partition.parts) :
    ∃ e : α ≃ β, ∀ x, e (σ x) = τ (e x) := by
  have hc : Fintype.card α = Fintype.card β := by
    rw [← σ.partition.parts_sum,h,τ.partition.parts_sum]
  let e := Fintype.equivOfCardEq hc
  let f : α ≃ {x : β // True} := e.trans (subtypeUnivEquiv fun _ => trivial).symm
  have ht : IsConj (σ.extendDomain f) τ := by
    rw [isConj_iff_cycleType_eq,cycleType_extendDomain,← filter_parts_partition_eq_cycleType,
      h,filter_parts_partition_eq_cycleType]
  obtain ⟨g,hg⟩ := isConj_iff.mp ht
  refine ⟨e.trans g, fun x => ?_⟩
  change g (e (σ x)) = τ (g (e x))
  have he : σ.extendDomain f (e x) = e (σ x) := extendDomain_apply_image σ f x
  rw [← hg,Perm.mul_apply,show g⁻¹ (g (e x)) = e x from g.symm_apply_apply _,Perm.mul_apply,he]

theorem sum_fibers {α β γ δ : Type} [Fintype α] [Fintype γ] [DecidableEq β] [DecidableEq δ]
    {b : ℕ} {f : α → β} {g : γ → δ}
    (hf : ∀ i, #(univ.filter fun x => f x = i) = b)
    (hg : ∀ i, #(univ.filter fun x => g x = i) = b) :
    ∀ i, #(univ.filter fun x => Sum.map f g x = i) = b := by
  intro i
  rw [card_sum_filter]
  cases i with
  | inl i => simpa using hf i
  | inr i => simpa using hg i

/-- Combine the point and block models of the individual cells by disjoint union,
then transport the resulting block map to the specified permutation. -/
theorem block_model {n : ℕ}
    (hcell : ∀ {s : Multiset ℕ} {b : ℕ}, 1 < b → Cell b s →
      ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (_ : DecidableEq α) (_ : DecidableEq β)
        (τ : Perm α) (g : Perm β) (f : α → β),
        τ.partition.parts = s ∧ (∀ x, f (τ x) = g (f x)) ∧ ∀ i, #{x | f x = i} = b)
    (σ : Perm (Fin n)) {D : Multiset (Multiset ℕ)} {b : ℕ} (hb : 1 < b)
    (hD : D.join = σ.partition.parts) (hc : ∀ s ∈ D, Cell b s) :
    ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (g : Perm β) (f : Fin n → β),
      (∀ x, f (σ x) = g (f x)) ∧ ∀ i, #{x | f x = i} = b := by
  have models (d : Multiset (Multiset ℕ)) (hd : ∀ s ∈ d, Cell b s) :
      ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (_ : DecidableEq α) (_ : DecidableEq β)
        (τ : Perm α) (g : Perm β) (f : α → β),
        τ.partition.parts = d.join ∧ (∀ x, f (τ x) = g (f x)) ∧ ∀ i, #{x | f x = i} = b := by
    induction d using Multiset.induction_on with
    | empty =>
      refine ⟨Empty,Empty,inferInstance,inferInstance,inferInstance,inferInstance,1,1,id,
        ?_,fun x => rfl,fun i => nomatch i⟩
      simp [parts_partition]
    | cons s d ih =>
      obtain ⟨α,β,_,_,_,_,τ,g,f,ht,hf,hn⟩ := hcell hb (hd s (Multiset.mem_cons_self ..))
      obtain ⟨α',β',_,_,_,_,τ',g',f',ht',hf',hn'⟩ :=
        ih (fun t h => hd t (Multiset.mem_cons_of_mem h))
      refine ⟨α ⊕ α',β ⊕ β',inferInstance,inferInstance,inferInstance,inferInstance,
        Perm.sumCongr τ τ',Perm.sumCongr g g',Sum.map f f',?_,?_,sum_fibers hn hn'⟩
      · rw [parts_sumCongr,ht,ht',Multiset.join_cons]
      rintro (x|x)
      · exact congrArg Sum.inl (hf x)
      exact congrArg Sum.inr (hf' x)
  obtain ⟨α,β,_,_,_,_,τ,g,f,ht,hf,hn⟩ := models D hc
  obtain ⟨e,he⟩ := perm_intertwiner σ τ (ht.trans hD).symm
  refine ⟨β,inferInstance,inferInstance,g,f ∘ e,?_,?_⟩
  · intro x
    simp only [Function.comp_apply,he,hf]
  intro i
  exact (card_equiv e (fun x => by simp)).trans (hn i)

end CoprimeThirds.Imprimitive
