module

public import CoprimeThirds.Definitions

/-! # The full group preserving a uniform partition

Label the points by a fiber and a position inside it. Permuting the two
coordinates independently gives transitivity. Every permutation inducing
a bijection of the labels belongs to this imprimitive group.
-/

@[expose] public section
namespace CoprimeThirds.Imprimitive
open Equiv Finset MulAction
open scoped Pointwise

variable {n b : ℕ} {β : Type}

private def preserving (f : Fin n → β) : Subgroup (Perm (Fin n)) where
  carrier := {τ | ∀ x y, f (τ x) = f (τ y) ↔ f x = f y}
  one_mem' := fun _ _ => Iff.rfl
  mul_mem' := by
    intro σ τ hσ hτ x y
    exact (hσ (τ x) (τ y)).trans (hτ x y)
  inv_mem' := by
    intro σ hσ x y
    simpa using (hσ (σ⁻¹ x) (σ⁻¹ y)).symm

private lemma preserving_transitive [DecidableEq β] (f : Fin n → β)
    (hf : ∀ i, #{x | f x = i} = b) : IsPretransitive (preserving f) (Fin n) := by
  let fiber (i : β) : {x // f x = i} ≃ Fin b :=
    Fintype.equivFinOfCardEq ((Fintype.card_subtype _).trans (hf i))
  let e := (sigmaFiberEquiv f).symm.trans (sigmaEquivProdOfEquiv fiber)
  have he (x : Fin n) : (e x).1 = f x := rfl
  constructor
  intro x y
  let p := swap (e x).1 (e y).1
  let q := swap (e x).2 (e y).2
  let τ : Perm (Fin n) := (e.trans (prodCongr p q)).trans e.symm
  have ht (z : Fin n) : e (τ z) = (p (e z).1, q (e z).2) := e.apply_symm_apply _
  have hm : τ ∈ preserving f := by
    intro a b
    rw [← he,← he (τ b),ht,ht]
    exact p.injective.eq_iff
  refine ⟨⟨τ,hm⟩,show τ x = y from e.injective ?_⟩
  rw [ht]
  simp [p,q]

private lemma fiber_block (f : Fin n → β) (x : Fin n) :
    IsBlock (preserving f) {y | f y = f x} := by
  have he (g : preserving f) (y : Fin n) :
      y ∈ g • {z | f z = f x} ↔ f y = f (g • x) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem,Set.mem_ofPred_eq]
    have h : f (g • (g⁻¹ • y)) = f (g • x) ↔ f (g⁻¹ • y) = f x := g.property _ _
    simpa using h.symm
  intro g k hne
  apply Set.disjoint_left.mpr
  intro y hyg hyk
  have heq := ((he g y).mp hyg).symm.trans ((he k y).mp hyk)
  apply hne
  ext z
  rw [he,he,heq]

/-- The full stabilizer of a uniform nontrivial partition is transitive,
imprimitive and contains the given permutation of its blocks. -/
theorem block_group (σ : Perm (Fin n)) {β : Type} [Fintype β] [DecidableEq β]
    (f : Fin n → β) (g : Perm β) (h : ∀ x, f (σ x) = g (f x))
    (hb : 1 < b) (hlt : b < n) (hf : ∀ i, #{x | f x = i} = b) :
    ∃ H : Subgroup (Perm (Fin n)), IsPretransitive H (Fin n) ∧ ¬ IsPreprimitive H (Fin n) ∧
      σ ∈ H ∧ ∀ τ, τ ∈ H ↔ ∀ x y, (f (τ x) = f (τ y) ↔ f x = f y) := by
  refine ⟨preserving f,preserving_transitive f hf,?_,?_,fun _ => Iff.rfl⟩
  · intro hp
    let x : Fin n := ⟨b,hlt⟩
    have he : {y | f y = f x}.ncard = b := by
      simpa using (Set.ncard_coe_finset ({y | f y = f x} : Finset (Fin n))).trans (hf (f x))
    rcases hp.isTrivialBlock_of_isBlock (fiber_block f x) with hs|hu
    · exact Set.not_subsingleton_iff.mpr
        (Set.one_lt_ncard_iff_nontrivial.mp (he.symm ▸ hb)) hs
    · rw [hu,Set.ncard_univ,Nat.card_eq_fintype_card,Fintype.card_fin] at he
      exact hlt.ne he.symm
  · intro x y
    rw [h,h,g.injective.eq_iff]

end CoprimeThirds.Imprimitive
