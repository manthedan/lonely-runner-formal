module

public import CoprimeThirds.Definitions
public import CoprimeThirds.BlockCellSum
public import CoprimeThirds.MultiplesAux

/-! # Realizing the cycles above one orbit of blocks

Give each cycle of length d its own copy of the rotation of Fin d.
When u divides d, reduction modulo u advances the block label by one
and contributes d/u points to each fiber. Disjoint union preserves
this labeling and adds the fiber sizes.
-/

@[expose] public section
namespace CoprimeThirds.Imprimitive

open Equiv Equiv.Perm Finset

private lemma rotation_parts {d : ℕ} (hd : 0 < d) :
    (finRotate d).partition.parts = {d} := by
  rcases eq_or_ne d 1 with h|h
  · subst d
    rw [parts_partition,show finRotate 1 = 1 from finRotate_one,cycleType_one,
      supportFinset_one,Fintype.card_fin,card_empty,Nat.sub_zero,Multiset.replicate_one,zero_add]
  · have h2 : 2 ≤ d := by omega
    rw [parts_partition,cycleType_finRotate_of_le h2,supportFinset_finRotate_of_le h2,
      card_univ,Nat.sub_self,Multiset.replicate_zero,add_zero]

private lemma rotation_label {d u : ℕ} [NeZero d] [NeZero u] (hd : u ∣ d) :
    ∃ f : Fin d → ZMod u, (∀ x, f (finRotate d x) = f x + 1) ∧
      ∀ i, #{x | f x = i} = d/u := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  let f := ZMod.castHom hd (ZMod u)
  refine ⟨f,fun x => ?_,fun i => ?_⟩
  · rw [finRotate_apply]
    let y : ZMod (m+1) := x
    change f (y + 1) = f y + 1
    rw [map_add,map_one]
  · exact card_cast_fiber hd i

/-- All cycles rotate the same set of labels, independent of their lengths. -/
private lemma common_labels {s : Multiset ℕ} {u : ℕ} [NeZero u]
    (hs : ∀ d ∈ s, 0 < d ∧ u ∣ d) :
    ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (σ : Perm α) (f : α → ZMod u),
      σ.partition.parts = s ∧ (∀ x, f (σ x) = f x + 1) ∧
      ∀ i, #{x | f x = i} = s.sum/u := by
  induction s using Multiset.induction_on with
  | empty =>
    refine ⟨Empty,inferInstance,inferInstance,1,Empty.elim,?_,fun x => x.elim,?_⟩
    · simp [parts_partition]
    · intro i
      simp
  | cons d s ih =>
    obtain ⟨hp,hd⟩ := hs d (by simp)
    let : NeZero d := ⟨hp.ne'⟩
    obtain ⟨f,hf,hfc⟩ := rotation_label hd
    obtain ⟨α,_,_,τ,g,ht,hg,hgc⟩ := ih (fun j hj => hs _ (Multiset.mem_cons_of_mem hj))
    refine ⟨Fin d ⊕ α,inferInstance,inferInstance,Perm.sumCongr (finRotate d) τ,
      Sum.elim f g,?_,?_,?_⟩
    · rw [parts_sumCongr,rotation_parts hp,ht,Multiset.singleton_add]
    · rintro (x|x)
      · exact hf x
      · exact hg x
    · intro i
      rw [card_sum_filter,Multiset.sum_cons,Nat.add_div_of_dvd_right hd]
      exact congrArg₂ (· + ·) (hfc i) (hgc i)

theorem cell_model {s : Multiset ℕ} {b : ℕ} (_hb : 1 < b) (hc : Cell b s) :
    ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (_ : DecidableEq α) (_ : DecidableEq β)
      (σ : Equiv.Perm α) (g : Equiv.Perm β) (f : α → β),
      σ.partition.parts = s ∧ (∀ x, f (σ x) = g (f x)) ∧
      ∀ i, (Finset.univ.filter fun x => f x = i).card = b := by
  obtain ⟨u,hu,hs,hd⟩ := hc
  let : NeZero u := ⟨hu.ne'⟩
  obtain ⟨α,_,_,σ,f,hσ,hf,hcard⟩ := common_labels hd
  rw [hs,Nat.mul_div_cancel_left _ hu] at hcard
  exact ⟨α,ZMod u,inferInstance,inferInstance,inferInstance,inferInstance,
    σ,Equiv.addRight 1,f,hσ,hf,hcard⟩

end CoprimeThirds.Imprimitive
