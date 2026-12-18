module

public import UniformCount.ClassRelations
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Abel

/-! The lattice of Groups (3) in unscaled coordinates. The relevant
subgroup consists of all sites mapping to a kernel coset. It can strictly
contain the n-multiples of the column lattice. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Switch

variable {I P G V Λ : Type} [Fintype I] [DecidableEq I] [DecidableEq P]
  [AddCommGroup G] [AddCommGroup V] [AddCommGroup Λ] {q n : ℕ}

def counts (tag : P → I) (T : Finset P) : I → ℤ :=
  fun i => (T.filter fun p => tag p = i).card

omit [DecidableEq P] in
theorem count_sum (tag : P → I) (l : I → Λ) (T : Finset P) :
    eval l (counts tag T) = ∑ p ∈ T, l (tag p) := by
  rw [← sum_fiberwise_of_maps_to' (s := T) (t := univ) (g := tag)
    (fun _ _ => mem_univ _) l]
  simp [eval,counts,sum_const]

def spanMoves (S : Finset P) (a : P → G) (l : P → Λ) (R : ℕ) :=
  AddSubgroup.closure {x | ∃ e, Balanced S l R e ∧ delta a e = x}

def sites (f : Λ →+ G) (ι : ZMod q →+ G) := ι.range.comap f

omit [DecidableEq P] in
theorem incidence (tag : P → I) (l : I → Λ) (a : P → G) (S : Finset P)
    (f : Λ →+ G) (ι : ZMod q →+ G) (h : ∀ p ∈ S, f (l (tag p)) = a p)
    (T : Finset P) (ht : T ⊆ S) (c : ZMod q) (hc : ∑ p ∈ T, a p = ι c) :
    eval l (counts tag T) ∈ sites f ι ∧ f (eval l (counts tag T)) = ι c := by
  have he : f (eval l (counts tag T)) = ι c := by
    rw [count_sum,map_sum,sum_congr rfl (fun p hp => h p (ht hp)),hc]
  exact ⟨⟨c,he.symm⟩,he⟩

theorem coset {f : Λ →+ G} (ι : ZMod q →+ G) (x : Λ) (c : ZMod q)
    (h : f x = ι c) (d : ZMod q) : f x = ι d ↔ d-c ∈ ι.ker := by
  rw [h,AddMonoidHom.mem_ker,map_sub,sub_eq_zero,eq_comm]

theorem all_multiples (π : G →+ V) (ι : ZMod q →+ G)
    (he : π.ker = ι.range) (hn : ∀ v : V, n • v = 0) (K : AddSubgroup G)
    (f : Λ →+ G ⧸ K) (x : Λ) :
    n • x ∈ sites f ((QuotientAddGroup.mk' K).comp ι) := by
  rw [sites,AddSubgroup.mem_comap,map_nsmul]
  obtain ⟨g,hg⟩ := QuotientAddGroup.mk'_surjective K (f x)
  have hm : n • g ∈ ι.range := by rw [← he,AddMonoidHom.mem_ker,map_nsmul,hn]
  obtain ⟨c,hc⟩ := hm
  exact ⟨c,by rw [AddMonoidHom.comp_apply,hc,map_nsmul,hg]⟩

omit [DecidableEq I] in
theorem restrict_columns (y : I → Λ) :
    ∃ l : I → (eval y).range, ∀ i, (l i).val = y i := by
  classical
  have h (i) : y i ∈ (eval y).range :=
    ⟨Pi.single i 1,by simp [eval,Pi.single_apply,ite_smul]⟩
  exact ⟨fun i => ⟨_,h i⟩,fun _ => rfl⟩

omit [DecidableEq I] in
theorem projected (y : I → Λ) :
    ∃ R : ℕ, 2 ≤ R ∧ ∃ l : I → (eval y).range, (∀ i, (l i).val = y i) ∧
    ∀ (P G : Type) [DecidableEq P] [AddCommGroup G] (S : Finset P)
      (tag : P → I) (a : P → G) [DecidableEq I],
      (∀ i, R ≤ (S.filter fun p => tag p = i).card) →
      let K := spanMoves S a (y ∘ tag) R
      ∃ f : (eval y).range →+ G ⧸ K, ∀ p ∈ S, f (l (tag p)) = QuotientAddGroup.mk' K (a p) := by
  obtain ⟨R,hr,hf⟩ := factor y
  obtain ⟨l,hl⟩ := restrict_columns y
  refine ⟨R,hr,l,hl,?_⟩
  intro P G _ _ S tag a _ hs K
  let u := QuotientAddGroup.mk' K
  obtain ⟨f,h⟩ := hf P (G ⧸ K) S tag (u ∘ a) hs (by
    intro e he
    have hm : delta a e ∈ K := AddSubgroup.subset_closure ⟨e,he,rfl⟩
    rw [show delta (u ∘ a) e = u (delta a e) by simp [delta]]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hm)
  refine ⟨f,fun p hp => ?_⟩
  obtain ⟨h',he⟩ := h p hp
  rw [show l (tag p) = ⟨_,h'⟩ from Subtype.ext (hl _)]
  exact he

/-- The exchange subgroup projects into the common kernel of the rows. -/
theorem span_le (S : Finset P) (a : P → G) (l : P → Λ) (R : ℕ)
    (F : G →+ V) (u : Λ →+ V) (h : ∀ i ∈ S, F (a i) = u (l i)) :
    spanMoves S a l R ≤ F.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨e,he,rfl⟩
  have step (T : Finset P) (ht : T ⊆ e.used) :
      F (∑ p ∈ T, a p) = u (∑ p ∈ T, l p) := by
    rw [map_sum,map_sum]
    exact sum_congr rfl fun p hp => h p (he.1 (ht hp))
  change F (delta a e) = 0
  rw [delta,map_sub,step _ subset_union_right,step _ subset_union_left,
    ← map_sub,show (∑ p ∈ e.right, l p) - ∑ p ∈ e.left, l p = 0 from he.2.2.2,map_zero]

end UniformCount.Columns
