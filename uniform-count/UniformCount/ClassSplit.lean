module

public import UniformCount.FullClasses
public import UniformCount.PoolSection
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith

/-! Finite preparation of the classes in Limits §6. A vector class is
either left intact or split into at most (m-1)! constant classes at a
loss of at most 2m positions. Empty slots are allowed. -/

public section
namespace UniformCount.Columns
open Finset

variable {P G V : Type} {q b : ℕ}

theorem partition [DecidableEq G] (S : Finset P) (a : P → G) (hb : 0 < b)
    (h : (S.image a).card ≤ b) :
    ∃ C : Fin b → Finset P, Pairwise (Function.onFun Disjoint C) ∧
      (∀ i, C i ⊆ S) ∧ (∑ i, (C i).card) = S.card ∧
      ∀ i, ∀ p ∈ C i, ∀ r ∈ C i, a p = a r := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (S.image a) ≤ Fintype.card (Fin b) by simpa using h)
  let tag (p) := if h : p ∈ S then e ⟨a p,mem_image_of_mem _ h⟩ else ⟨0,hb⟩
  let C i := S.filter fun p => tag p = i
  refine ⟨C,fun _ _ hij => disjoint_left.mpr fun _ hp hr =>
    hij ((mem_filter.mp hp).2.symm.trans (mem_filter.mp hr).2),fun _ => filter_subset ..,
    (card_eq_sum_card_fiberwise (f := tag) (fun _ _ => mem_univ _)).symm,?_⟩
  intro i p hp r hr
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  obtain ⟨hr,he'⟩ := mem_filter.mp hr
  have ht := he.trans he'.symm
  simp only [tag,dite_eq_left hp,dite_eq_left hr] at ht
  exact congrArg Subtype.val (e.injective ht)

variable [AddCommGroup G] [AddCommGroup V] [Finite G]

theorem lift_count [DecidableEq G] (S : Finset P) (a : P → G) {ι : ZMod q →+ G}
    (π : G →+ V) (he : π.ker = ι.range) (hb : 0 < b)
    (hv : ∀ i ∈ S, ∀ j ∈ S, π (a i) = π (a j))
    (hc : ∀ i ∈ S, ∀ j ∈ S, b • a i = b • a j) :
    (S.image a).card ≤ b := by
  rcases S.eq_empty_or_nonempty with h | ⟨i,hi⟩
  · simp [h]
  let K := π.ker ⊓ (b • AddMonoidHom.id G).ker
  have h := cyclic_kernel_bound π he K hb (fun _ hx _ => hx.2)
  have hbot : K.map π = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact AddMonoidHom.mem_ker.mp hx.1
  rw [hbot,AddSubgroup.card_bot,mul_one] at h
  have mem (x : S.image a) : x.val-a i ∈ K := by
    obtain ⟨j,hj,hj'⟩ := mem_image.mp x.property
    rw [← hj']
    exact ⟨AddMonoidHom.mem_ker.mpr (by rw [map_sub,hv _ hj _ hi,sub_self]),
      show b • (a j-a i) = 0 by rw [smul_sub,hc _ hj _ hi,sub_self]⟩
  have inj := Nat.card_le_card_of_injective (fun x : S.image a => (⟨_,mem x⟩ : K))
    (fun _ _ h => Subtype.ext (sub_left_injective (congrArg (fun t : K => t.val) h)))
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at inj
  exact inj.trans h

theorem prepare (S : Finset P) (a : P → G) {ι : ZMod q →+ G}
    (π : G →+ V) (he : π.ker = ι.range) (m : ℕ)
    (hv : ∀ i ∈ S, ∀ j ∈ S, π (a i) = π (a j)) :
    ∃ (C : Fin (m-1).factorial → Finset P) (g : Fin (m-1).factorial → G),
      Pairwise (Function.onFun Disjoint C) ∧ (∀ i, C i ⊆ S) ∧
      S.card ≤ (∑ i, (C i).card) + 2*m ∧
      (∀ i, ∀ p ∈ C i, π (a p) = π (g i)) ∧ ∀ i, Ready m a (C i) (g i) := by
  classical
  let b := (m-1).factorial
  have hb : 0 < b := Nat.factorial_pos _
  suffices h : ∃ C : Fin b → Finset P, Pairwise (Function.onFun Disjoint C) ∧
      (∀ i, C i ⊆ S) ∧ S.card ≤ (∑ i, (C i).card)+2*m ∧
      ∀ i, ∀ p ∈ C i, Ready m a (C i) (a p) by
    obtain ⟨C,hd,hs,hsize,hr⟩ := h
    have ex (i) : ∃ g, (∀ p ∈ C i, π (a p) = π g) ∧ Ready m a (C i) g := by
      rcases (C i).eq_empty_or_nonempty with h | ⟨p,hp⟩
      · exact ⟨0,by simp [h],by simp [Ready,h]⟩
      exact ⟨a p,fun r h => hv _ (hs i h) _ (hs i hp),hr i p hp⟩
    choose g hg using ex
    exact ⟨C,g,hd,hs,hsize,fun i => (hg i).1,fun i => (hg i).2⟩
  by_cases h : ∃ W ⊆ S, S.card ≤ W.card + 2*m ∧
      ∀ i ∈ W, ∀ j ∈ W, b • a i = b • a j
  · obtain ⟨W,hw,hl,hc⟩ := h
    obtain ⟨C,hd,hs,hsize,heq⟩ := partition W a hb
      (lift_count W a π he hb (fun _ h _ h' => hv _ (hw h) _ (hw h')) hc)
    exact ⟨C,hd,fun i => (hs i).trans hw,hsize.symm ▸ hl,
      fun i p hp _ r hr => heq i r hr p hp⟩
  let j : Fin b := ⟨0,hb⟩
  let C (i : Fin b) := if i = j then S else ∅
  refine ⟨C,?_,fun i => by unfold C; split <;> simp,?_,?_⟩
  · intro i l hil
    change Disjoint (C i) (C l)
    by_cases hi : i = j
    · subst i; simp [C,Ne.symm hil]
    simp [C,hi]
  · exact (show S.card ≤ ∑ i, (C i).card by
      simpa [C] using (single_le_sum (f := fun i => (C i).card)
        (fun _ _ => Nat.zero_le _) (mem_univ j))).trans (Nat.le_add_right ..)
  intro i p hp
  by_cases hi : i = j
  · subst i; simp only [C,ite_true]; exact fun h' => (h h').elim
  simp [C,hi] at hp

end UniformCount.Columns
