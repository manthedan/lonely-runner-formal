module

public import UniformCount.ShortRound
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Short vector zeros in bounded rank-three charts. The threshold
is independent of the groups, the chart and the number of positions. -/

public section
namespace UniformCount.Columns
open Finset

theorem fixed_short {I : Type} [Fintype I] (y : I → XYZ) (w : I → ℝ)
    {D : ℕ} (hD : 0 < D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ i, 0 ≤ w i) → 8 < ∑ i, w i →
      ∀ (P V W : Type) [DecidableEq P] [AddCommGroup V] [AddCommGroup W]
      (a : P → V) (g : I → V), (∀ v : V, n • v = 0) →
      ∀ C : I → Finset P, Pairwise (Function.onFun Disjoint C) →
      (∀ i, (n:ℝ)*w i ≤ (C i).card) → (∀ i, ∀ p ∈ C i, a p = g i) →
      ∀ (F : V →+ W) (l : XYZ →+ W), (∀ v ∈ F.ker, D • v = 0) →
      (∀ i, 0 < w i → F (g i) = l (y i)) →
      ∃ T ⊆ univ.biUnion C, T.Nonempty ∧ ∑ p ∈ T, a p = 0 ∧ (T.card:ℝ) < (1+ε)*n := by
  classical
  by_cases h : (∀ i, 0 ≤ w i) ∧ 8 < ∑ i, w i
  swap
  · exact ⟨0,fun _ _ hw hm => (h ⟨hw,hm⟩).elim⟩
  let U := univ.filter fun i => 0 < w i
  have hU (i : U) := (mem_filter.mp i.property).2
  have hm : 8 < ∑ i : U, w i := by
    rw [sum_coe_sort,sum_subset (subset_univ U) (fun i _ hi =>
      le_antisymm (le_of_not_gt fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)) (h.1 i))]
    exact h.2
  obtain ⟨S,hS,z,t,ht,hc,he⟩ := small_supported_site (fun i : U => y i) _ hU hm ε hε
  let : Nonempty S := hS.to_subtype
  let f (i : S) := i.val.val
  obtain ⟨N,hN⟩ := short_round (fun i : S => y (f i)) _ t z hD ht
    (fun j => by rw [eval_apply]; exact he j) hc
  refine ⟨N,?_⟩
  intro n hn _ _ P V W _ _ _ a g hv C hd hw hg F l hF hl
  have hi : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  obtain ⟨T,hT,hn',hz,hlen⟩ := hN n hn _ _ _ a (g ∘ f) hv (C ∘ f)
    (fun _ _ h => hd (hi.ne h)) (fun i => hw (f i)) (fun i => hg (f i)) F l hF
    (fun i => hl _ (hU i.val))
  exact ⟨T,hT.trans (biUnion_subset.mpr fun i _ => subset_biUnion_of_mem _ (mem_univ (f i))),
    hn',hz,hlen⟩

theorem short_transfer (ε : ℝ) (hε : 0 < ε) (B X : ℕ) (hB : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P V W : Type) [DecidableEq P] [AddCommGroup V] [Finite V]
      [AddCommGroup W] (a : P → V), (∀ v : V, n • v = 0) →
      ∀ S : Finset P, (8+ε)*n < (S.card:ℝ) → S.card ≤ X*n →
      ∀ (F : V →+ W) (l : XYZ →+ W), Nat.card F.ker ≤ B →
      (∀ i ∈ S, ∃ y : XYZ, F (a i) = l y ∧ ∀ j, (y j).natAbs ≤ B) →
      ∃ T ⊆ S, T.Nonempty ∧ ∑ p ∈ T, a p = 0 ∧ (T.card:ℝ) < (1+ε)*n := by
  classical
  let T := Fintype.piFinset fun _ : Fin 3 => Icc (-(B:ℤ)) B
  have zero : (0 : XYZ) ∈ T := Fintype.mem_piFinset.mpr fun _ => by simp
  let b := T.card * B
  have hb : 0 < b := Nat.mul_pos (card_pos.mpr ⟨_,zero⟩) hB
  obtain ⟨K,w,hw⟩ := mesh (Fin b) ε hε X
  choose N hN using fun (y : Fin b → T) (u : Fin b → Fin K) =>
    fixed_short (fun i => (y i).val) (w u) (Nat.factorial_pos B) hε
  let N' := univ.sup fun y => univ.sup (N y)
  refine ⟨N'+1,?_⟩
  intro n hn P V W _ _ _ _ a hv S hlen hs F l hF hl
  have height (p) (hp : p ∈ S) : ∃ y : T, F (a p) = l y.val := by
    obtain ⟨y,hy,hbound⟩ := hl p hp
    exact ⟨⟨y,Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr (by have := hbound j; omega)⟩,hy⟩
  have small : (S.image a).card ≤ b := by
    apply (bounded_image F _ (T.image l) ?_).trans (Nat.mul_le_mul card_image_le hF)
    intro v hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy⟩ := height p hp
    exact mem_image.mpr ⟨_,y.property,hy.symm⟩
  obtain ⟨C,hd,hsub,hmass,hg⟩ := partition S a hb small
  have hsize : ((6:ℕ)+2+ε)*n < ∑ i, ((C i).card:ℝ) := by
    rw [← Nat.cast_sum,hmass]; norm_num; exact hlen
  obtain ⟨u,hu,hbig,hfit⟩ := hw n 6 (by omega) (fun i => (C i).card)
    (fun i => (card_le_card (hsub i)).trans hs) hsize
  norm_num at hbig
  have pick (i : Fin b) : ∃ (g : V) (y : T), (∀ p ∈ C i, a p = g) ∧ F g = l y.val := by
    rcases (C i).eq_empty_or_nonempty with hi|⟨p,hp⟩
    · exact ⟨0,⟨_,zero⟩,by simp [hi],by simp⟩
    obtain ⟨y,hy⟩ := height p (hsub i hp)
    exact ⟨a p,y,fun r hr => hg i r hr p hp,hy⟩
  choose g y hy using pick
  have hn' : N y u ≤ n := (le_sup (f := N y) (mem_univ u)).trans
    ((le_sup (f := fun y => univ.sup (N y)) (mem_univ y)).trans (show N' ≤ n by omega))
  have kill (v) (h : v ∈ F.ker) : B.factorial • v = 0 := by
    have hdiv := (addOrderOf_dvd_natCard (⟨v,h⟩ : F.ker)).trans (Nat.dvd_factorial Nat.card_pos hF)
    exact congrArg (fun t : F.ker => t.val) (addOrderOf_dvd_iff_nsmul_eq_zero.mp hdiv)
  obtain ⟨U,hU,he⟩ := hN y u n hn' hu hbig P V W a g hv C hd hfit (fun i => (hy i).1)
    F l kill (fun i _ => (hy i).2)
  exact ⟨U,hU.trans (biUnion_subset.mpr fun i _ => hsub i),he⟩

end UniformCount.Columns
