module

public import RankThree.ManyTargets
public import RankThree.SmallTargets

/-! Quotient planes with few positions off one line. -/
public section
namespace RankThree
open Finset Module
open scoped Classical
variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] {p q : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

theorem thin_line (W V : Submodule (ZMod p) G) (hd : finrank (ZMod p) G = 3)
    (hw : finrank (ZMod p) W = 1) (hv : finrank (ZMod p) V = 2) (hwv : W ≤ V)
    (S T : Finset ι) (hst : Disjoint S T) (y : ι → G)
    (hy : ∀ i ∈ S, y i ∈ V ∧ y i ∉ W)
    (hs : p+1 ≤ S.card) (ht : T.card ≤ 2*p-2) {M : ℤ} (hm : 0 ≤ M)
    (he : 200*M < ((p*q : ℕ) : ℤ)) (f : Finset ι → ℤ) (c : ι → ZMod (p*q))
    (hc : ∀ J ⊆ S ∪ T, ∑ i ∈ J, y i ∈ W →
      |f J| ≤ M ∧ (f J : ZMod (p*q)) = ∑ i ∈ J, c i)
    (d : ℕ) (hp : p ≤ d) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + 2*(p-1) < (S ∪ T).card) :
    ∑ J ∈ (S ∪ T).powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  have hq : 1 ≤ q := by by_contra! hh; rw [show q = 0 by omega, mul_zero] at he; omega
  have : NeZero (p*q) := ⟨(Nat.mul_pos (Fact.out : p.Prime).pos hq).ne'⟩
  obtain ⟨l, hl⟩ := separating_line W V hw hv hwv
  let a := fun i => l (y i)
  let P := fun J : Finset ι => ∑ i ∈ J, y i ∈ V
  have ha (i) (hi : i ∈ S) : a i ≠ 0 :=
    fun h => (hy i hi).2 ((hl _).mpr ⟨(hy i hi).1, h⟩)
  have heq (I : Finset ι) (hi : I ⊆ S) (J : Finset ι) (hj : J ⊆ T) :
      ∑ i ∈ I ∪ J, y i ∈ W ↔ P J ∧ (∑ i ∈ I, a i) = -(∑ i ∈ J, a i) := by
    have hI : ∑ i ∈ I, y i ∈ V := V.sum_mem fun i h => (hy i (hi h)).1
    rw [sum_union (hst.mono hi hj), hl, V.add_mem_iff_right hI, map_add, map_sum, map_sum,
      add_eq_zero_iff_eq_neg]
  have h : Fibers S T P a c f M := by
    refine ⟨hst, by omega, cyclic_cover a S ha (by omega), ?_⟩
    intro I hi J hj hJ hj'
    rw [← sum_union (hst.mono hi hj)]
    exact hc _ (union_subset_union hi hj) ((heq I hi J hj).mpr ⟨hJ,hj'⟩)
  let D := targets T P a
  by_cases hsize : D.card + S.card < 2*p
  · let x := fun i => ((c i).val : ℤ)
    obtain ⟨g,r,hg,hsplit⟩ := h.factor x 0 (by simp [x])
    refine small_targets W V hd hw hv hwv S T hst y (fun i hi => (hy i hi).1)
      l hl D ?_ hsize ht hq f x g _ r hg ?_ d hp F hF hT
    · intro J hj hz
      exact mem_targets.mpr ⟨J,hj,hz,by rw [map_sum]⟩
    intro I hi J hj hz
    exact (heq I hi J hj).mp hz |>.elim (hsplit I hi J hj)
  obtain ⟨x,g,v,hg,hsplit⟩ := h.exact hm he ha hs (by change 2*p ≤ _ + D.card; omega)
    (by simp [P])
  refine split_cancel W V hd hw hv hwv S T hst y (fun i hi => (hy i hi).1)
    f x g ?_ d F hF hT ?_
  · intro I hi J hj hz
    exact (heq I hi J hj).mp hz |>.elim (hsplit I hi J hj)
  intro k R hR hk
  exact short_cancel V hd hq T y g v hg k R hR (by rw [hv]; omega) (by omega)

end RankThree
