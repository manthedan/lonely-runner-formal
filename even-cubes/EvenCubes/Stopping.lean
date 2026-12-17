module

public import EvenCubes.Marking
public import EvenCubes.Links

/-! # Exceptional first coordinates and the cost of missing a class (§5) -/

@[expose] public section

namespace EvenCubes
open Finset Marking

variable {M n : ℕ} [NeZero M] {A : Finset ℕ} {E F : Finset (ZMod M)}

/-- Classes with a representative in G, up to reflection. -/
def marked (E : Finset (ZMod M)) (G : Finset ℕ) :=
  E.filter fun r => ∃ x ∈ G, (x : ZMod M) = r ∨ -(x : ZMod M) = r

/-- A good first coordinate lies in the lower half and has few tested pairs. -/
noncomputable def good (n : ℕ) (A : Finset ℕ) (η : ℝ) :=
  A.filter fun x => 2*x ≤ n ∧
    (#(testedPairs (n-x) (x.gcd n) (link (n-x) A)) : ℝ) < η * ((n-x : ℕ) : ℝ)^2

noncomputable def bad (n : ℕ) (A : Finset ℕ) (η : ℝ) :=
  (A.filter fun x => 2*x ≤ n) \ good n A η

lemma few_bad (hA : Symmetric n A) {η : ℝ} (hη : 0 ≤ η) :
    (#(bad n A η) : ℝ) * (η * (n : ℝ)^2) ≤ 8 * #(cubes n A) := by
  refine bad_links_bound hA (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).1) hη
    (fun _ hx => (mem_filter.mp (mem_sdiff.mp hx).1).2) ?_
  intro x hx
  obtain ⟨h,hg⟩ := mem_sdiff.mp hx
  obtain ⟨ha,hl⟩ := mem_filter.mp h
  exact le_of_not_gt fun hlt => hg (mem_filter.mpr ⟨ha,hl,hlt⟩)

/-- Every element of A over an unmarked class costs one bad coordinate,
up to a two-to-one ambiguity from reflection. -/
theorem unmarked_cost [NeZero n] (hA : Symmetric n A) (hM : M ∣ n) (η : ℝ)
    (hE : M < 3 * (E \ marked E (good n A η)).card) :
    3 * A.card ≤ 2 * n + 6 * (bad n A η).card := by
  let U := E \ marked E (good n A η)
  let V : Finset (ZMod n) := lift U
  have hu : n ≤ 3 * V.card := by
    have hv := periodic_count (F := (univ : Finset (ZMod n))) (d := 1)
      (by intro x y; simp) hM (by simp) U
    rw [univ_inter,card_univ,ZMod.card] at hv
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos M)
    rw [mul_left_comm M, show M * V.card = U.card * n from hv, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hE.le
  let B := bad n A η
  let W := B ∪ B.image (n - ·)
  have hs : (A \ W).image (fun x : ℕ => (x : ZMod n)) ⊆ Vᶜ := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hw⟩ := mem_sdiff.mp hx
    apply mem_compl.mpr
    intro hv
    have hxU := mem_lift.mp hv
    rw [ZMod.cast_natCast hM] at hxU
    obtain ⟨he,hm⟩ := mem_sdiff.mp hxU
    apply hm
    refine mem_filter.mpr ⟨he,?_⟩
    by_cases hl : 2*x ≤ n
    · refine ⟨x,?_,Or.inl rfl⟩
      by_contra hg
      exact hw (mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,hl⟩,hg⟩))
    · obtain ⟨_,hlt,href⟩ := hA x ha
      refine ⟨n-x,?_,Or.inr ?_⟩
      · by_contra hg
        exact hw (mem_union_right _ (mem_image.mpr ⟨n-x,mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨href, by omega⟩,hg⟩,Nat.sub_sub_self hlt.le⟩))
      · rw [Nat.cast_sub hlt.le, (ZMod.natCast_eq_zero_iff n M).mpr hM, zero_sub, neg_neg]
  have hi := card_le_card hs
  rw [card_image_of_injOn,card_compl,ZMod.card] at hi
  · have hW : W.card ≤ B.card + B.card :=
      le_trans (card_union_le ..) (Nat.add_le_add_left card_image_le _)
    have hdiff := le_card_sdiff W A
    change 3 * A.card ≤ 2*n + 6*B.card
    omega
  · intro x hx y hy he
    have he' := congrArg ZMod.val he
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (hA x (mem_sdiff.mp hx).1).2.1,
      Nat.mod_eq_of_lt (hA y (mem_sdiff.mp hy).1).2.1] using he'

end EvenCubes
