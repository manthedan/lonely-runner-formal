module

public import RankThree.Unroll
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Lifting the labels on the plane. First lift away from the reserve,
then use common completions to control every sum on the reserve itself. -/

public section
namespace RankThree
open Finset
variable {G ι : Type} [AddCommGroup G] [Fintype G] [DecidableEq ι]
  {p e : ℕ} [Fact p.Prime] [Module (ZMod p) G] {S : Finset ι} {y : ι → G}

/-- A small-residue estimate away from at most p positions suffices for a
single integer lift on all zero sets. -/
theorem Balanced.unwrap (h : Balanced p S y) (hs : S.card ≤ 90*p)
    (R : Finset ι) (hr : R ⊆ S) (hc : R.card ≤ p)
    (c : ι → ZMod e) (f : Finset ι → ℤ) (he : 0 < e)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 →
      100*|f I| ≤ (e : ℤ) ∧ (f I : ZMod e) = ∑ i ∈ I, c i)
    (hsmall : ∀ I ⊆ S \ R, 8*I.card ≤ p+6 →
      ∃ z : ℤ, 100000*|z| ≤ 3*(e : ℤ) ∧ (z : ZMod e) = ∑ i ∈ I, c i) :
    ∃ x : ι → ℤ, ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → f I = ∑ i ∈ I, x i := by
  have hp := (Fact.out : p.Prime).two_le
  obtain ⟨x,ex,hx⟩ := unwrap_small (k := 100000) (by decide) c _ hp hsmall he
  have bound (J : Finset ι) (hj : J ⊆ S \ R) : 40*|∑ i ∈ J, x i| ≤ (e : ℤ) :=
    sum_chunks x _ hp hx J hj ((card_le_card (hj.trans sdiff_subset)).trans hs)
  have reserve (I : Finset ι) (hi : I ⊆ R) (_ : 8*I.card ≤ 8*p+6) :
      ∃ z : ℤ, 60*|z| ≤ 3*(e : ℤ) ∧ (z : ZMod e) = ∑ i ∈ I, c i := by
    obtain ⟨J,hj,ej⟩ := h.complete R hc (-(∑ i ∈ I, y i))
    have hd := (subset_sdiff.mp hj).2.symm.mono_left hi
    obtain ⟨hf',ef⟩ := hf _ (union_subset (hi.trans hr) (hj.trans sdiff_subset))
      (by rw [sum_union hd, ej, add_neg_cancel])
    refine ⟨f (I ∪ J) - ∑ i ∈ J, x i, ?_, ?_⟩
    · have := bound J hj
      have := abs_sub (f (I ∪ J)) (∑ i ∈ J, x i)
      omega
    · rw [Int.cast_sub, ef, sum_union hd, Int.cast_sum,
        sum_congr rfl (fun i h => ex i (hj h)), add_sub_cancel_right]
  obtain ⟨z,ez,hz⟩ := unwrap_small (k := 60) (p := 8*p) (by decide) c R (by omega) reserve he
  let v (i) := if i ∈ R then z i else x i
  have ev (i) (hi : i ∈ S) : (v i : ZMod e) = c i := by
    unfold v
    split
    · exact ez i (by assumption)
    · exact ex i (mem_sdiff.mpr ⟨hi, by assumption⟩)
  refine ⟨v, ?_⟩
  intro I hi hy
  obtain ⟨hb,ef⟩ := hf I hi hy
  apply small_unique (M := (e : ℤ)/4) (e := e) (by omega) (by omega)
  · have h1 := hz (I ∩ R) inter_subset_right (by
      have := card_le_card (inter_subset_right (s₁ := I) (s₂ := R))
      omega)
    have h2 := bound (I \ R) (sdiff_subset_sdiff hi (Subset.refl _))
    have e1 : ∑ i ∈ I ∩ R, v i = ∑ i ∈ I ∩ R, z i :=
      sum_congr rfl fun i h => ite_eq_left (mem_inter.mp h).2
    have e2 : ∑ i ∈ I \ R, v i = ∑ i ∈ I \ R, x i :=
      sum_congr rfl fun i h => ite_eq_right (mem_sdiff.mp h).2
    rw [← sum_inter_add_sum_sdiff I R v, e1, e2]
    exact (abs_add_le _ _).trans (by omega)
  · rw [ef, Int.cast_sum]
    exact (sum_congr rfl fun i h => ev i (hi h)).symm

end RankThree
