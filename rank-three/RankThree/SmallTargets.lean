module

public import RankThree.SmallTargetsDegree
public import RankThree.SplitCancel
import Mathlib.Tactic.Ring

/-! The short-line branch of weighted cancellation, when few fibers are used.
The discrepancy from a linear lift is a multiple of p on each inside subset.
For each such subset separately the quotient calculation can therefore spend
p fewer degrees on the weight and interpolate its target fiber. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] {p q : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

omit [DecidableEq ι] in
private theorem target_difference (W V : Submodule (ZMod p) G)
    (hd : finrank (ZMod p) G = 3) (hv : finrank (ZMod p) V = 2)
    (T : Finset ι) (y : ι → G) (l : G →ₗ[ZMod p] ZMod p)
    (hl : ∀ z, z ∈ W ↔ z ∈ V ∧ l z = 0)
    (D : Finset (ZMod p)) (hD : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ V → -l (∑ i ∈ J, y i) ∈ D)
    (ht : T.card ≤ 2*p-2) (hq : 1 ≤ q) (g : Finset ι → ℤ) (c : ι → ZMod (p*q))
    (hg : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ V → (g J : ZMod (p*q)) = ∑ i ∈ J, c i)
    (d : ℕ) (hp : p ≤ d) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hbound : D.card-1 + (d-p) + (p-1) < T.card) (v : G) (hv' : v ∈ V) (z m : ℤ) :
    ∑ J ∈ T.powerset, (if v + ∑ i ∈ J, y i ∈ W then
      (-1 : ZMod p)^J.card * (F (v + ∑ i ∈ J, y i, z + g J + p*m) -
        F (v + ∑ i ∈ J, y i, z + g J)) else 0) = 0 := by
  obtain ⟨P, hP, hP'⟩ := target_indicator D (l v)
  let L := (-l).toAddMonoidHom.comp (AddMonoidHom.fst G ℤ)
  have hdif := (hF.prime_difference hp ((0 : G),m)).shift (v,z)
  have htest := (hP.comp L).mul hdif
  have hc := short_cancel V hd hq T y g c hg _ _ htest
    (by rw [hv]; simpa) (by omega)
  refine Eq.trans (sum_congr rfl ?_) hc
  intro J hJ
  simp only [L, AddMonoidHom.comp_apply, AddMonoidHom.fst_apply,
    LinearMap.toAddMonoidHom_coe, LinearMap.neg_apply, Prod.smul_mk, smul_zero,
    nsmul_eq_mul, Prod.mk_add_mk, add_zero]
  rw [add_comm _ v, add_comm _ z]
  by_cases hj : ∑ i ∈ J, y i ∈ V
  · rw [ite_eq_left hj, hP' _ (hD J (mem_powerset.mp hJ) hj)]
    have he : v + ∑ i ∈ J, y i ∈ W ↔ -l (∑ i ∈ J, y i) = l v := by
      rw [hl, V.add_mem_iff_right hv', map_add, add_eq_zero_iff_eq_neg, eq_comm]
      simp [hj]
    by_cases h : v + ∑ i ∈ J, y i ∈ W
    · rw [ite_eq_left h, ite_eq_left (he.mp h), one_mul]
    · rw [ite_eq_right h, ite_eq_right (he.not.mp h), zero_mul, mul_zero]
  · have h : v + ∑ i ∈ J, y i ∉ W :=
      fun h => hj ((V.add_mem_iff_right hv').mp ((hl _).mp h).1)
    rw [ite_eq_right h, ite_eq_right hj]

theorem small_targets (W V : Submodule (ZMod p) G) (hd : finrank (ZMod p) G = 3)
    (hw : finrank (ZMod p) W = 1) (hv : finrank (ZMod p) V = 2) (hwv : W ≤ V)
    (S T : Finset ι) (hst : Disjoint S T) (y : ι → G) (hy : ∀ i ∈ S, y i ∈ V)
    (l : G →ₗ[ZMod p] ZMod p) (hl : ∀ z, z ∈ W ↔ z ∈ V ∧ l z = 0)
    (D : Finset (ZMod p)) (hD : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ V → -l (∑ i ∈ J, y i) ∈ D)
    (hsize : D.card + S.card < 2*p) (ht : T.card ≤ 2*p-2) (hq : 1 ≤ q)
    (f : Finset ι → ℤ) (x : ι → ℤ) (g : Finset ι → ℤ) (c : ι → ZMod (p*q))
    (r : Finset ι → ℤ)
    (hg : ∀ J ⊆ T, ∑ i ∈ J, y i ∈ V → (g J : ZMod (p*q)) = ∑ i ∈ J, c i)
    (hsplit : ∀ U ⊆ S, ∀ J ⊆ T, ∑ i ∈ U ∪ J, y i ∈ W →
      f (U ∪ J) = (∑ i ∈ U, x i) + g J + p*r U)
    (d : ℕ) (hp : p ≤ d) (F : G × ℤ → ZMod p) (hF : DiffDegree d F)
    (hT : d + 2*(p-1) < (S ∪ T).card) :
    ∑ J ∈ (S ∪ T).powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  let f₀ (I : Finset ι) := (∑ i ∈ I ∩ S, x i) + g (I ∩ T)
  have h₀ (U : Finset ι) (hu : U ⊆ S) (J : Finset ι) (hj : J ⊆ T) :
      f₀ (U ∪ J) = (∑ i ∈ U, x i) + g J := by
    have hj' := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hj hst.symm)
    have hu' := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hu hst)
    simp only [f₀, union_inter_distrib_right, hj', hu', inter_eq_left.mpr hj,
      inter_eq_left.mpr hu, empty_union, union_empty]
  have hmain := split_cancel W V hd hw hv hwv S T hst y hy f₀ x g
    (fun U hu J hj _ => h₀ U hu J hj) d F hF hT (by
      intro k R hR hk
      exact short_cancel V hd hq T y g c hg k R hR (by rw [hv]; simpa) (by omega))
  have hbound : D.card-1 + (d-p) + (p-1) < T.card := by
    rw [card_union_of_disjoint hst] at hT
    have hD' : 0 < D.card := card_pos.mpr
      ⟨_, hD ∅ (empty_subset _) (by simp)⟩
    have := (Fact.out : p.Prime).two_le
    omega
  refine Eq.trans ?_ hmain
  rw [← sub_eq_zero, ← sum_sub_distrib, powerset_split_sum S T hst, sum_comm]
  apply sum_eq_zero
  intro U hU
  have hu := mem_powerset.mp hU
  have hv' : (∑ i ∈ U, y i) ∈ V := V.sum_mem fun i hi => hy i (hu hi)
  have hh := target_difference W V hd hv T y l hl D hD ht hq g c hg d hp F hF hbound
    _ hv' (∑ i ∈ U, x i) (r U)
  have hh' := congrArg (fun z => (-1 : ZMod p)^U.card * z) hh
  rw [mul_sum, mul_zero] at hh'
  refine Eq.trans (sum_congr rfl ?_) hh'
  intro J hJ
  have hj := mem_powerset.mp hJ
  have hdis := hst.mono hu hj
  rw [← sum_union hdis]
  by_cases hz : (∑ i ∈ U ∪ J, y i) ∈ W
  · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz,
      hsplit U hu J hj hz, h₀ U hu J hj, card_union_of_disjoint hdis, pow_add]
    ring
  · rw [ite_eq_right hz, ite_eq_right hz, ite_eq_right hz, sub_zero, mul_zero]

end RankThree
