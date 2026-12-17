module

public import RankThree.AlternatingShift
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi

/-! The final alternating obstruction. On the interval [0, m] the single
integer-valued polynomial binom(z−1,m) vanishes away from zero and takes a
unit value there. This replaces coefficientwise evaluation of the generating
polynomial at −1. -/

public section
namespace RankThree
open Finset
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] {p q : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

private theorem projected_test (W : Submodule (ZMod p) G) (m : ℕ) :
    ∃ F : G × ℤ → ZMod p,
      DiffDegree (Module.finrank (ZMod p) W * (p-1) + m) F ∧
      ∀ g ∈ W, ∀ z : ℤ, F (g,z) = if g = 0 then
        ((Ring.choose (z + -1) m : ℤ) : ZMod p) else 0 := by
  obtain ⟨D, hD⟩ := W.exists_isCompl
  let P := W.projectionOnto D hD
  let B := Module.finBasis (ZMod p) W
  let l := fun i => ((B.coord i).comp P).toAddMonoidHom.comp (AddMonoidHom.fst G ℤ)
  have h := (((DiffDegree.int_choose (R := ZMod p) m).shift (-1)).comp
    (AddMonoidHom.snd G ℤ)).restrict_zeros l univ
  rw [card_univ, Fintype.card_fin] at h
  refine ⟨_, h, ?_⟩
  intro g hg z
  have he : (∀ i ∈ univ, l i (g,z) = 0) ↔ g = 0 := by
    simp only [mem_univ, true_implies, l, AddMonoidHom.comp_apply,
      AddMonoidHom.fst_apply, LinearMap.toAddMonoidHom_coe, LinearMap.comp_apply,
      Module.Basis.coord_apply]
    have hzero : P g = 0 ↔ g = 0 := by
      rw [show P g = ⟨g,hg⟩ from Submodule.projectionOnto_apply_of_mem_left hD hg]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [← hzero, B.ext_elem_iff]
    simp
  simp only [he, AddMonoidHom.snd_apply]

theorem alternating_contradiction (W : Submodule (ZMod p) G)
    (hd : Module.finrank (ZMod p) G = 3) (hq : 1 ≤ q)
    (S T : Finset ι) (_hst : Disjoint S T) (hc : S.card + T.card = p*q + 2*p - 2)
    (y : ι → G) (hy : ∀ i ∈ S, y i ∈ W) (x : ι → ℤ) (f : Finset ι → ℤ) (hf : f ∅ = 0)
    (hb : ∀ U ⊆ S, ∀ J ⊆ T, (∑ i ∈ U, y i) + ∑ i ∈ J, y i = 0 →
      (U ∪ J).Nonempty → 1 ≤ (∑ i ∈ U, x i) + f J ∧
      (∑ i ∈ U, x i) + f J ≤ ((p*q - p : ℕ) : ℤ))
    (hcancel : ∀ (d : ℕ) (F : G × ℤ → ZMod p), DiffDegree d F →
      d + (3 - Module.finrank (ZMod p) W)*(p-1) < T.card →
      ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ W then
        (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0) : False := by
  let m := p*q - p
  let k := Module.finrank (ZMod p) W
  obtain ⟨F, hF, htest⟩ := projected_test W m
  let a := fun i => (y i, x i)
  let b := fun J : Finset ι => (∑ i ∈ J, y i, f J)
  let w := fun J : Finset ι =>
    if (∑ i ∈ J, y i) ∈ W then (-1 : ZMod p)^J.card else 0
  have hr : k * (p-1) + m < T.card - (3-k)*(p-1) + S.card := by
    have hk : k ≤ 3 := W.finrank_le.trans_eq hd
    have hp := (Fact.out : p.Prime).two_le
    have he : k * (p-1) + (3-k) * (p-1) = 3 * (p-1) := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hk]
    have := Nat.le_mul_of_pos_right p hq
    unfold m
    omega
  have hh := transfer_alternating a S T.powerset w b hF hr (by
    intro d H hH hd'
    simpa only [w, b, ite_mul, zero_mul] using
      hcancel d H hH (by change d + (3-k)*(p-1) < T.card; omega))
  have hz (J : Finset ι) (hJ : J ∈ T.powerset) (U : Finset ι) (hU : U ∈ S.powerset)
      (hne : (U ∪ J).Nonempty) :
      w J * ((-1 : ZMod p)^U.card * F ((∑ i ∈ U, a i) + b J)) = 0 := by
    unfold w
    split
    next hj =>
      have hu : (∑ i ∈ U, y i) ∈ W := W.sum_mem fun i hi => hy i (mem_powerset.mp hU hi)
      have hp : (∑ i ∈ U, a i) + b J =
          ((∑ i ∈ U, y i) + ∑ i ∈ J, y i, (∑ i ∈ U, x i) + f J) := by
        ext <;> simp [a, b, Prod.fst_sum, Prod.snd_sum]
      rw [hp, htest _ (W.add_mem hu hj)]
      split
      next hzero =>
        obtain ⟨hlo, hhi⟩ := hb _ (mem_powerset.mp hU) _ (mem_powerset.mp hJ) hzero hne
        rw [choose_shift_zero _ _ hlo hhi, Int.cast_zero, mul_zero, mul_zero]
      next => simp
    next => simp
  simp only [mul_sum] at hh
  rw [sum_eq_single ∅] at hh
  · rw [sum_eq_single ∅] at hh
    · have h₀ := htest 0 W.zero_mem 0
      simp only [ite_true, zero_add, choose_neg_one, Int.cast_pow, Int.cast_neg, Int.cast_one] at h₀
      simp [w, b, hf, h₀] at hh
    · intro U hU hne
      exact hz ∅ (by simp) U hU (by simpa using ne_empty_iff_nonempty.mp hne)
    · simp
  · intro J hJ hne
    exact sum_eq_zero fun U hU => hz J hJ U hU
      ((ne_empty_iff_nonempty.mp hne).mono subset_union_right)
  · simp

end RankThree
