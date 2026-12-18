module

public import UniformCount.SiteCoordinates
public import UniformCount.PlaneCorrection
import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import UniformCount.Defs
public import UniformCount.MovingLattice
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The planar alternative in the moving lattice. The coordinates give
both incidence on actual subsets and containment on the real box.
The map back to the original coordinates controls every line at once. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Row

variable {I P G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] {n q L B : ℕ}

def pair : XY ≃+ ℤ × ℤ where
  toEquiv := finTwoArrowEquiv ℤ
  map_add' := fun _ _ => rfl

theorem cancel_scale (hn : 0 < n) : Function.Injective (fun y : XY => n • y) := by
  intro x y he
  funext i
  have h := congrFun he i
  simp only [Pi.smul_apply,nsmul_eq_mul] at h
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h

theorem cyclic_line (hn : 0 < n) (u : XY) :
    ∃ L : AddSubgroup (ZMod n × ZMod n), Nat.card L ≤ n ∧
      ∀ y : XY, n • y ∈ AddSubgroup.zmultiples u → reduceXY n y ∈ L := by
  let f := n • AddMonoidHom.id XY
  let H := AddSubgroup.zmultiples u
  let M := H.comap f
  let g := (f.comp M.subtype).codRestrict H (fun x => x.property)
  have : IsAddCyclic M := isAddCyclic_of_injective g (by
    intro x y he
    exact Subtype.ext (cancel_scale hn (congrArg Subtype.val he)))
  obtain ⟨z,hz⟩ := IsAddCyclic.exists_generator (α := M)
  refine ⟨AddSubgroup.zmultiples (reduceXY n z.val),?_,fun y hy => ?_⟩
  · rw [Nat.card_zmultiples]
    apply Nat.le_of_dvd hn
    apply addOrderOf_dvd_iff_nsmul_eq_zero.mpr
    ext <;> simp [nsmul_eq_mul]
  obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (hz ⟨y,hy⟩)
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k,?_⟩
  rw [← map_zsmul]
  exact congrArg (reduceXY n) (congrArg Subtype.val hk)

structure PlanarModel (I : Type) [Fintype I] [DecidableEq I] (L : ℕ)
    (a : P → G) (ι : ZMod q →+ G) (π : G →+ Cube n)
    (A : Finset (ZMod q)) (S : Finset P) (F : Cube n →+ ZMod n × ZMod n) where
  tag : P → I
  v : I → ℤ × ℤ
  inj : Function.Injective v
  K : AddSubgroup G
  small : K.map π ≤ F.ker
  χ : ℤ × ℤ →+ G ⧸ K
  image : ∀ x, χ x ∈ ((QuotientAddGroup.mk' K).comp ι).range
  positive : ∀ i, 0 < (S.filter fun p => tag p = i).card
  incidence : ∀ T ⊆ S, ∀ b, ∑ p ∈ T, a p = ι b →
    ∃ x, (∑ p ∈ T, v (tag p)) = n • x ∧ χ x = QuotientAddGroup.mk' K (ι b)
  cancel : ∀ T ⊆ S, (∑ p ∈ T, v (tag p)) = 0 → ∑ p ∈ T, a p ∈ K
  zero : ∀ p ∈ S, v (tag p) = 0 → π (a p) ∈ F.ker
  line : ∀ u : ℤ × ℤ, ∃ H : AddSubgroup (ZMod n × ZMod n), Nat.card H ≤ n ∧
    ∀ p ∈ S, v (tag p) ∈ AddSubgroup.zmultiples u → F (π (a p)) ∈ H
  box : let w (i : I) := ((S.filter fun p => tag p = i).card:ℝ)/n
        ∀ t : I → ℝ, (∀ i, w i ≤ L*t i ∧ w i ≤ L*(w i-t i)) →
        ∀ x : ℤ × ℤ, (∑ i, t i * (v i).1) = x.1 → (∑ i, t i * (v i).2) = x.2 →
          ∀ b, χ x = QuotientAddGroup.mk' K (ι b) → b ∈ A

theorem planar_coordinates (hn : 0 < n) {a : P → G} {ι : ZMod q →+ G} {π : G →+ Cube n}
    (he : π.ker = ι.range) {A : Finset (ZMod q)} {S : Finset P} {F : Cube n →+ ZMod n × ZMod n}
    (h : PlanarData L B a ι π A S F) :
    ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I), Nonempty (PlanarModel I L a ι π A S F) := by
  obtain ⟨J,inst,dec,tag,y,hi,_,hv,K,c,hk,hc,hrel,hpos,hbox⟩ := h
  let Q := QuotientAddGroup.mk' K
  have hm (i) : n • c i ∈ (Q.comp ι).range := by
    obtain ⟨g,hg⟩ := QuotientAddGroup.mk'_surjective K (c i)
    have hx : n • g ∈ ι.range := by rw [← he,AddMonoidHom.mem_ker,map_nsmul,kills]
    obtain ⟨b,hb⟩ := hx
    exact ⟨b,by rw [AddMonoidHom.comp_apply,hb,map_nsmul,hg]⟩
  obtain ⟨v,χ,g,hg,hχ,hinc,hsite⟩ := site_coordinates y c _ hm hrel
  have eq (T : Finset P) (ht : T ⊆ S) : eval c (counts tag T) = Q (∑ p ∈ T, a p) := by
    rw [count_sum,map_sum]
    exact sum_congr rfl fun p hp => hc p (ht hp)
  have transform (T : Finset P) :
      ∑ p ∈ T, pair (v (tag p)) = pair (eval v (counts tag T)) := by rw [count_sum,map_sum]
  have inj : Function.Injective (pair ∘ v) := by
    intro i j hij
    apply hi
    exact cancel_scale hn (by dsimp only; rw [← hg,← hg,pair.injective hij])
  refine ⟨J,inst,dec,⟨⟨tag,pair ∘ v,inj,K,hk,χ.comp pair.symm.toAddMonoidHom,
    fun x => hχ _,fun i => Nat.cast_pos.mp (hpos i),?_,?_,?_,?_,?_⟩⟩⟩
  · intro T ht b hb
    have heq := (eq T ht).trans (congrArg Q hb)
    obtain ⟨x,hx,hb'⟩ := hinc _ ⟨b,heq.symm⟩
    refine ⟨pair x,by simp only [Function.comp_apply,transform T,hx,map_nsmul],?_⟩
    change χ (pair.symm (pair x)) = _
    rw [pair.symm_apply_apply,hb',heq]
  · intro T ht hz
    have h0 := pair.injective ((transform T).symm.trans (hz.trans (map_zero pair).symm))
    have hy : eval y (counts tag T) = 0 := by
      apply cancel_scale hn
      dsimp only
      rw [smul_zero,count_sum,smul_sum]
      simp_rw [← hg,← map_sum]
      rw [count_sum] at h0
      rw [h0,map_zero]
    apply (QuotientAddGroup.eq_zero_iff _).mp
    exact (eq T ht).symm.trans (hrel _ hy)
  · intro p hp hz
    have hy := pair.injective (hz.trans (map_zero pair).symm)
    have hy' : y (tag p) = 0 := cancel_scale hn (by dsimp only; rw [← hg,hy,map_zero,smul_zero])
    rw [AddMonoidHom.mem_ker,hv p hp,hy']
    simp
  · intro u
    obtain ⟨H,hH,hline⟩ := cyclic_line hn (g (pair.symm u))
    refine ⟨H,hH,fun p hp hpu => ?_⟩
    rw [hv p hp]
    apply hline
    obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hpu
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨j,?_⟩
    change j • u = pair (v (tag p)) at hj
    rw [← map_zsmul,← map_zsmul,hj,pair.symm_apply_apply,hg]
  intro w t ht x hx hy b hb
  obtain ⟨z,hz,hs⟩ := hsite t (pair.symm x) (by intro j; fin_cases j; exact hx; exact hy)
  refine hbox z (fun i => (n:ℝ)*t i) (fun i => ?_) (fun j => ?_) b (hz.trans hb)
  · have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have h : (n:ℝ)*w i = (S.filter fun p => tag p = i).card := by unfold w; field_simp
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left (ht i).1 hn'.le,
      mul_le_mul_of_nonneg_left (ht i).2 hn'.le]
  rw [hs,eval_apply]

end UniformCount.Columns
