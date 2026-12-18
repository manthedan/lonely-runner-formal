module

public import UniformCount.SiteLabels
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A binary affine label must have one of its two values at the origin.
An integer affine combination of supported sites transports that value to the mark. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame

variable {I : Type} [Fintype I] {y : I → XYZ} {w t : I → ℝ} {z : I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace SiteFrame

theorem binary_moment (hm : 5 < ∑ i, w i) (L : XYZ →+ ℤ) (D d : ℤ)
    (h : ∀ x, Site y w x → L x+d = 0 ∨ L x+d = D) : d = 0 ∨ d = D := by
  by_contra! he
  let P : MvPolynomial (Fin 3) ℤ :=
    (∑ i, MvPolynomial.C (L (Pi.single i 1)) * MvPolynomial.X i) + MvPolynomial.C d
  have hP : P.totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_add ..).trans
    apply max_le _ (by rw [MvPolynomial.totalDegree_C]; decide)
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro l _
    apply (MvPolynomial.totalDegree_mul ..).trans
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]
  have hp (x : XYZ) : MvPolynomial.eval x P = L x+d := by
    have e : (∑ i, x i • (Pi.single i 1 : XYZ)) = x := by
      funext l; simp [Finset.sum_apply,Pi.single_apply]
    have eq := congrArg L e
    simp only [map_sum,map_zsmul] at eq
    simp only [zsmul_eq_mul,Int.cast_id] at eq
    simp [P,← eq,mul_comm]
  let Q := P * (P + MvPolynomial.C (-D))
  have hQ : Q.totalDegree ≤ 2 := by
    apply (MvPolynomial.totalDegree_mul ..).trans
    exact Nat.add_le_add hP ((MvPolynomial.totalDegree_add ..).trans (max_le hP (by rw [MvPolynomial.totalDegree_C]; decide)))
  have hq (x : XYZ) : MvPolynomial.eval x Q = (L x+d)*(L x+d-D) := by simp [Q,hp,sub_eq_add_neg]
  obtain ⟨t,z,ht,ho⟩ := polynomial_witness y w Q
    (by rw [hq,map_zero,zero_add]; exact mul_ne_zero he.1 (sub_ne_zero.mpr he.2))
    (by have : (Q.totalDegree:ℝ) ≤ 2 := by exact_mod_cast hQ
        linarith)
  rw [hq] at ho
  rcases h _ ⟨_,_,ht,rfl⟩ with e|e <;> simp [e] at ho

end SiteFrame

theorem Tight.origin_label (H : Tight y w c A) (ht : Witness y w t z) (hp : ∀ i, 0 < t i)
    (desc : ∀ u b, eval y u = eval y b → eval c u = eval c b)
    (f : XYZ → ℤ) (a δ : ZMod q) (hc : ∀ u b, Witness y w u b → eval c b = a+f (eval y b) • δ) :
    ∃ l : ℤ, a+l • δ = 0 ∧ ∀ (L : XYZ →+ ℤ) (D d : ℤ),
      (∀ x, Site y w x → D*f x = L x+d) → D*l = d := by
  obtain ⟨v,b,e,hb⟩ := H.spanned ht hp
  let x := eval y z
  have rep i : ∃ s u, Witness y w s u ∧ b i • (eval y u-x) = b i • v i := by
    by_cases hi : b i = 0
    · exact ⟨_,_,ht,by simp [hi]⟩
    obtain ⟨s,u,hu,he⟩ := hb i hi
    exact ⟨_,_,hu,by rw [he]; simp [x]⟩
  choose S U hU he using rep
  let r (i) := f (eval y (U i))-f x
  have eq : eval y (∑ i, b i • (U i-z)) = eval y z := by
    simpa only [map_sum,map_zsmul,map_sub,show eval y z = x from rfl,he] using e
  refine ⟨f x-(∑ i, b i*r i),?_,?_⟩
  · have hh := desc _ _ eq
    simp only [map_sum,map_zsmul,map_sub,hc _ _ ht,fun i => hc _ _ (hU i),
      add_sub_add_left_eq_sub,← sub_smul,← mul_smul,← sum_smul] at hh
    rw [sub_smul,← add_sub_assoc]
    exact sub_eq_zero.mpr hh.symm
  intro L D d hf
  have h0 := hf x ⟨_,_,ht,rfl⟩
  have hi (i) : D*(b i*r i) = L (b i • v i) := by
    rw [← he,map_zsmul,map_sub,zsmul_eq_mul,Int.cast_id]
    unfold r
    rw [mul_left_comm,mul_sub,h0,hf _ ⟨_,_,hU i,rfl⟩,add_sub_add_right_eq_sub]
  rw [mul_sub,mul_sum,h0]
  simp_rw [hi,← map_sum,e]
  unfold x
  ring

end UniformCount.Columns
