module

public import UniformCount.SelectionWitness
public import UniformCount.LatticeCoordinates
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Sigma

/-! A half-open lattice hit for prime marks in any dimension. The
integer representative is global and the real counts have denominator
a power of the mark prime. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {r p : ℕ}

theorem mark_polynomial [Fact p.Prime] (c : I → ZMod p) (A : Finset (ZMod p))
    (d : Fin r → I → ℤ) :
    ∃ P : MvPolynomial (Fin r) ℤ, P.totalDegree ≤ A.card ∧
      ∀ x, ((MvPolynomial.eval x P : ℤ) : ZMod p) = 0 ↔ eval c (∑ i, x i • d i) ∈ A := by
  classical
  let L : MvPolynomial (Fin r) ℤ := ∑ i, MvPolynomial.X i * MvPolynomial.C ((eval c (d i)).val:ℤ)
  have hl : L.totalDegree ≤ 1 := by
    apply (MvPolynomial.totalDegree_finsetSum _ _).trans
    apply Finset.sup_le
    intro i _
    apply (MvPolynomial.totalDegree_mul ..).trans
    rw [MvPolynomial.totalDegree_C,MvPolynomial.totalDegree_X]
  let P (a : ZMod p) := L + MvPolynomial.C (-(a.val:ℤ))
  have hdeg (a) : (P a).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add ..).trans (max_le hl (by rw [MvPolynomial.totalDegree_C]; decide))
  refine ⟨∏ a ∈ A, P a,?_,fun x => ?_⟩
  · apply (MvPolynomial.totalDegree_finsetProd ..).trans
    simpa using sum_le_sum (s := A) (fun a _ => hdeg a)
  have eq (a) : ((MvPolynomial.eval x (P a) : ℤ) : ZMod p) = eval c (∑ i, x i • d i) - a := by
    simp only [P,L,map_add,map_mul,map_sum,map_zsmul,MvPolynomial.eval_X,MvPolynomial.eval_C,
      Int.cast_add,Int.cast_sum,Int.cast_mul,Int.cast_neg,Int.cast_natCast,ZMod.natCast_zmod_val]
    simp [sub_eq_add_neg,zsmul_eq_mul]
  simp only [map_prod,Int.cast_prod,eq,prod_eq_zero_iff,sub_eq_zero]
  simp

theorem global_frame (y : I → Fin r → ℤ) :
    ∃ (v : I → Fin r → ℤ) (f : (Fin r → ℤ) →+ (Fin r → ℤ)) (d : Fin r → I → ℤ),
      (∀ i, f (v i) = y i) ∧ ∀ x, eval y (∑ i, x i • d i) = f x := by
  classical
  let M := (eval y).range
  obtain ⟨l,hl⟩ := restrict_columns y
  obtain ⟨e,g,hg⟩ := coordinates M
  let f := M.subtype.comp g
  let a (i : Fin r) : Fin r → ℤ := Pi.single i 1
  choose d hd using fun i => (g (a i)).property
  refine ⟨fun i => e (l i),f,d,fun i => by rw [AddMonoidHom.comp_apply,hg _]; exact hl _,fun x => ?_⟩
  have hx : ∑ i, x i • a i = x := by ext; simp [a,Pi.single_apply]
  conv_rhs => rw [← hx]
  simp only [map_sum,map_zsmul,hd,f,AddMonoidHom.comp_apply,AddSubgroup.subtype_apply]

theorem prime_lattice_site (hp : p.Prime) (y : I → Fin r → ℤ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (c : I → ZMod p) (A : Finset (ZMod p)) (h0 : 0 ∉ A)
    (hm : (r:ℝ)+A.card < ∑ i, w i) :
    ∃ (k : ℕ) (u : I → ℕ) (z : I → ℤ), (∀ i, (u i:ℝ) < (p^k:ℕ)*w i) ∧
      0 < ∑ i, u i ∧ eval y (fun i => (u i:ℤ)) = (p^k:ℕ) • eval y z ∧ eval c z ∉ A := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,f,d,hf,hd⟩ := global_frame y
  obtain ⟨P,hP,hE⟩ := mark_polynomial c A d
  have hne : ((MvPolynomial.eval 0 P : ℤ) : ZMod p) ≠ 0 := by simpa only [Ne,hE,Pi.zero_apply,
    zero_smul,sum_const_zero,map_zero] using h0
  have gap := sub_pos.mpr hm
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (Fintype.card I / ((∑ i, w i)-((r:ℝ)+A.card)))
    (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)
  let n := p^k
  have hn : 0 < (n:ℝ) := by exact_mod_cast pow_pos hp.pos k
  let b (i) := ⌈(n:ℝ)*w i⌉₊ - 1
  let J := Σ i, Fin (b i)
  have len : r*(n-1)+n*P.totalDegree < (univ : Finset J).card := by
    have low (i) : (n:ℝ)*w i ≤ b i+1 := by
      apply (Nat.le_ceil _).trans
      exact_mod_cast (show ⌈(n:ℝ)*w i⌉₊ ≤ b i+1 by unfold b; omega)
    have h := sum_le_sum (s := univ) fun i _ => low i
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have hh := (div_lt_iff₀ gap).mp hk
    rw [← Nat.cast_pow] at hh
    change (Fintype.card I:ℝ) < (n:ℝ)*_ at hh
    have l : (r:ℝ)*n+n*(A.card:ℝ) < ∑ i, (b i:ℝ) := by linarith
    rw [card_univ,Fintype.card_sigma]
    simp only [Fintype.card_fin]
    exact (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le ..)) (Nat.mul_le_mul_left _ hP)).trans_lt
      (show r*n+n*A.card < ∑ i, b i by exact_mod_cast l)
  obtain ⟨T,_,ht,x,hx,hx'⟩ := avoid_power hp (n := n) (k := k) rfl P hne
    (fun j : J => v j.1) univ (by simpa using len)
  let u i := (T.filter fun j => j.1 = i).card
  refine ⟨k,u,∑ i, x i • d i,fun i => ?_,?_,?_,fun h => hx' ((hE x).mpr h)⟩
  · have le : u i ≤ b i := by
      have sub : (T.filter fun j => j.1 = i) ⊆ univ.image (fun k : Fin (b i) => (⟨i,k⟩ : J)) := by
        rintro ⟨j,t⟩ h
        have e : j = i := (mem_filter.mp h).2
        subst j
        exact mem_image_of_mem _ (mem_univ _)
      exact (card_le_card sub).trans (card_image_le.trans (by simp))
    by_contra! h
    have e : ⌈(n:ℝ)*w i⌉₊ ≤ u i := Nat.ceil_le.mpr h
    have := Nat.ceil_pos.mpr (mul_pos hn (hw i)); unfold b at le; omega
  · rw [← card_eq_sum_card_fiberwise (f := Sigma.fst) (s := T) (t := univ) (fun _ _ => mem_univ _)]
    exact card_pos.mpr ht
  have e : eval v (fun i => (u i:ℤ)) = n • x := by
    change ∑ i, (u i:ℤ) • v i = _
    rw [← hx,← sum_fiberwise_of_maps_to' (s := T) (t := univ) (g := Sigma.fst)
      (fun _ _ => mem_univ _) v]
    simp [u]
  rw [hd]
  simpa only [eval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,map_sum,map_zsmul,hf,map_nsmul] using congrArg f e

end UniformCount.Columns
