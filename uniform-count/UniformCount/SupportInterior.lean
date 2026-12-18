module

public import UniformCount.SupportFrame
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A class of mass above three contains a pair whose midpoint admits
a strictly positive representation on the entire list. The pair can
therefore be averaged if its midpoint lies in the generated lattice. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

def ExposedPair (y : I → XYZ) (i j : I) :=
  ∃ u : I → ℝ, (∀ k, 0 < u k) ∧
    ∀ l, ∑ k, u k * y k l = ((y i l:ℝ)+y j l)/2

theorem expose {a b c d : I} {A B C D : ℝ}
    (he : ∀ j, ((-(∑ k, y k) : XYZ) j:ℝ) =
      A*y a j+B*y b j+C*y c j+D*y d j) (hc : 0 ≤ C) (hd : 0 ≤ D) :
    ExposedPair y a b := by
  classical
  let n := 1+|A|+|B|
  have hn : 0 < n := by unfold n; positivity
  have h1 : 0 < A+n := by unfold n; linarith [neg_le_abs A,abs_nonneg B]
  have h2 : 0 < B+n := by unfold n; linarith [neg_le_abs B,abs_nonneg A]
  let f k := 1+(if k = a then A+n else 0)+(if k = b then B+n else 0)+
      (if k = c then C else 0)+(if k = d then D else 0)
  refine ⟨fun k => f k/(2*n),fun k => div_pos ?_ (by positivity),fun j => ?_⟩
  · unfold f; split_ifs <;> linarith
  have hh := he j
  simp only [Pi.neg_apply,Finset.sum_apply,Int.cast_neg,Int.cast_sum] at hh
  simp only [f,div_mul_eq_mul_div,← sum_div,add_mul,ite_mul,zero_mul,one_mul,
    sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  field_simp
  linarith

theorem frame_pair (S : Finset I) {a b c d : I} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (hd : d ∈ S) (he : triple (y a) (y b) (y c) ≠ 0)
    (h1 : ¬Parallel (y a) (y d)) (h2 : ¬Parallel (y b) (y d)) (h3 : ¬Parallel (y c) (y d)) :
    ∃ i ∈ S, ∃ j ∈ S, y i ≠ y j ∧ ExposedPair y i j := by
  have ab : y a ≠ y b := fun e => he (by rw [e,triple_formula]; ring)
  have ac : y a ≠ y c := fun e => he (by rw [e,triple_formula]; ring)
  have bc : y b ≠ y c := fun e => he (by rw [e,triple_formula]; ring)
  have ne (i : I) (h : ¬Parallel (y i) (y d)) : y i ≠ y d := fun e =>
    h (by rw [e]; intro j k; ring)
  obtain ⟨A,B,C,D,eq,hp⟩ := outside_three he h1 h2 h3 (-(∑ k, y k))
  rcases hp with hp|hp|hp|hp|hp|hp
  · exact ⟨c,hc,d,hd,ne c h3,expose (c := a) (d := b) (A := C) (B := D)
      (fun j => by rw [eq]; ring) hp.1 hp.2⟩
  · exact ⟨b,hb,d,hd,ne b h2,expose (c := a) (d := c) (A := B) (B := D)
      (fun j => by rw [eq]; ring) hp.1 hp.2⟩
  · exact ⟨b,hb,c,hc,bc,expose (c := a) (d := d) (A := B) (B := C)
      (fun j => by rw [eq]; ring) hp.1 hp.2⟩
  · exact ⟨a,ha,d,hd,ne a h1,expose (c := b) (d := c) (A := A) (B := D)
      (fun j => by rw [eq]; ring) hp.1 hp.2⟩
  · exact ⟨a,ha,c,hc,ac,expose (c := b) (d := d) (A := A) (B := C)
      (fun j => by rw [eq]; ring) hp.1 hp.2⟩
  exact ⟨a,ha,b,hb,ab,expose eq hp.1 hp.2⟩

theorem exposed_pair (hw : ∀ i, 0 < w i) (h : ¬CheapSupport y w)
    (S : Finset I) (hm : 3 < ∑ i ∈ S, w i) :
    ∃ i ∈ S, ∃ j ∈ S, y i ≠ y j ∧ ExposedPair y i j := by
  obtain ⟨a,ha,b,hb,c,hc,d,hd,he,h1,h2,h3⟩ := directions hw h S hm
  exact frame_pair S ha hb hc hd he h1 h2 h3

theorem intrinsic_parities {n : ℕ} (y : I → Fin n → ℤ) :
    ∃ g : I → Fin n → ZMod 2, ∀ i j, g i = g j →
      ∃ z : I → ℤ, ∀ l, 2 * eval y z l = y i l + y j l := by
  let M := (eval y).range
  obtain ⟨v,hv⟩ := restrict_columns y
  obtain ⟨e,f,hf⟩ := coordinates M
  refine ⟨fun i l => (e (v i) l : ZMod 2),fun i j h => ?_⟩
  have hm (l) : ∃ a : ℤ, 2*a = e (v i) l + e (v j) l := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (e (v i) l) (e (v j) l) 2).mp (congrFun h l)
    exact ⟨e (v i) l+k,by omega⟩
  choose x hx using hm
  have he : x+x = e (v i)+e (v j) := by
    funext k; rw [Pi.add_apply,Pi.add_apply,← two_mul,hx]
  have h' := congrArg f he
  rw [map_add,map_add,hf _,hf _] at h'
  obtain ⟨z,hz⟩ := (f x).property
  have he' : eval y z+eval y z = y i+y j := by
    rw [hz]; simpa only [AddSubgroup.coe_add,hv] using congrArg Subtype.val h'
  exact ⟨z,fun l => by rw [two_mul]; exact congrFun he' l⟩

end UniformCount.Columns
