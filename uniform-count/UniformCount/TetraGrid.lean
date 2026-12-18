module

public import UniformCount.Barycentric
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Residues of lattice points in an empty tetrahedron. Every nonzero
row of reduced numerators has sum twice the volume. Apply emptiness
both to a row and to its negative. -/

@[expose] public section
namespace UniformCount.Columns.Tetra
open Finset

abbrev Coeff := Fin 4 → ℤ

def latticeGrid (M : AddSubgroup XYZ) (v : Quad) (D : ℤ) : AddSubgroup Coeff where
  carrier := {a | D ∣ ∑ i, a i ∧ ∃ x ∈ M, ∑ i, a i • v i = D • x}
  zero_mem' := ⟨by simp,0,zero_mem _,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,x,hx,ex⟩ ⟨hb,y,hy,ey⟩
    exact ⟨by simpa [sum_add_distrib] using dvd_add ha hb,x+y,add_mem hx hy,
      by simp only [Pi.add_apply,add_smul,sum_add_distrib,ex,ey,smul_add]⟩
  neg_mem' := by
    rintro a ⟨ha,x,hx,ex⟩
    exact ⟨by simpa [sum_neg_distrib] using ha,-x,neg_mem hx,
      by simp only [Pi.neg_apply,neg_smul,sum_neg_distrib,ex,smul_neg]⟩

abbrev grid (M : AddSubgroup XYZ) (v : Quad) := latticeGrid M v (vol v)

def red (D : ℤ) (a : Coeff) : Coeff := fun i => a i % D

structure Balanced (B : AddSubgroup Coeff) (D : ℤ) : Prop where
  pos : 0 < D
  multiple : ∀ a : Coeff, D • a ∈ B
  rule : ∀ a ∈ B, (∀ i, 0 ≤ a i ∧ a i < D) → a ≠ 0 →
    (∀ i, 0 < a i) ∧ ∑ i, a i = 2*D

variable {B : AddSubgroup Coeff} {D : ℤ} {v : Quad} {M : AddSubgroup XYZ} {V : Finset XYZ}

namespace Balanced

theorem reduce (hm : ∀ a : Coeff, D • a ∈ B) {a} (ha : a ∈ B) : red D a ∈ B := by
  have e : red D a = a - D • (fun i => a i / D : Coeff) := by
    funext i; rw [Pi.sub_apply,Pi.smul_apply]; exact Int.emod_def _ _
  rw [e]
  exact sub_mem ha (hm _)

theorem zero (H : Balanced B D) {a} (ha : a ∈ B) {i} (hi : D ∣ a i) (j) : D ∣ a j := by
  have e : red D a = 0 := by
    by_contra hn
    have h := (H.rule _ (reduce H.multiple ha)
      (fun l => ⟨Int.emod_nonneg _ H.pos.ne',Int.emod_lt_of_pos _ H.pos⟩) hn).1 i
    exact h.ne (Int.emod_eq_zero_of_dvd hi).symm
  exact Int.dvd_of_emod_eq_zero (congrFun e j)

end Balanced

theorem num_mem {x} (hx : x ∈ M) (v : Quad) : num v x ∈ grid M v :=
  ⟨by rw [num_sum],x,hx,expansion v x⟩

theorem balance_grid (H : Bare M V) (hv : ∀ i, v i ∈ V) (inj : Function.Injective v) (hd : 0 < D) :
    Balanced (latticeGrid M v D) D := by
  have mult (a : Coeff) : D • a ∈ latticeGrid M v D := by
    refine ⟨?_,∑ i, a i • v i,AddSubgroup.sum_mem _ (fun i _ =>
      AddSubgroup.zsmul_mem _ (H.mem _ (hv i)) _),?_⟩
    · simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,← mul_sum,dvd_mul_right]
    simp only [Pi.smul_apply,smul_sum,smul_assoc]
  have low (a : Coeff) (ha : a ∈ latticeGrid M v D) (hb : ∀ i, 0 ≤ a i ∧ a i < D)
      (hn : a ≠ 0) : 2*D ≤ ∑ i, a i := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    have hp := (hb i).1.lt_of_ne (Ne.symm hi)
    have pos := hp.trans_le (single_le_sum (s := univ) (f := a) (fun j _ => (hb j).1) (mem_univ i))
    obtain ⟨⟨k,hk⟩,x,hx,he⟩ := ha
    have pk : 0 < k := pos_of_mul_pos_right (hk ▸ pos) hd.le
    have ne : k ≠ 1 := by
      rintro rfl
      rw [mul_one] at hk
      rw [← hk] at he
      have eq := H.extreme v hv a (fun j => (hb j).1) x hx he
      have h : ∑ j, a j = a i := by
        apply sum_eq_single_of_mem _ (mem_univ _)
        intro j _ hj
        exact (hb j).1.eq_or_lt.elim Eq.symm (fun h => (hj (inj
          ((eq j h).trans (eq i hp).symm))).elim)
      exact (hb i).2.ne (h.symm.trans hk)
    rw [hk,mul_comm]
    exact mul_le_mul_of_nonneg_left (by omega) hd.le
  refine ⟨hd,mult,fun a ha hb hn => ?_⟩
  let b := red D (-a)
  have eq i : b i = if a i = 0 then 0 else D-a i := by
    simp only [b,red,Pi.neg_apply]
    split
    next h => simp [h]
    next h =>
      rw [← Int.add_emod_right,add_comm,← sub_eq_add_neg,Int.emod_eq_of_lt]
      · exact sub_nonneg.mpr (hb i).2.le
      linarith [(hb i).1.lt_of_ne (Ne.symm h)]
  have ne : b ≠ 0 := by
    intro e
    apply hn
    funext i
    have h := eq i
    rw [e,Pi.zero_apply] at h
    split at h; assumption; linarith [(hb i).2]
  have lo := low _ ha hb hn
  have lo' := low b (Balanced.reduce mult (neg_mem ha))
    (fun i => ⟨Int.emod_nonneg _ hd.ne',Int.emod_lt_of_pos _ hd⟩) ne
  have bound (i) : a i+b i ≤ D := by rw [eq]; split <;> omega
  have h := sum_le_sum (s := univ) fun i _ => bound i
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at h
  refine ⟨fun i => ?_,by omega⟩
  have e := (sum_eq_sum_iff_of_le (s := univ) (fun j _ => bound j)).mp
    (by rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; omega)
    i (mem_univ i)
  rw [eq] at e
  split at e <;> have := hb i <;> omega

theorem balanced (H : Bare M V) (hv : ∀ i, v i ∈ V) (hd : 0 < vol v) :
    Balanced (grid M v) (vol v) :=
  balance_grid H hv (injective hd.ne') hd

end UniformCount.Columns.Tetra
