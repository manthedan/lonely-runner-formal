module

public import UniformCount.SiteDescent
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! In dimension three, every nonzero multiple of a minimal relation
has four nonzero residues with sum twice the modulus. Otherwise a convex
combination of distinct sites decreases the determinant. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

namespace SiteFrame

variable {v : Basis3} {p : ℕ} {b : Fin 4 → ℤ} {T : Fin 4 → I → ℝ} {Z : Fin 4 → I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

variable (C : Circuit y w v p b T Z)
include C

def residue (b : Fin 4 → ℤ) (r : ZMod p) (i : Fin 4) : ℕ := (r*b i).val

theorem Circuit.convex (H : Tight y w c A) {r : ZMod p} (hr : r ≠ 0) :
    ∑ i, residue b r i ≠ p := by
  let : Fact p.Prime := ⟨C.prime⟩
  let : NeZero p := ⟨C.prime.ne_zero⟩
  intro he
  let f := residue b r
  have lt i : f i < p := ZMod.val_lt _
  have hp : 0 < (p:ℝ) := by exact_mod_cast C.prime.pos
  have et : ∑ i, (f i:ℝ)/p = 1 := by
    rw [← sum_div,← Nat.cast_sum,show ∑ i, f i = p from he,div_self hp.ne']
  have ne i (hi : 0 < f i) : b i ≠ 0 := fun e => hi.ne' (by simp [f,residue,e])
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, f i ≠ 0 by rw [show ∑ i, f i = p from he]; exact C.prime.ne_zero)
  obtain ⟨j,hj,hij⟩ : ∃ j, 0 < f j ∧ i ≠ j := by
    by_contra! hf
    have hh : ∑ j, f j = f i := sum_eq_single_of_mem i (mem_univ _)
      (fun j _ h => by_contra fun e => h (hf j (Nat.pos_of_ne_zero e)).symm)
    exact (lt i).ne (hh.symm.trans he)
  apply C.excluded (A := fun i => (f i:ℤ)) hr (by intro i; simp [f,residue])
    (by exact_mod_cast he) (by intro i; simpa using lt i)
  have under m (i) := ((C.wit i).lift fun l => (H.hw l).1).1 m
  have pos m i := mul_nonneg (div_nonneg (Nat.cast_nonneg (f i)) hp.le) (under m i).1
  have strict m l (hl : 0 < f l) (hm : 0 < T l m) :
      0 < ∑ j, (f j:ℝ)/p*T j m :=
    sum_pos' (fun j _ => pos m j) ⟨l,mem_univ _,mul_pos (div_pos (by exact_mod_cast hl) hp) hm⟩
  simp only [Int.cast_natCast]
  apply H.mixed (C.wit i) (C.wit j)
    (fun e => hij (C.distinct (ne i (Nat.pos_of_ne_zero hi)) (ne j hj) e)) _
    (fun m => strict m i (Nat.pos_of_ne_zero hi)) (fun m => strict m j hj)
  intro m
  refine ⟨sum_nonneg (fun i _ => pos m i),?_⟩
  have hh := sum_lt_sum (s := univ)
    (fun l _ => mul_le_mul_of_nonneg_left (under m l).2.le (div_nonneg (Nat.cast_nonneg (f l)) hp.le))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (under m j).2 (div_pos (by exact_mod_cast hj) hp)⟩
  rwa [← sum_mul,et,one_mul] at hh

theorem Circuit.lower (H : Tight y w c A) {r : ZMod p} (hr : r ≠ 0) :
    2*p ≤ ∑ i, residue b r i := by
  let : Fact p.Prime := ⟨C.prime⟩
  let : NeZero p := ⟨C.prime.ne_zero⟩
  have dv : p ∣ ∑ i, residue b r i := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    simp only [residue,Nat.cast_sum,ZMod.natCast_zmod_val,← mul_sum,← Int.cast_sum,
      C.total,Int.cast_zero,mul_zero]
  obtain ⟨i,hi⟩ := C.nonzero
  have pos : 0 < residue b r i.succ :=
    Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp
      (mul_ne_zero hr (mt (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hi)))
  have hx := Nat.le_of_dvd (sum_pos' (fun _ _ => Nat.zero_le _) ⟨_,mem_univ _,pos⟩) dv
  have hl := C.convex H hr
  have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_le_of_ne hx (Ne.symm hl)))
    (Nat.dvd_sub dv (dvd_refl p))
  rw [two_mul]; exact Nat.add_le_of_le_sub hx hh

theorem Circuit.residues (H : Tight y w c A) {r : ZMod p} (hr : r ≠ 0) :
    (∑ i, residue b r i) = 2*p ∧ ∀ i, 0 < residue b r i := by
  let : NeZero p := ⟨C.prime.ne_zero⟩
  have eq (i) : residue b r i+residue b (-r) i ≤ p ∧
      (residue b r i+residue b (-r) i = p → 0 < residue b r i) := by
    unfold residue
    rw [neg_mul]
    by_cases e : r*(b i : ZMod p) = 0
    · simp [e,C.prime.ne_zero.symm]
    let : NeZero (r*(b i : ZMod p)) := ⟨e⟩
    rw [ZMod.val_neg_of_ne_zero, Nat.add_sub_of_le (ZMod.val_lt _).le]
    exact ⟨le_rfl,fun _ => Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp e)⟩
  have h1 := C.lower H hr
  have h2 := C.lower H (neg_ne_zero.mpr hr)
  have le := sum_le_sum (s := univ) fun i _ => (eq i).1
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at le
  refine ⟨by omega,fun i => (eq i).2 ?_⟩
  by_contra e
  have lt := sum_lt_sum (s := univ) (fun i _ => (eq i).1)
    ⟨_,mem_univ i,lt_of_le_of_ne (eq i).1 e⟩
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at lt
  omega

end SiteFrame

end UniformCount.Columns
