module

public import UniformCount.GridStep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! The residue table for White's theorem. In two different rows
exactly two entries increase and the other two decrease. In particular,
against a row maximal in the last column there is one decrease in the
first three columns.

The table argument follows Scarf's proof as presented in Haase, Nill
and Paffenholz, *A Course on Lattice Polytopes*, §6 (White's theorem). -/

@[expose] public section
namespace UniformCount.Columns.Tetra
open Finset

structure Row (B : AddSubgroup Coeff) (D : ℤ) (x : Coeff) : Prop where
  mem : x ∈ B
  bd : ∀ i, 0 < x i ∧ x i < D
  total : ∑ i, x i = 2*D

variable {B : AddSubgroup Coeff} {D g : ℤ} {x y a : Coeff} {i j : Fin 4}

theorem Balanced.good (H : Balanced B D) (hx : x ∈ B) (hn : red D x ≠ 0) :
    Row B D (red D x) := by
  have hm := Balanced.reduce H.multiple hx
  have h := H.rule _ hm (fun l => ⟨Int.emod_nonneg _ H.pos.ne',Int.emod_lt_of_pos _ H.pos⟩) hn
  exact ⟨hm,fun i => ⟨h.1 i,Int.emod_lt_of_pos _ H.pos⟩,h.2⟩

theorem Scale.last (S : Scale B D g) (i) : ∃ x, Row B D x ∧ x i = D-g := by
  obtain ⟨x,hx,hi⟩ := S.gen i
  have eq : red D (-x) i = D-g := by
    rw [red,Pi.neg_apply,hi,← Int.add_emod_right,add_comm,← sub_eq_add_neg,
      Int.emod_eq_of_lt (sub_nonneg.mpr S.lt.le) (sub_lt_self _ S.hp)]
  exact ⟨_,S.good (neg_mem hx) (fun e => (sub_pos.mpr S.lt).ne
    (by rw [← eq,e]; rfl)),eq⟩

namespace Row

theorem top (hx : Row B D x) (S : Scale B D g) (i) : x i ≤ D-g := by
  have h := S.gap (sub_mem (S.multiple (fun _ => 1)) hx.mem) i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_one] at h
  exact le_sub_comm.mp (h (sub_pos.mpr (hx.bd i).2))

theorem ext (hx : Row B D x) (H : Balanced B D) (hy : Row B D y) (he : x i = y i) :
    x = y := by
  funext j
  have h := H.zero (sub_mem hx.mem hy.mem) (i := i)
    (by rw [Pi.sub_apply,he,sub_self]; exact dvd_zero _) j
  rw [Pi.sub_apply] at h
  have e : x j % D = y j % D := Int.modEq_iff_dvd.mpr (dvd_sub_comm.mp h)
  rwa [Int.emod_eq_of_lt (hx.bd j).1.le (hx.bd j).2,
    Int.emod_eq_of_lt (hy.bd j).1.le (hy.bd j).2] at e

theorem lower (hx : Row B D x) (H : Balanced B D) (hy : Row B D y) (hne : x ≠ y) :
    (univ.filter fun i => x i < y i).card = 2 := by
  let a := red D (x-y)
  have eq i : a i = x i-y i+if x i < y i then D else 0 := by
    have := hx.bd i
    have := hy.bd i
    simp only [a,red,Pi.sub_apply]
    split
    · rw [← Int.add_emod_right,Int.emod_eq_of_lt] <;> linarith [(hx.bd i).1]
    rw [add_zero,Int.emod_eq_of_lt] <;> linarith [(hx.bd i).1,(hx.bd i).2]
  have hn : a ≠ 0 := by
    intro e
    have h := eq 0
    rw [e,Pi.zero_apply] at h
    apply hne
    apply hx.ext H hy (i := 0)
    split at h <;> have := hx.bd 0 <;> have hb := hy.bd 0 <;> omega
  have h := (H.good (sub_mem hx.mem hy.mem) hn).total
  change ∑ i, a i = _ at h
  simp only [eq,sum_add_distrib,sum_sub_distrib,hx.total,hy.total,sub_self,zero_add,← sum_filter,
    sum_const,nsmul_eq_mul] at h
  exact_mod_cast mul_right_cancel₀ H.pos.ne' h

theorem first (hx : Row B D x) (S : Scale B D g) (ha : Row B D a)
    (hne : x ≠ a) : ∃ i, i ≠ 3 ∧ x i < a i := by
  have hh := hx.lower S.toBalanced ha hne
  obtain ⟨i,j,hij,e⟩ := card_eq_two.mp hh
  have hi : x i < a i := (mem_filter.mp (show i ∈ univ.filter fun i => x i < a i by rw [e]; simp)).2
  have hj : x j < a j := (mem_filter.mp (show j ∈ univ.filter fun i => x i < a i by rw [e]; simp)).2
  by_cases e : i = 3
  · exact ⟨j,by rw [← e]; exact hij.symm,hj⟩
  exact ⟨i,e,hi⟩

theorem only (hx : Row B D x) (S : Scale B D g) (ha : Row B D a) (h3 : a 3 = D-g)
    (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j) (hl : x i < a i) : a j < x j := by
  have hn : x ≠ a := by rintro rfl; exact lt_irrefl _ hl
  have lt : x 3 < a 3 := lt_of_le_of_ne ((hx.top S 3).trans_eq h3.symm)
    (fun e => hn (hx.ext S.toBalanced ha e))
  by_contra! he
  have hh := he.lt_of_ne (fun e => hn (hx.ext S.toBalanced ha e))
  have sub : ({i,j,3} : Finset _) ⊆ univ.filter fun i => x i < a i := by
    simp [insert_subset_iff,hl,hh,lt]
  have h := card_le_card sub
  rw [hx.lower S.toBalanced ha hn] at h
  simp [hi,hj,hij] at h

end Row

end UniformCount.Columns.Tetra
