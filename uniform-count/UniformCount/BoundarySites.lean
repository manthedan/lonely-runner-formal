module

public import UniformCount.OneMark
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! There cannot be four different sites on the boundary. The four
middle rays occur just once apiece. Each outer ray occurs at most twice,
and the extra ray supplied at eight columns cannot occur at all. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {a : ZMod q} {S T : Finset I}

namespace Tight
variable {A : Finset (ZMod q)} (H : Tight y w c A) {r : ℝ}
include H

theorem primitive_diagonal [DecidableEq I] (hd : Diagonal y i j k r)
    (ht : Witness y w t z) (hc : Confined {i,j,k} t)
    {s} (hf : FirstStep y k b s) (hs : 2*s ≤ 1) : False := by
  have ⟨tj,_,te,ti,tk⟩ := H.axis hd ht hc
  have hr := hd.2.2.2.1
  have h1 := H.min_axis hd (z i) (z k) (by rw [← te]; positivity)
  have le := (ht.lift fun m => (H.hw m).1).1
  exact hd.obstruction H.apart H.hv H.hn H.hw
    (by nlinarith [(le i).2,(le k).2]) (by linarith [(le j).2,(le k).2])
    H.trap H.avoid H.period H.survival hf hs

omit H in
theorem vanish {F : I → ℝ} (hf : Cut y F) (hd : Diagonal y i j k r)
    (hk : F k = 0) : F i = 0 ∧ F j = 0 := by
  have hh := hf.law.coords hd.2.2.2.2.2
  have hr := hd.2.2.2.1
  have he : F j = 0 := by linarith [mul_nonneg hr.le (hf.pos i),hf.pos j]
  exact ⟨(mul_eq_zero.mp (by linarith : r*F i = 0)).resolve_left hr.ne',he⟩

theorem unused [DecidableEq I] {F} (h : Edge y w t z F) (hd : Diagonal y i j k r)
    {s} (hf : FirstStep y k b s) (hs : 2*s ≤ 1) : F k ≠ 0 := by
  intro hk
  obtain ⟨hi,hj⟩ := vanish h.cut hd hk
  have hm (l) : l ∈ univ.filter (fun m => F m = 0) ↔ F l = 0 := by simp
  have eq := hd.eq_set ((hm _).mpr hi) ((hm _).mpr hj) ((hm _).mpr hk)
    (H.size (h.cut.flat H.apart) ((hm _).mpr hi) ((hm _).mpr hj) hd.1)
  apply H.primitive_diagonal hd h.wit _ hf hs
  intro l hl
  rw [← eq] at hl
  exact (h.wit.1 l).1.eq_or_lt.elim Eq.symm fun e =>
    (hl ((hm l).mpr ((h.cut.at_zero h.wit).mp h.zero _ e))).elim

variable {Z : Fin 4 → I → ℤ} {U F : Fin 4 → I → ℝ}

theorem boundary_card [DecidableEq I] (e : ∀ i, Edge y w (U i) (Z i) (F i))
    (hd : Function.Injective (fun i => eval y (Z i))) : False := by
  classical
  choose a b c r h tri using fun l => H.edge_shape (e l)
  let R (m : I) := univ.filter fun l => F l m = 0
  let D := univ.image c
  have excl (l m) (hm : m ∈ R (c l)) : m = l := by
    by_contra hn
    have hh := (h l).1
    have ha : F l (a l) = 0 := (tri l _).1.mpr (by simp)
    have hb : F l (b l) = 0 := (tri l _).1.mpr (by simp)
    obtain ⟨ha',hb'⟩ := vanish (e m).cut (h l) (mem_filter.mp hm).2
    exact (H.edge_ne (e l) (e m) (hd.ne (Ne.symm hn)) ha ha' hb hh).ne' hb'
  have one m (hm : m ∈ D) : (R m).card ≤ 1 := by
    obtain ⟨l,_,rfl⟩ := mem_image.mp hm
    exact card_le_one.mpr fun i hi j hj => (excl l i hi).trans (excl l j hj).symm
  have inj : Function.Injective c := by
    intro i j he
    exact excl j i (mem_filter.mpr ⟨mem_univ _,by rw [← he]; exact (tri i _).1.mpr (by simp)⟩)
  have size : D.card = 4 := by simp [D,card_image_of_injective _ inj]
  have two (m) : (R m).card ≤ 2 := by
    by_contra! hbig
    obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (R m).card by omega)
    have lt : ({i,j} : Finset _).card < (R m).card := by simpa [hij] using hbig
    obtain ⟨k,hk,hne⟩ := exists_mem_notMem_of_card_lt_card lt
    simp only [mem_insert,mem_singleton,not_or] at hne
    exact H.edge_ray (e i) (e j) (e k) (hd.ne hij) (hd.ne (Ne.symm hne.1)) (hd.ne (Ne.symm hne.2))
      (mem_filter.mp hi).2 (mem_filter.mp hj).2 (mem_filter.mp hk).2
  have sum : ∑ m, (R m).card = 12 := by
    have eq (l) : (univ.filter fun m => F l m = 0) = {a l,b l,c l} := by
      ext m; simp only [mem_filter,mem_univ,true_and,(tri l m).1]
    have count l : (univ.filter fun m => F l m = 0).card = 3 := by
      rw [eq]; simp [(h l).1,(h l).2.1,(h l).2.2.1]
    simp only [R,card_filter]
    rw [sum_comm]
    simp_rw [← card_filter,count]
    simp
  let f (m) : ℕ := if m ∈ D then 1 else 2
  have le m : (R m).card ≤ f m := by
    unfold f; split
    next h => exact one _ h
    exact two _
  have tot : (∑ m, f m)+4 = 2*Fintype.card I := by
    have he (m) : f m+(if m ∈ D then 1 else 0) = 2 := by unfold f; split <;> decide
    have hh := sum_congr (s₁ := univ) rfl fun m _ => he m
    rw [sum_add_distrib,← card_filter,filter_mem_eq_inter,univ_inter,size,sum_const,card_univ] at hh
    simpa [mul_comm] using hh
  have hlo := sum_le_sum (s := univ) fun m _ => le m
  obtain ⟨i,j,k,d,z,s,diag,hf,hs⟩ := H.hv.short_diagonal H.hi H.hn (by omega)
  have zero : R k = ∅ := eq_empty_of_forall_notMem fun l hl =>
    H.unused (e l) diag hf hs (mem_filter.mp hl).2
  have hh := sum_lt_sum (s := univ) (fun m _ => le m)
    ⟨k,mem_univ _,by rw [zero,card_empty]; unfold f; split <;> decide⟩
  have := H.hv.eight H.hi H.hn
  omega

end Tight

end UniformCount.Columns
