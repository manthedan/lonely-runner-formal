module

public import UniformCount.OpenCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two different facets carrying supported sites can meet only
at an outer ray, with at most two such facets per ray. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {A : Finset (ZMod q)} {S T : Finset I}

variable {F G K : I → ℝ}

theorem Respects.two (h : Respects y F) (ht : Witness y w t z) (hu : Witness y w u b)
    {r : ℝ} (e : ∀ l, (eval y b l:ℝ) = r*eval y z l) :
    ∑ m, u m*F m = r*∑ m, t m*F m := by
  have hh := h (fun m => u m-r*t m) (by
    simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,ht.2.2,hu.2.2,e,sub_self,implies_true])
  simp only [sub_mul,sum_sub_distrib,mul_assoc,← mul_sum,sub_eq_zero] at hh
  exact hh

theorem Respects.coords (h : Respects y F) {r s} (e : Coords y i j k r s) :
    F k = r*F i+s*F j := by
  classical
  have hh := h (tri i j k r s (-1)) (fun l => by rw [tri_sum,e]; ring)
  rw [tri_sum] at hh
  linarith

theorem Respects.frame (h : Respects y F) {r s d} {m : I}
    (e : ∀ l, (y m l:ℝ) = r*y i l+s*y j l+d*y k l) :
    F m = r*F i+s*F j+d*F k := by
  classical
  have hh := h (tri i j k r s d-Pi.single m 1) (fun l => by
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,tri_sum,Pi.single_apply,ite_mul,
      sum_ite_eq',mem_univ,ite_true,zero_mul,one_mul,e l,sub_self])
  simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,sub_eq_zero] at hh
  simpa [tri_sum,Pi.single_apply,ite_mul] using hh.symm

structure Edge (y : I → XYZ) (w t : I → ℝ) (z : I → ℤ) (F : I → ℝ) : Prop where
  wit : Witness y w t z
  cut : Cut y F
  zero : ∑ m, t m*F m = 0

namespace Tight
variable (H : Tight y w c A)
include H

theorem edge_shape [DecidableEq I] (h : Edge y w t z F) :
    ∃ i j k r, Diagonal y i j k r ∧ ∀ l, (F l = 0 ↔ l ∈ ({i,j,k} : Finset I)) ∧
      (F l = 0 ↔ 0 < t l) := by
  let S := univ.filter fun m => F m = 0
  have mem m : m ∈ S ↔ F m = 0 := by simp [S]
  have hs := h.cut.flat H.apart
  have hc : Confined S t := fun l hl => le_antisymm
    (le_of_not_gt fun e => hl ((mem l).mpr ((h.cut.at_zero h.wit).mp h.zero l e))) (h.wit.1 l).1
  obtain ⟨l,hl,m,hm,hlm⟩ := one_lt_card.mp (show 1 < S.card by
    by_contra! he; exact H.missing h.wit S (by omega) hc)
  have cap := H.size hs hl hm hlm
  obtain ⟨size,pos⟩ := H.three h.wit hc cap
  obtain ⟨i,hi,j,hj,k,hk,r,hd⟩ := H.hv.triangle H.hi H.hn size
    (fun p h1 q h2 r h3 => (hs p h1 q h2 r).mpr (.inl h3))
  exact ⟨i,j,k,r,hd,fun l => ⟨by rw [← hd.eq_set hi hj hk cap]; exact (mem _).symm,
    fun he => pos _ ((mem _).mpr he),(h.cut.at_zero h.wit).mp h.zero l⟩⟩

theorem edge_value (h : Edge y w t z F) (hu : Witness y w u b) :
    (∑ m, u m*F m = 0) ↔ eval y z = eval y b := by
  classical
  exact ⟨H.unique h.cut.law h.cut.ne h.cut.pos h.wit hu h.zero,fun e => by
    rw [h.cut.law.two h.wit hu (r := 1) (by simp [e]),h.zero,mul_zero]⟩

theorem edge_ne (h : Edge y w t z F) (h' : Edge y w u b G)
    (hne : eval y z ≠ eval y b) (hi : F i = 0) (hi' : G i = 0)
    (hj : F j = 0) (hij : i ≠ j) : 0 < G j := by
  refine (h'.cut.pos j).lt_of_ne fun e => hne ((H.edge_value h h'.wit).mp ?_)
  have he := (h.cut.flat H.apart).eq (h'.cut.flat H.apart)
    (mem_filter.mpr ⟨mem_univ _,hi⟩) (mem_filter.mpr ⟨mem_univ _,hj⟩)
    (mem_filter.mpr ⟨mem_univ _,hi'⟩) (mem_filter.mpr ⟨mem_univ _,e.symm⟩) hij
  apply (h.cut.at_zero h'.wit).mpr
  intro l hl
  exact (mem_filter.mp (he.symm ▸ (mem_filter.mpr ⟨mem_univ l,
    (h'.cut.at_zero h'.wit).mp h'.zero _ hl⟩) : l ∈ univ.filter fun m => F m = 0)).2

theorem edge_ray {v : I → ℝ} {d : I → ℤ}
    (h : Edge y w t z F) (h' : Edge y w u b G) (h'' : Edge y w v d K)
    (h1 : eval y z ≠ eval y b) (h2 : eval y z ≠ eval y d) (h3 : eval y b ≠ eval y d)
    (hi : F i = 0) (hi' : G i = 0) (hi'' : K i = 0) : False := by
  classical
  have get {v : I → ℝ} {d : I → ℤ} {L} (hv : Edge y w v d L) : ∃ j, i ≠ j ∧ L j = 0 := by
    by_contra! he
    exact H.missing hv.wit {i} (by simp) fun l hl => le_antisymm (le_of_not_gt fun hp =>
      he l (fun e => hl (by simp [e])) ((hv.cut.at_zero hv.wit).mp hv.zero l hp)) (hv.wit.1 _).1
  obtain ⟨j,hij,hj⟩ := get h
  obtain ⟨k,hik,hk⟩ := get h'
  obtain ⟨l,hil,hl⟩ := get h''
  have pj := H.edge_ne h h' h1 hi hi' hj hij
  have pk := H.edge_ne h' h h1.symm hi' hi hk hik
  have qj := H.edge_ne h h'' h2 hi hi'' hj hij
  have qk := H.edge_ne h' h'' h3 hi' hi'' hk hik
  have pl := H.edge_ne h'' h h2.symm hi'' hi hl hil
  have ql := H.edge_ne h'' h' h3.symm hi'' hi' hl hil
  have det : triple (y i) (y j) (y k) ≠ 0 := by
    intro he
    obtain ⟨r,s,eq⟩ := resolve_two (H.apart _ _ hij) he
    exact pk.ne' (by rw [h.cut.law.coords (show Coords y i j k r s from eq),hi,hj]; ring)
  obtain ⟨r,s,d,eq⟩ := resolve_three det (y l)
  rw [h.cut.law.frame eq,hi,hj] at pl
  rw [h'.cut.law.frame eq,hi',hk] at ql
  rw [h''.cut.law.frame eq,hi''] at hl
  have ps : 0 < s := pos_of_mul_pos_left (by linarith : 0 < s*G j) pj.le
  have pd : 0 < d := pos_of_mul_pos_left (by linarith : 0 < d*F k) pk.le
  linarith [mul_pos ps qj,mul_pos pd qk]

end Tight

end UniformCount.Columns
