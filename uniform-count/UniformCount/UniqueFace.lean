module

public import UniformCount.AxisDeletion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! There is at most one supported site on each plane of a minimal failure.
This makes all convex combinations of distinct sites interior. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {a : ZMod q} {S T : Finset I}

def Respects (y : I → XYZ) (F : I → ℝ) :=
  ∀ v : I → ℝ, (∀ l, ∑ m, v m*y m l = 0) → ∑ m, v m*F m = 0

variable {F : I → ℝ}

theorem Respects.flat (hf : Respects y F) (hn : F ≠ 0) (ha : Apart y)
    (hs : ∀ m, m ∈ S ↔ F m = 0) : Flat y S := by
  classical
  intro i hi j hj k
  have ei := (hs i).mp hi
  have ej := (hs j).mp hj
  by_cases e : i = j
  · subst j; simp only [or_true,iff_true,triple_formula]; ring
  rw [or_iff_left e,hs]
  constructor
  · intro hd
    obtain ⟨r,s,he⟩ := resolve_two (ha _ _ e) hd
    have hh := hf (tri i j k r s (-1)) (fun l => by rw [tri_sum,he]; ring)
    simpa [tri_sum,ei,ej] using hh
  intro ek
  by_contra hd
  apply hn
  funext m
  obtain ⟨r,s,t,he⟩ := resolve_three hd (y m)
  have hh := hf (tri i j k r s t-Pi.single m 1) (fun l => by
    simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,tri_sum,Pi.single_apply,ite_mul,
      sum_ite_eq',mem_univ,ite_true,zero_mul,one_mul,he l,sub_self])
  simpa [sub_mul,sum_sub_distrib,tri_sum,Pi.single_apply,ite_mul,ei,ej,ek] using hh

namespace Tight
variable {A : Finset (ZMod q)} (H : Tight y w c A)
include H

theorem plane_unique [DecidableEq I] (hs : Flat y S)
    (ht : Witness y w t z) (hu : Witness y w u b) (hc : Confined S t) (hc' : Confined S u) :
    eval y z = eval y b := by
  obtain ⟨l,hl,m,hm,hlm⟩ := one_lt_card.mp (show 1 < S.card by
    by_contra! he; exact H.missing ht S (by omega) hc)
  have cap := H.size hs hl hm hlm
  obtain ⟨i,hi,j,hj,k,hk,r,hd⟩ := H.hv.triangle H.hi H.hn (H.three ht hc cap).1
    (fun p h1 q h2 r h3 => (hs p h1 q h2 r).mpr (.inl h3))
  have eq := hd.eq_set hi hj hk cap
  have hc1 : Confined {i,j,k} t := eq ▸ hc
  have hc2 : Confined {i,j,k} u := eq ▸ hc'
  by_contra hne
  obtain ⟨v,d,hv,hc3,hv'⟩ := H.long_axis hd ht hc1 hu hc2 hne
  have le := H.axis_bound hd hv hc3
  have bound := (hv.lift (fun l => (H.hw l).1)).1
  linarith [(bound i).2,mul_lt_of_lt_one_left hd.2.2.2.1 ((bound k).2.trans (H.hw k).2)]

theorem unique [DecidableEq I] (hf : Respects y F) (hn : F ≠ 0) (hp : ∀ m, 0 ≤ F m)
    (ht : Witness y w t z) (hu : Witness y w u b)
    (h1 : ∑ m, t m*F m = 0) (h2 : ∑ m, u m*F m = 0) : eval y z = eval y b := by
  classical
  let S := univ.filter fun m => F m = 0
  have mem m : m ∈ S ↔ F m = 0 := by simp [S]
  have hs := hf.flat hn H.apart mem
  have conf (v d) (h : Witness y w v d) (hh : ∑ m, v m*F m = 0) : Confined S v := by
    intro l hl
    exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun m _ => mul_nonneg (h.1 m).1 (hp m))).mp hh l (mem_univ l))).resolve_right
      (fun e => hl ((mem l).mpr e))
  exact H.plane_unique hs ht hu (conf _ _ ht h1) (conf _ _ hu h2)

end Tight

end UniformCount.Columns
