module

public import UniformCount.SolidPairs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Pull a supporting form forward to the compressed list. A forbidden
mark must occur on a common face, and every compressed column there
can only use original columns on the corresponding face. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {S : Finset I} {T : Finset J}
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u t : J → ℝ} {F : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ}

theorem Cut.only {s : I → ℝ} {x : XYZ} (h : Cut y F) (hs : Realizes y s x)
    (he : ∑ i, s i*F i = 0) : Only y (univ.filter fun i => F i = 0) x :=
  fun _ ht => h.confined ht.1 ((h.law.congr (fun l => (ht.2 l).trans (hs.2 l).symm)).trans he)

theorem Cut.transport (h : Cut y F) (hv : ∀ j, InHull y (v j)) :
    ∃ f : J → ℝ, Respects v f ∧ (∀ j, 0 ≤ f j) ∧
      (∀ j, f j = 0 → Only y (univ.filter fun i => F i = 0) (v j)) ∧
      ∀ (s : I → ℝ) (t : J → ℝ), (∀ l, ∑ i, s i*y i l = ∑ j, t j*v j l) →
        ∑ i, s i*F i = ∑ j, t j*f j := by
  choose a ha _ using hv
  let f j := ∑ i, a j i*F i
  let b (t : J → ℝ) i := ∑ j, t j*a j i
  have eq (t : J → ℝ) (g : I → ℝ) :
      ∑ i, b t i*g i = ∑ j, t j*∑ i, a j i*g i := by
    simp only [b,sum_mul,mul_assoc,mul_sum]; rw [sum_comm]
  have eq' (t : J → ℝ) (l) : ∑ i, b t i*y i l = ∑ j, t j*v j l := by
    rw [eq]; simp only [fun j => (ha j).2 l]
  refine ⟨f,fun t ht => ?_,fun j => sum_nonneg fun i _ => mul_nonneg ((ha j).1 i) (h.pos i),
    fun j he => h.only (ha j) he,fun s t he => ?_⟩
  · exact (eq t F).symm.trans (h.law _ fun l => (eq' t l).trans (ht l))
  exact (h.law.congr (u := b t) fun l => (he l).trans (eq' t l).symm).trans (eq t F)

structure Passage (y : I → XYZ) (v : J → XYZ) (S : Finset I) (T : Finset J) : Prop where
  source : Flat y S
  target : Flat v T
  only : ∀ j ∈ T, Only y S (v j)

namespace Compressed
variable (C : Compressed y w v u) (H : Few y w c A)
include C H

theorem boundary (hm : 3 < ∑ j, u j) (ht : Under u t) (hp : 0 < ∑ j, t j)
    (hv : Realizes v t (eval y z)) (hz : eval c z ∉ A) :
    ∃ S T, Passage y v S T ∧ Confined T t := by
  classical
  obtain ⟨s,hs,_,_,he⟩ := C.pull t ht hp
  have bad : ¬OpenCounts y w s := fun e =>
    hz (H.open_mark e (fun l => (he l).trans (hv.2 l)))
  obtain ⟨F,hf,h0⟩ := separate_edge (fun i => (H.hw i).1) hs bad
  let S := univ.filter fun i => F i = 0
  have flat := hf.flat H.apart
  obtain ⟨f,law,pos,only,eq⟩ := hf.transport C.hull
  have nz : f ≠ 0 := by
    intro e
    have cap : (S.card:ℝ) ≤ 3 := by exact_mod_cast H.flat_card flat
    exact hm.not_ge ((C.charge S univ (fun j _ => only j (by simp [e]))).trans
      ((H.set_weight S).trans cap))
  have cut : Cut v f := ⟨law,nz,pos⟩
  exact ⟨S,_,⟨flat,cut.flat (C.apart H),fun j hj => only j (mem_filter.mp hj).2⟩,
    cut.confined hv.1 ((eq s t he).symm.trans h0)⟩

theorem shape [DecidableEq J] (hf : Flat v T) (hc : Confined T t) (ht : Under u t)
    (hp : 0 < ∑ j, t j) (hv : Realizes v t (eval y z)) :
    ∃ i j k, Diagonal v i j k 1 ∧ T = {i,j,k} ∧ eval y z = v k ∧
      1 < u i+u k ∧ 1 < u j+u k ∧ 0 < t k := by
  have bound m : t m < u m := by
    by_cases e : t m = 0
    · rw [e]; exact (C.wt m).1
    exact (ht m).2 e
  have lt m := (bound m).trans (C.wt m).2
  have two : 2 < T.card := by
    by_contra! he
    have cost : 1 < ∑ m, t m := by
      obtain ⟨s,hs,hp',le,val⟩ := C.pull t ht hp
      exact lt_of_not_ge fun e => H.no_cheap (z := z)
        ⟨hs,hp',le.trans e,fun l => (val l).trans (hv.2 l)⟩
    have eq : (∑ m ∈ T, t m) = ∑ m, t m := sum_subset (subset_univ _) fun m _ h => hc _ h
    have hh : 1 < T.card := by
      exact_mod_cast (show (1:ℝ) < T.card from (cost.trans_eq eq.symm).trans_le
        ((sum_le_sum fun m _ => (lt m).le).trans (by simp)))
    obtain ⟨i,j,ne,e⟩ := card_eq_two.mp (show T.card = 2 by omega)
    have pair l : (eval y z l:ℝ) = t i*v i l+t j*v j l := by
      rw [← hv.2,hc.sum,e,sum_pair ne]
    obtain ⟨hi,hj⟩ := C.no_fraction ⟨z,rfl⟩ (C.apart H i j ne) (hv.1 i) (lt i) (hv.1 j) (lt j) pair
    rw [e,sum_pair ne,hi,hj] at eq
    linarith
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  have cap := C.vertex.plane_set (C.apart H) (C.ne H) ne T
    (fun j hj => (hf _ ha _ hb j).mpr (.inl hj))
  obtain ⟨i,hi,j,hj,k,hk,r,hd⟩ := C.vertex.triangle C.inj (C.ne H) (show T.card = 3 by omega)
    (fun i hi j hj k hk => (hf _ hi _ hj k).mpr (.inl hk))
  have hr := C.unit H hd
  subst r
  have eq := hd.eq_set hi hj hk cap
  rw [eq] at hc
  have e l : (eval y z l:ℝ) = (t i+t k)*v i l+(t j+t k)*v j l := by
    rw [← hv.2,hd.sum hc,hd.2.2.2.2.2 l]; ring
  obtain ⟨m,n,em,en,ex⟩ := C.integral ⟨z,rfl⟩ (C.apart H i j hd.1) e
  have whole (l : J) (a : ℤ) (ea : t l+t k = (a:ℝ)) : a = 0 ∨ a = 1 := by
    have b : 0 ≤ a ∧ a < 2 := by
      exact_mod_cast (show (0:ℝ) ≤ a ∧ (a:ℝ) < 2 by
        constructor <;>
          linarith [hv.1 l,hv.1 k,lt l,lt k])
    omega
  have tk : 0 < t k := by
    by_contra! he'
    rw [hd.total hc] at hp
    rcases whole i m em with h|h <;> rcases whole j n en with g|g <;>
      rw [h] at em <;> rw [g] at en <;> push_cast at em en <;> linarith [lt i,lt j,hv.1 k]
  have m1 := (whole i m em).resolve_left (by intro h; rw [h,Int.cast_zero] at em; linarith [hv.1 i])
  have n1 := (whole j n en).resolve_left (by intro h; rw [h,Int.cast_zero] at en; linarith [hv.1 j])
  subst m n
  push_cast at em en
  refine ⟨i,j,k,hd,eq,?_,by linarith [bound i,bound k],by linarith [bound j,bound k],tk⟩
  rw [ex,one_smul,one_smul]
  funext l
  exact_mod_cast (show (v i l:ℝ)+v j l = v k l by rw [hd.2.2.2.2.2 l]; ring)

end Compressed
end UniformCount.Columns
