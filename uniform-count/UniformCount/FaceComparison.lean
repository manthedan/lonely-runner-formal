module

public import UniformCount.CompressedCut
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two lists on a face carrying a forbidden compressed diagonal.
The original face must also be a triangle. On a smaller face, split
the diagonal into its two summands and use uniqueness of coordinates. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {S : Finset I}
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ} {a b l : J}

structure Conflict (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q))
    (v : J → XYZ) (u : J → ℝ) (S : Finset I) (a b l : J) (z : I → ℤ) : Prop where
  base : Few y w c A
  comp : Compressed y w v u
  flat : Flat y S
  onlyA : Only y S (v a)
  onlyB : Only y S (v b)
  onlyL : Only y S (v l)
  diag : Diagonal v a b l 1
  eq : eval y z = v l
  bad : eval c z ∉ A
  highA : 1 < u a+u l
  highB : 1 < u b+u l
  fits : ∃ t, Lift y w t z

theorem Compressed.conflict (C : Compressed y w v u) (H : Few y w c A) {t}
    (hm : 3 < ∑ j, u j) (ht : Under u t) (hp : 0 < ∑ j, t j)
    (hv : Realizes v t (eval y z)) (hz : eval c z ∉ A) :
    ∃ S a b l, Conflict y w c A v u S a b l z := by
  classical
  obtain ⟨S,T,h,hc⟩ := C.boundary H hm ht hp hv hz
  obtain ⟨a,b,l,hd,e,he,ha,hb,_⟩ := C.shape H h.target hc ht hp hv
  obtain ⟨s,hs,_,_,he'⟩ := C.pull t ht hp
  exact ⟨S,a,b,l,H,C,h.source,h.only a (by simp [e]),h.only b (by simp [e]),
    h.only l (by simp [e]),hd,he,hz,ha,hb,s,hs,fun j => (he' j).trans (hv.2 j)⟩

namespace Conflict
variable (D : Conflict y w c A v u S a b l z)
include D

theorem swap : Conflict y w c A v u S b a l z := by
  obtain ⟨e,f,g,h,h',eq⟩ := D.diag
  exact ⟨D.base,D.comp,D.flat,D.onlyB,D.onlyA,D.onlyL,
    ⟨e.symm,g,f,h,h',fun j => by rw [eq,add_comm]⟩,D.eq,D.bad,D.highB,D.highA,D.fits⟩

theorem add (m) : (v l m:ℝ) = (v a m:ℝ)+v b m := by
  rw [D.diag.2.2.2.2.2 m]; ring

theorem sum : v l = v a+v b := by funext m; exact_mod_cast D.add m

theorem confined {t} (ht : Lift y w t z) : Confined S t :=
  D.onlyL t ⟨fun i => (ht.1 i).1,fun m => by rw [ht.2,D.eq]⟩

theorem triangle [DecidableEq I] : ∃ i j k r, Diagonal y i j k r ∧ S = {i,j,k} := by
  classical
  have H := D.base
  have cap := H.flat_card D.flat
  by_cases large : S.card = 3
  · obtain ⟨i,hi,j,hj,k,hk,r,h⟩ := H.hv.triangle H.hi H.hn large
      fun i hi j hj k hk => (D.flat _ hi _ hj k).mpr (.inl hk)
    exact ⟨i,j,k,r,h,h.eq_set hi hj hk cap⟩
  exfalso
  obtain ⟨t,ht⟩ := D.fits
  obtain ⟨s,hs,hc⟩ := D.comp.hull a
  obtain ⟨d,hd,_⟩ := D.comp.hull b
  obtain ⟨g,hg⟩ := D.comp.lat a
  have pos : 0 < ∑ i, s i := by
    by_contra! hn
    have zero (i) : s i = 0 := le_antisymm
      ((single_le_sum (fun m _ => hs.1 m) (mem_univ i)).trans hn) (hs.1 i)
    exact D.comp.ne H a (by funext m; exact_mod_cast
      (show (v a m:ℝ) = 0 by rw [← hs.2]; simp [zero]))
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have si := D.onlyA _ hs |>.mem ((hs.1 i).lt_of_ne (Ne.symm hi))
  obtain ⟨j,hj,sub⟩ : ∃ j, i ≠ j ∧ S ⊆ {i,j} := by
    by_cases h : ∃ j ∈ S, i ≠ j
    · obtain ⟨j,hj,he⟩ := h
      exact ⟨j,he,(eq_of_subset_of_card_le (by simp [insert_subset_iff,si,hj] :
        ({i,j} : Finset I) ⊆ S) (by rw [card_pair he]; omega)).ge⟩
    push Not at h
    obtain ⟨j,he⟩ : ∃ j, i ≠ j := by
      by_contra! e
      obtain ⟨r,s,t,hn⟩ := H.rank
      apply hn
      rw [← e r,← e s,← e t,triple_formula]; ring
    exact ⟨j,he,fun m hm => by rw [← h m hm]; simp⟩
  have pair {f x} (hf : Realizes y f x) (h : Confined S f) (m) :
      (x m:ℝ) = f i*y i m+f j*y j m := by
    have he : Confined {i,j} f := fun n hn => h n (fun e => hn (sub e))
    rw [← hf.2,he.sum,sum_pair hj]
  have eq (m) : t i*y i m+t j*y j m = (s i+d i)*y i m+(s j+d j)*y j m := by
    have hh := pair (x := eval y z) ⟨fun i => (ht.1 i).1,ht.2⟩ (D.confined ht) m
    rw [← hh,D.eq,D.add,pair hs (D.onlyA _ hs),pair hd (D.onlyB _ hd)]; ring
  obtain ⟨e,f⟩ := two_unique (H.apart i j hj) eq
  apply H.no_cheap (z := g) (t := s)
  refine ⟨fun m => ⟨hs.1 m,?_⟩,pos,hc,fun m => by rw [hg,hs.2]⟩
  by_cases hi' : m = i
  · subst m; linarith [hd.1 i,(ht.1 i).2]
  by_cases hj' : m = j
  · subst m; linarith [hd.1 j,(ht.1 j).2]
  rw [D.onlyA s hs m (fun he => (show m ∉ ({i,j} : Finset I) by simp [hi',hj']) (sub he))]
  exact (H.hw m).1

end Conflict
end UniformCount.Columns
