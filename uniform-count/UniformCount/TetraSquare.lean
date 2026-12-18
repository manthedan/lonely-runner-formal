module

public import UniformCount.MaxVolume
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! A vertex on the next level beyond the maximum tetrahedron
would complete a parallelogram with three of its vertices. The least
positive step towards the fourth vertex would then give a nonvertex
lattice point over the parallelogram. -/

@[expose] public section
namespace UniformCount.Columns.Tetra
open Finset

variable {M : AddSubgroup XYZ} {V : Finset XYZ} {v : Quad} {x : XYZ}
  {i j k l : Fin 4} {D g : ℤ}

structure Four (i j k l : Fin 4) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l

theorem complete (h : i ≠ j) : ∃ k l, Four i j k l := by
  obtain ⟨k,l,hkl,e⟩ := card_eq_two.mp (show ((univ.erase i).erase j).card = 2 by
    rw [card_erase_of_mem (by simp [h.symm]),card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin])
  have hm a (ha : a ∈ ({k,l} : Finset _)) : a ≠ j ∧ a ≠ i := by
    rw [← e] at ha; simpa using ha
  have hk := hm k (by simp)
  have hl := hm l (by simp)
  exact ⟨k,l,h,hk.2.symm,hl.2.symm,hk.1.symm,hl.1.symm,hkl⟩

theorem Four.sum (h : Four i j k l) {G : Type} [AddCommMonoid G] (a : Fin 4 → G) :
    ∑ m, a m = a i+a j+a k+a l := by
  obtain ⟨ij,ik,il,jk,jl,kl⟩ := h
  have e : (univ : Finset (Fin 4)) = {i,j,k,l} :=
    (eq_of_subset_of_card_le (subset_univ _) (by simp [ij,ik,il,jk,jl,kl])).symm
  rw [e]; simp [ij,ik,il,jk,jl,kl,add_assoc]

theorem Four.swap (h : Four i j k l) : Four i j l k :=
  ⟨h.ij,h.il,h.ik,h.jl,h.jk,h.kl.symm⟩

theorem Four.pairs (h : Four i j k l) : Four k l i j :=
  ⟨h.kl,h.ik.symm,h.jk.symm,h.il.symm,h.jl.symm,h.ij⟩

theorem across {B : AddSubgroup Coeff} {r : Coeff} (hr : Row B D r) (ij : D ∣ r i+r j) :
    r i+r j = D := by
  have lo := add_pos (hr.bd i).1 (hr.bd j).1
  obtain ⟨n,hn⟩ := ij
  have p := pos_of_mul_pos_right (hn ▸ lo) (by linarith [(hr.bd i).1,(hr.bd i).2] : 0 ≤ D)
  have hD : 0 < D := (hr.bd i).1.trans (hr.bd i).2
  have h : n < 2 := lt_of_mul_lt_mul_left (by rw [← hn]; linarith [(hr.bd i).2,(hr.bd j).2]) hD.le
  rw [hn,show n = 1 by omega,mul_one]

theorem square (H : Bare M V) (T : Maximal V v) (S : Scale (grid M v) (vol v) g)
    (f : Four i j k l) (op : ∀ a ∈ grid M v, vol v ∣ a i+a j)
    (hx : x ∈ V) (hi : num v x i = vol v) (hj : num v x j = vol v)
    (hk : num v x k = -vol v) (hl : num v x l = 0) : False := by
  have eq : x = v i+v j-v k := by
    apply smul_right_injective XYZ T.pos.ne'
    dsimp only
    have e := expansion v x
    rw [f.sum,hi,hj,hk,hl,neg_smul,zero_smul,add_zero] at e
    rw [← e,smul_sub,smul_add,sub_eq_add_neg]
  obtain ⟨a,ha,e⟩ := S.gen l
  have el : red (vol v) a l = g := by rw [red,e,Int.emod_eq_of_lt S.hp.le S.lt]
  have R := S.good ha (by intro h; exact S.hp.ne (by rw [← el,h]; rfl))
  let r := red (vol v) a
  have hh : r i+r j = vol v := across R (op _ R.mem)
  have e' := R.total
  rw [f.sum,el] at e'
  have ek : r k = vol v-g := by change r i+r j+r k+g = _ at e'; omega
  obtain ⟨_,z,hz,he⟩ := R.mem
  rw [f.sum,el] at he
  change r i • v i+r j • v j+r k • v k+g • v l = _ at he
  rw [ek] at he
  let b : Quad := ![x,v i,v j,v l]
  let s : Coeff := ![g,r i-g,r j-g,g]
  have hb m : b m ∈ V := by
    fin_cases m; exact hx; exact T.mem _; exact T.mem _; exact T.mem _
  have hs m : 0 ≤ s m := by
    fin_cases m
    · exact S.hp.le
    · exact sub_nonneg.mpr (S.gap R.mem _ (R.bd i).1)
    · exact sub_nonneg.mpr (S.gap R.mem _ (R.bd j).1)
    exact S.hp.le
  have hsum : ∑ m, s m = vol v := by simp [Fin.sum_univ_four,s]; linarith
  have ee : ∑ m, s m • b m = (∑ m, s m) • (z-v k) := by
    rw [hsum,smul_sub,← he,Fin.sum_univ_four]
    simp only [s,b,Matrix.cons_val,eq]
    module
  have h := H.extreme b hb s hs _ (sub_mem hz (H.mem _ (T.mem k))) ee
  have ee' : x = v l := (h 0 S.hp).trans (h 3 S.hp).symm
  simp only [ee',at_vertex,f.il.symm,↓reduceIte] at hi
  exact T.pos.ne hi

end UniformCount.Columns.Tetra
