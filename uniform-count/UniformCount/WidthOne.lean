module

public import UniformCount.TetraSquare
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! The eight-vertex case of Howe's width-one theorem. A width
direction for a maximum-volume tetrahedron already works on the full
set of vertices. Normalize the level of the zero vertex to be zero. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Tetra

structure Width (M : AddSubgroup XYZ) (V : Finset XYZ) where
  h : XYZ →+ ℤ
  D : ℤ
  pos : 0 < D
  int : ∀ x ∈ M, D ∣ h x
  levels : ∀ x ∈ V, h x = 0 ∨ h x = D
  top : ∃ x ∈ V, h x = D

namespace Tetra
variable {M : AddSubgroup XYZ} {V : Finset XYZ} {v : Quad} {x : XYZ}
  {i j k l : Fin 4} {g : ℤ}

theorem upper (H : Bare M V) (T : Maximal V v) (S : Scale (grid M v) (vol v) g)
    (f : Four i j k l) (op : ∀ a ∈ grid M v, vol v ∣ a i+a j) (hx : x ∈ V) :
    num v x i+num v x j ≤ vol v := by
  by_contra! lt
  have mem := num_mem (H.mem _ hx) v
  obtain ⟨n,hn⟩ := op _ mem
  have big : 1 < n := lt_of_mul_lt_mul_left (by rw [← hn,mul_one]; exact lt) T.pos.le
  have li := (abs_le.mp (T.le hx i)).2
  have lj := (abs_le.mp (T.le hx j)).2
  have : n ≤ 2 := le_of_mul_le_mul_left (by rw [← hn]; linarith) T.pos
  rw [show n = 2 by omega] at hn
  have hi : num v x i = vol v := by omega
  have hj : num v x j = vol v := by omega
  have e := num_sum v x
  rw [f.sum] at e
  have d := S.zero mem (i := i) (by rw [hi]) k
  have b := abs_le.mp (T.le hx k)
  have b' := abs_le.mp (T.le hx l)
  rcases eq_or_ne (num v x k) 0 with h|h
  · exact square H T S f.swap op hx hi hj (by omega) h
  have hh : vol v ≤ -num v x k := Int.le_of_dvd (by omega) (dvd_neg.mpr d)
  exact square H T S f op hx hi hj (by omega) (by omega)

theorem levels (H : Bare M V) (T : Maximal V v) (S : Scale (grid M v) (vol v) g)
    (f : Four i j k l) (op : ∀ a ∈ grid M v, vol v ∣ a i+a j) (hx : x ∈ V) :
    num v x i+num v x j = 0 ∨ num v x i+num v x j = vol v := by
  have op' (a) (ha : a ∈ grid M v) : vol v ∣ a k+a l := by
    have d : vol v ∣ ∑ i, a i := ha.1
    rw [f.sum,add_assoc (a i+a j)] at d
    exact (dvd_add_right (op a ha)).mp d
  have up := upper H T S f op hx
  have down := upper H T S f.pairs op' hx
  have e := num_sum v x
  rw [f.sum] at e
  rcases eq_or_ne (num v x i+num v x j) 0 with he|he
  · exact .inl he
  exact .inr (up.antisymm (Int.le_of_dvd (by omega) (op _ (num_mem (H.mem _ hx) v))))

theorem width (H : Bare M V) (hc : V.card = 8) (hz : 0 ∈ V) (T : Maximal V v) :
    Nonempty (Width M V) := by
  obtain ⟨g,S⟩ := T.scale H hc
  obtain ⟨i,j,hij,op⟩ := S.white
  obtain ⟨k,l,f⟩ := complete hij
  let h := row v i+row v j
  let a x := num v x i+num v x j
  have val x : h x = a x-a 0 := by simp only [h,a,num,map_sub,AddMonoidHom.add_apply,map_zero]; abel
  have he x (hx : x ∈ V) : a x = 0 ∨ a x = vol v := levels H T S f op hx
  have hd x (hx : x ∈ M) : vol v ∣ h x := by
    rw [val]
    exact dvd_sub (op _ (num_mem hx v)) (op _ (num_mem (zero_mem M) v))
  rcases he 0 hz with e|e
  · refine ⟨h,vol v,T.pos,hd,fun x hx => ?_,v i,T.mem i,?_⟩
    · rw [val,e,sub_zero]; exact he x hx
    rw [val,e,sub_zero]; simp [a,at_vertex,hij]
  refine ⟨-h,vol v,T.pos,fun x hx => dvd_neg.mpr (hd x hx),fun x hx => ?_,v k,T.mem k,?_⟩
  · rw [AddMonoidHom.neg_apply,val,e]
    rcases he x hx with eq|eq <;> simp [eq]
  rw [AddMonoidHom.neg_apply,val,e]
  simp [a,at_vertex,f.ik.symm,f.jk.symm]

end Tetra

theorem Full.width {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
    {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} (H : Full y w c A) :
    Nonempty (Width (eval y).range (corners y)) := by
  obtain ⟨i,j,k,h⟩ := H.rank
  have e : vol ![y i,y j,y k,0] ≠ 0 := by simpa [vol,SiteFrame.det,edges] using h
  obtain ⟨v,T⟩ := maximum (corners y) _ (by
    intro m; fin_cases m
    · exact mem_corners.mpr (.inr ⟨i,rfl⟩)
    · exact mem_corners.mpr (.inr ⟨j,rfl⟩)
    · exact mem_corners.mpr (.inr ⟨k,rfl⟩)
    exact mem_corners.mpr (.inl rfl)) e
  exact Tetra.width H.bare H.eight (by simp) T

end UniformCount.Columns
