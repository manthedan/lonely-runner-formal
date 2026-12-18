module

public import UniformCount.AlignedCharge
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! In projection replace the vertical column by the shorter lattice
vector on its ray. After reserving the diagonal, the whole original
vertical weight is still available on this shorter vector. -/

@[expose] public section
namespace UniformCount.Columns.Aligned
open Finset
open Planar (Point)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {y : I → XYZ} {w t : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ} {a b l : J}
  {i j k : I} {r s β ε : ℝ} {B : AxisBasis y}
  (L : Aligned y w c A v u i j k a b l z r s β ε)
include L

theorem reserve : ∃ t : I → ℝ, Lift y w t z ∧ Confined {i,j,k} t ∧ t i+t k = 1 ∧
    t j+ε*s*w j < w j := by
  have D := L.X.D
  have E := L.X.E
  obtain ⟨f,hf⟩ := D.fits
  obtain ⟨hi,_,_,_⟩ := L.split hf
  rw [L.horizontal,mul_one] at hi
  obtain ⟨d,hd,hdk⟩ := exists_between (show max (f k) (β+ε-ε*w j) < w k from
    max_lt (hf.1 k).2 L.slack)
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hd
  have pd := (hf.1 k).1.trans_lt h1
  have ld := hdk.trans_le L.ceiling
  have p1 := sub_pos.mpr (ld.trans L.height)
  have p2 := mul_pos (sub_pos.mpr ld) E.ps
  have bound : (β+ε-d)*s+ε*s*w j < w j := by
    have le : 2*ε*s ≤ 1 := (mul_le_of_le_one_right (by linarith [L.pe]) E.ls).trans
      (by linarith [L.X.pb,L.gap])
    linarith [mul_le_of_le_one_left (D.base.hw j).1.le le,mul_lt_mul_of_pos_right h2 E.ps]
  have fit := E.under (fun m => (D.base.hw m).1) (by linarith [(hf.1 i).2] : 1-d < w i)
    (show (β+ε-d)*s < w j by
      linarith [mul_pos (mul_pos L.pe E.ps) (D.base.hw j).1]) hdk
  refine ⟨tri i j k (1-d) ((β+ε-d)*s) d,⟨fun m => ⟨tri_nonneg p1.le p2.le pd.le m,fit m⟩,
    fun m => ?_⟩,fun m hm => ?_,?_,?_⟩
  · rw [tri_sum,D.eq,L.endpt m,E.eq m,L.horizontal]; ring
  · simp only [mem_insert,mem_singleton,not_or] at hm
    simp [tri,hm.1,hm.2.1,hm.2.2]
  · rw [E.at_tri.1,E.at_tri.2.2]; ring
  rw [E.at_tri.2.1]; exact bound

variable (he : eval y B.e = eval y z)
include he

theorem nonzero (m) : B.v m ≠ 0 := by
  have E := L.X.E
  have D := L.X.D
  intro h
  let n : ℝ := B.u m 0
  have eq : FaceCoords y i j r s (y m) n (n*(β+ε)) := by
    intro p
    rw [B.collinear h,Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_id,he,D.eq,L.endpt p]
    unfold n; ring
  have hm : m ∈ ({i,j,k} : Finset I) := by
    have tr : triple (y i) (y j) (y m) = 0 := by
      have hmul (p) : (y m p:ℝ) = n*r*y i p+n*(β+ε)*s*y j p := by rw [eq]; ring
      exact_mod_cast (show (triple (y i) (y j) (y m):ℝ) = 0 by
        rw [triple_formula]; push_cast; rw [hmul,hmul,hmul]; ring)
    exact ((D.flat i (by simp) j (by simp) m).mp tr).resolve_right E.ij
  simp only [mem_insert,mem_singleton] at hm
  have ht := add_pos_of_nonneg_of_pos L.X.pb L.pe
  rcases hm with hi|hj|hk
  · have hh := E.unique D.base.apart (a := n) (b := n*(β+ε)) (d := 1) (e := 0)
      (fun p => by rw [← eq,hi,L.horizontal]; ring)
    exact (mul_pos (show 0 < n by linarith [hh.1]) ht).ne' hh.2
  · have hh := E.unique D.base.apart (a := n) (b := n*(β+ε)) (d := 0) (e := 1/s)
      (fun p => by rw [← eq,hj]; have := E.ps; field_simp; ring)
    exact (one_div_pos.mpr E.ps).ne' (by rw [← hh.2,hh.1,zero_mul])
  have hh := E.unique D.base.apart (a := n) (b := n*(β+ε)) (d := 1) (e := 1)
    (fun p => by rw [← eq,hk,E.eq p]; ring)
  have h2 := hh.2; rw [hh.1,one_mul] at h2
  exact L.height.ne h2

omit he in
theorem resize :
    ∃ V : I → Point, ∀ m, Center.real (V m) =
      (if m = j then ε*s else 1) • Center.real (B.v m) := by
  obtain ⟨d,hd⟩ := L.X.D.comp.lat b
  have eq (l) : (eval B.u d l:ℝ) = ε*s*B.u j l := by
    have h := B.coord (z := d) (t := Pi.single j (ε*s)) (fun m => by
      rw [hd,L.vertical]; simp [Pi.single_apply,ite_mul]) l
    simpa [Pi.single_apply,ite_mul] using h.symm
  refine ⟨Function.update B.v j (eval B.u d 1,eval B.u d 2),fun m => ?_⟩
  by_cases e : m = j
  · subst m
    ext <;> simp [AxisBasis.v,eq]
  simp [e]

theorem same {p r' : Point} (h : Center.Frame p r')
    (ht : Realizes y t (eval y z)) (hc : Confined (B.plane p) t) : B.plane p = {i,j,k} := by
  have D := L.X.D
  have old := D.onlyL t (by rwa [← D.eq])
  have pos : 0 < ∑ m, t m := by
    by_contra! h'
    have zero m : t m = 0 := le_antisymm
      ((single_le_sum (fun l _ => ht.1 l) (mem_univ m)).trans h') (ht.1 m)
    exact B.nonzero (by rw [he]; funext m; exact_mod_cast (show (eval y z m:ℝ) = 0 by
      rw [← ht.2]; simp [zero]))
  obtain ⟨m,_,hm⟩ := exists_ne_zero_of_sum_ne_zero pos.ne'
  have mp := (ht.1 m).lt_of_ne (Ne.symm hm)
  obtain ⟨n,hn,np⟩ : ∃ n, m ≠ n ∧ 0 < t n := by
    by_contra! hn
    have zero n (hne : n ≠ m) := (hn n (Ne.symm hne)).antisymm (ht.1 n)
    have eq (d : Fin 3) (hd : d ≠ 0) : B.u m d = 0 := by
      have e := B.coord (z := B.e) (t := t) (fun l => by rw [ht.2,he]) d
      rw [sum_eq_single_of_mem m (mem_univ _) (fun n _ h => by rw [zero n h,zero_mul]),
        AxisBasis.e,B.inv,ite_eq_right hd,Int.cast_zero] at e
      exact_mod_cast (mul_eq_zero.mp e).resolve_left hm
    exact L.nonzero he m (Prod.ext (eq 1 (by decide)) (eq 2 (by decide)))
  exact (B.flat D.base.apart h.ne).same D.flat (hc.mem mp) (hc.mem np)
    (old.mem mp) (old.mem np) hn

end UniformCount.Columns.Aligned
