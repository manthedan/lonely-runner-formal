module

public import UniformCount.AlignedMass
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Charge the vertical compressed ray to its original column alone.
A unit mixture of the two other compressed columns must use only the
original horizontal and diagonal columns. This gives the extra slack
needed to project along the forbidden diagonal. -/

@[expose] public section
namespace UniformCount.Columns.Aligned
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ} {a b l : J}
  {i j k : I} {r s β ε : ℝ} (L : Aligned y w c A v u i j k a b l z r s β ε)
include L

theorem ray_charge : u b ≤ w j := by
  classical
  have D := L.X.D
  have E := L.X.E
  have on : Only y {j} (v b) := by
    intro t ht
    have hc := D.onlyB t ht
    have h := E.budget D.base.apart ht hc L.X.q'
    have hk := h.1.antisymm (ht.1 k)
    have hi := (E.split D.base.apart ht hc L.X.q').1
    rw [hk,sub_zero,zero_mul] at hi
    intro m hm
    by_cases e : m ∈ ({i,j,k} : Finset I)
    · simp only [mem_insert,mem_singleton] at hm e
      rcases e with rfl|rfl|rfl <;> first | assumption | contradiction
    exact hc m e
  simpa only [sum_singleton] using D.comp.charge {j} {b} (by
    intro m hm; rw [mem_singleton.mp hm]; exact on)

theorem slack : β+ε-ε*w j < w k := by
  classical
  have D := L.X.D
  have E := L.X.E
  have h₁ := D.highA
  have h₂ := D.highB
  obtain ⟨d,hd,hdu⟩ := exists_between (show max (1-u a) (1-w j) < u l by
    rw [max_lt_iff]; constructor <;> linarith [L.ray_charge])
  obtain ⟨ha,hj⟩ := max_lt_iff.mp hd
  have pd : 0 < d := by linarith [(D.comp.wt a).2]
  have ld : d < 1 := hdu.trans (D.comp.wt l).2
  let t := tri a b l (1-d) 0 d
  have under := D.diag.under (fun m => (D.comp.wt m).1)
    (by linarith : 1-d < u a) (D.comp.wt b).1 hdu
  obtain ⟨f,hf,_,cost,he⟩ := D.comp.pull t
    (fun m => ⟨tri_nonneg (sub_nonneg.mpr ld.le) le_rfl pd.le m,fun _ => under m⟩)
    (by unfold t; rw [tri_total]; linarith)
  have hs : ∑ m, f m ≤ 1 := by unfold t at cost; rw [tri_total] at cost; linarith
  let g := f+Pi.single j ((1-d)*(ε*s))
  have val : Realizes y g (v l) := by
    refine ⟨fun m => add_nonneg (hf m).1 ?_,fun m => ?_⟩
    · simp only [Pi.single_apply]; split; exact mul_nonneg (sub_nonneg.mpr ld.le)
        (mul_nonneg L.pe.le E.ps.le)
      exact le_rfl
    simp only [g,Pi.add_apply,add_mul,sum_add_distrib,he,t,tri_sum,Pi.single_apply,ite_mul,
      zero_mul,sum_ite_eq',mem_univ,ite_true,D.add,L.vertical]
    ring
  have hc := D.onlyL g val
  have hj' : g j = f j+(1-d)*(ε*s) := by simp [g]
  obtain ⟨hi,hj''⟩ := E.split D.base.apart val hc L.endpt
  simp only [g,Pi.add_apply,Pi.single_eq_of_ne E.ij,Pi.single_eq_of_ne E.jk.symm,add_zero,
    L.horizontal,mul_one] at hi
  have eq : f i+f k ≤ ∑ m, f m := by
    rw [← sum_pair E.ik]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hf i).1)
  have sub : f i+f j+f k ≤ ∑ m, f m := by
    rw [add_assoc,← sum_pair E.jk,← sum_insert (show i ∉ ({j,k} : Finset I) by simp [E.ij,E.ik])]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => (hf i).1)
  have fj : f j = 0 := by linarith [(hf j).1]
  have gk : g k = f k := by simp [g,E.jk.symm]
  rw [hj',fj,zero_add,gk] at hj''
  have h' : (1-d)*ε = β+ε-f k := mul_right_cancel₀ E.ps.ne' (by rw [mul_assoc]; exact hj'')
  nlinarith [L.pe,(hf k).2]

theorem basis : ∃ B : AxisBasis y, eval y B.e = eval y z := by
  have D := L.X.D
  have C := D.comp
  obtain ⟨B,h⟩ := AxisBasis.exists_basis (P := fun g => eval y g = eval y z) (z := z) rfl
    (by rw [D.eq]; exact C.ne D.base l) D.base.rank (by
      intro d hd x a' ha' ha'' he
      have hh (m) : (eval y x m:ℝ) = a'*v a m+a'*v b m := by rw [he,hd,D.eq,D.add]; ring
      have eq := C.no_fraction ⟨x,rfl⟩ (C.apart D.base a b D.diag.1) ha'.le ha'' ha'.le ha'' hh
      exact (ha'.ne' eq.1).elim)
  exact ⟨B,h⟩

end UniformCount.Columns.Aligned
