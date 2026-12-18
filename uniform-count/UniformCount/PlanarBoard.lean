module

public import UniformCount.PlanarCone
public import UniformCount.BoundaryGrowth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite form of the limit data. C consists of the quotient marks
with full fibers. Only a terminal element of C needs a residual witness.
The packet condition includes a positive margin for all floor errors. -/

@[expose] public section
namespace UniformCount.Planar
open Finset Width Columns

variable {I G : Type} [Fintype I] [AddCommGroup G]

def pos (x y : I → ℤ) := univ.filter fun i => y i = 0 ∧ 0 < x i
def neg (x y : I → ℤ) := univ.filter fun i => y i = 0 ∧ x i < 0
def zeros (x y : I → ℤ) := univ.filter fun i => y i = 0 ∧ x i = 0
def above (y : I → ℤ) := univ.filter fun i => y i ≠ 0

def U (w : I → ℝ) (x y : I → ℤ) := ∑ i ∈ pos x y, w i * (x i:ℝ)
def V (w : I → ℝ) (x y : I → ℤ) := ∑ i ∈ neg x y, w i * -(x i:ℝ)

structure Board (m h : ℕ) (δ : ℝ) (w : I → ℝ) (x y : I → ℤ)
    (χ : Point →+ G) (C : Finset G) : Prop where
  marks : 2 ≤ m
  mult : 0 < h
  gap : 0 < δ
  hw : ∀ i, 0 < w i
  total : (m:ℝ)+2+δ < ∑ i, w i
  zero : ∑ i ∈ zeros x y, w i ≤ 1
  off : ∃ t : ℕ, C.card < t * addOrderOf (χ (1,0)) ∧ (t:ℝ) < ∑ i ∈ above y, w i
  card : C.card*h < m
  miss : 0 ∉ C
  colors : ∀ p, Open w x y p → χ p ∈ C
  cost : ∀ t p, Cheap w x y t p → ¬Open w x y p
  terminal : ∀ t, Cheap w x y t (1,0) → ∀ a ∈ C, a+χ (1,0) ∉ C →
    ∃ b p, Fits (w-t) b ∧ Site x y b p ∧ χ p = a
  packets : h = 1 → ∀ D : ℝ, 0 < D → U w x y ≤ D → V w x y ≤ D →
    (∑ i ∈ zeros x y, w i) + (∑ i ∈ pos x y, w i)*(∑ i ∈ neg x y, w i)/D ≤ 1+δ

variable {m h : ℕ} {δ : ℝ} {w : I → ℝ} {x y : I → ℤ} {χ : Point →+ G} {C : Finset G}

theorem partition (w : I → ℝ) (x y : I → ℤ) :
    (∑ i, w i) = (∑ i ∈ zeros x y, w i) + (∑ i ∈ pos x y, w i) +
      (∑ i ∈ neg x y, w i) + ∑ i ∈ above y, w i := by
  simp only [zeros,pos,neg,above,sum_filter,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> first | omega | simp_all

theorem pos_mass (hw : ∀ i, 0 < w i) (x y : I → ℤ) :
    ∑ i ∈ pos x y, w i ≤ U w x y := by
  refine sum_le_sum fun i hi => le_mul_of_one_le_right (hw i).le ?_
  exact_mod_cast (show 1 ≤ x i from (mem_filter.mp hi).2.2)

theorem neg_mass (hw : ∀ i, 0 < w i) (x y : I → ℤ) :
    ∑ i ∈ neg x y, w i ≤ V w x y := by
  refine sum_le_sum fun i hi => le_mul_of_one_le_right (hw i).le ?_
  exact_mod_cast (show 1 ≤ -x i by have := (mem_filter.mp hi).2.2; omega)

theorem has_pos (hu : 0 < U w x y) : ∃ i, y i = 0 ∧ 0 < x i := by
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero hu.ne'
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem has_neg (hv : 0 < V w x y) : ∃ i, y i = 0 ∧ x i < 0 := by
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero hv.ne'
  exact ⟨i,(mem_filter.mp hi).2⟩

theorem Board.has_above (H : Board m h δ w x y χ C) (hy : ∀ i, 0 ≤ y i) :
    ∃ i, 0 < y i := by
  obtain ⟨t,_,ht⟩ := H.off
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero ((Nat.cast_nonneg _).trans_lt ht).ne'
  exact ⟨i,lt_of_le_of_ne (hy _) (Ne.symm (mem_filter.mp hi).2)⟩

theorem height_zero {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) (hy : ∀ i, 0 ≤ y i)
    (hz : dot b y = 0) (i) (hi : b i ≠ 0) : y i = 0 := by
  have e := (sum_eq_zero_iff_of_nonneg (s := univ) (f := fun i => b i*(y i:ℝ))
    (fun i _ => mul_nonneg (hb _) (by exact_mod_cast hy i))).mp hz i (mem_univ i)
  exact_mod_cast (mul_eq_zero.mp e).resolve_left hi

theorem height_nonneg {b : I → ℝ} (hb : ∀ i, 0 ≤ b i) (hy : ∀ i, 0 ≤ y i)
    {p : Point} (hs : Site x y b p) : 0 ≤ p.2 := by
  have h : 0 ≤ dot b y := sum_nonneg fun i _ => mul_nonneg (hb _) (by exact_mod_cast hy i)
  rw [hs.2] at h; exact_mod_cast h

theorem ray_limit {t : I → ℝ} (ht : Fits w t) (hy : ∀ i, 0 ≤ y i)
    (hz : dot t y = 0) (hu : 0 < U w x y) : dot t x < U w x y := by
  apply lt_of_le_of_lt (b := ∑ i ∈ pos x y, t i*(x i:ℝ))
  · rw [pos,sum_filter]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    next h =>
      by_cases hi : t i = 0
      · simp [hi]
      have := height_zero (fun j => (ht j).1) hy hz i hi
      exact mul_nonpos_of_nonneg_of_nonpos (ht i).1 (by exact_mod_cast le_of_not_gt (fun hx => h ⟨this,hx⟩))
  obtain ⟨i,hi⟩ := has_pos hu
  exact sum_lt_sum_of_nonempty ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩ fun j hj =>
    mul_lt_mul_of_pos_right (ht j).2 (by exact_mod_cast (mem_filter.mp hj).2.2)

theorem unit_step (hw : ∀ i, 0 < w i) (hu : 1 < U w x y) :
    ∃ t, Cheap w x y t (1,0) := by
  classical
  let r := U w x y
  have hr : 1 < r := hu
  have hr' : 0 < r := by linarith
  let t i := if i ∈ pos x y then w i/r else 0
  refine ⟨t,fun i => ?_,?_,?_,?_⟩
  · unfold t; split
    · exact ⟨div_nonneg (hw i).le hr'.le,div_lt_self (hw i) hr⟩
    exact ⟨le_rfl,hw _⟩
  · simp only [t,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_div]
    exact (div_le_one hr').mpr (pos_mass hw x y)
  · simp only [dot,t,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,
      div_mul_eq_mul_div,← sum_div,Int.cast_one]
    exact div_self hr'.ne'
  simp only [dot,t,ite_mul,zero_mul,← sum_filter,filter_mem_eq_inter,univ_inter,Int.cast_zero]
  exact sum_eq_zero fun i hi => by rw [(mem_filter.mp hi).2.1,Int.cast_zero,mul_zero]

end UniformCount.Planar
