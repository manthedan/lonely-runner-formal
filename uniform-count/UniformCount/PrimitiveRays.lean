module

public import UniformCount.TriangleForm
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On each ray use its first step in the entire generated lattice.
The plane cut out by two columns is independent of the chosen pair. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

def FirstStep (y : I → XYZ) (i : I) (a : I → ℤ) (s : ℝ) :=
  0 < s ∧ (∀ l, (eval y a l:ℝ) = s*y i l) ∧
    ∀ (b : I → ℤ) (t : ℝ), 0 < t → (∀ l, (eval y b l:ℝ) = t*y i l) → s ≤ t

variable {a b : I → ℤ} {r s t : ℝ}

theorem first_step (hn : y i ≠ 0) : ∃ a s, FirstStep y i a s := by
  classical
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have hk' : (y i k:ℝ) ≠ 0 := by exact_mod_cast (show y i k ≠ 0 from hk)
  have ex : ∃ d : ℕ, ∃ (a : I → ℤ) (s : ℝ), 0 < s ∧ (∀ l, (eval y a l:ℝ) = s*y i l) ∧
      (eval y a k).natAbs = d :=
    ⟨_,Pi.single i 1,1,one_pos,by intro l; simp [eval_apply,Pi.single_apply,ite_mul],rfl⟩
  obtain ⟨a,s,hs,he,hd⟩ := Nat.find_spec ex
  refine ⟨a,s,hs,he,fun b t ht hb => ?_⟩
  have h := Nat.find_min' ex ⟨b,t,ht,hb,rfl⟩
  rw [← hd] at h
  have hh : |(eval y a k:ℝ)| ≤ |(eval y b k:ℝ)| := by
    simpa using (Nat.cast_le (α := ℝ)).mpr h
  rw [he,hb,abs_mul,abs_mul,abs_of_pos hs,abs_of_pos ht] at hh
  exact le_of_mul_le_mul_right hh (abs_pos.mpr hk')

theorem FirstStep.ray (h : FirstStep y i a s) : Ray y i a :=
  ⟨s,h.1,by classical exact h.2.2 (Pi.single i 1) 1 one_pos (by intro l; simp [eval_apply,Pi.single_apply,ite_mul]),h.2.1⟩

theorem FirstStep.multiple (h : FirstStep y i a s) (ht : 0 < t)
    (e : ∀ l, (eval y b l:ℝ) = t*y i l) :
    s ≤ t ∧ (s = t ∨ 2*s ≤ t) ∧ ∃ d : ℤ, eval y b = d • eval y a := by
  have hs := h.1
  have rem (d : ℤ) (l) : (eval y (b-d • a) l:ℝ) = (t-d*s)*y i l := by
    rw [map_sub,map_zsmul,Pi.sub_apply,Pi.smul_apply,zsmul_eq_mul]
    simp only [Int.cast_sub,Int.cast_mul,
      Int.cast_id,e,h.2.1]
    ring
  refine ⟨h.2.2 b t ht e,?_,?_⟩
  · rcases (h.2.2 b t ht e).eq_or_lt with hh|hh
    · exact .inl hh
    have hh2 := h.2.2 _ _ (by push_cast; linarith) (rem 1)
    push_cast at hh2; exact .inr (by linarith)
  let d := ⌊t/s⌋
  have h1 := (le_div_iff₀ hs).mp (Int.floor_le (t/s))
  have h2 := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (t/s))
  have h3 : t - d*s = 0 := by
    by_contra hn
    have hp : 0 < t - d*s := (sub_nonneg.mpr h1).lt_of_ne (Ne.symm hn)
    have := h.2.2 _ _ hp (rem d)
    unfold d at this; linarith
  refine ⟨d,sub_eq_zero.mp ?_⟩
  rw [← map_zsmul,← map_sub]
  funext l
  exact_mod_cast (show (eval y (b-d • a) l:ℝ) = 0 by rw [rem,h3,zero_mul])

theorem FirstStep.unit (h : FirstStep y i a s) : s ≤ 1 ∧ (s = 1 ∨ 2*s ≤ 1) ∧
    ∃ d : ℤ, y i = d • eval y a := by
  classical
  simpa [eval,Pi.single_apply] using h.multiple (b := Pi.single i 1) one_pos
    (by intro l; simp [eval_apply,Pi.single_apply,ite_mul])

theorem FirstStep.odd {g} (h : FirstStep y i a s) (hg : ExactParity y g) : g a ≠ 0 := by
  intro he
  obtain ⟨b,hb⟩ := hg.even _ he
  have hh (l) : (eval y b l:ℝ) = s/2*y i l := by
    have h1 : (eval y b l:ℝ) + eval y b l = eval y a l := by
      exact_mod_cast (show eval y b l + eval y b l = eval y a l from congrFun hb l)
    linarith [h.2.1 l]
  linarith [h.2.2 _ _ (half_pos h.1) hh,h.1]

def Flat (y : I → XYZ) (S : Finset I) :=
  ∀ i ∈ S, ∀ j ∈ S, ∀ k, triple (y i) (y j) (y k) = 0 ↔ k ∈ S ∨ i = j

theorem plane_flat (ha : Apart y) (hij : i ≠ j) :
    ∃ S : Finset I, i ∈ S ∧ j ∈ S ∧ Flat y S := by
  classical
  let n := normal (y i) (y j)
  let S := univ.filter fun k => ∑ l, n l*y k l = 0
  have mem (k) : k ∈ S ↔ ∑ l, n l*y k l = 0 := by simp [S]
  refine ⟨S,(mem _).mpr (show triple (y i) (y j) (y i) = 0 by rw [triple_formula]; ring),
    (mem _).mpr (show triple (y i) (y j) (y j) = 0 by rw [triple_formula]; ring),?_⟩
  intro u hu v hv k
  by_cases e : u = v
  · subst v; simp only [or_true,iff_true,triple_formula]; ring
  rw [or_iff_left e,mem]
  have zero (x : XYZ) (r : ℝ) (hx : ∑ l, n l*x l = 0) :
      ∑ l, (n l:ℝ)*(r*x l) = 0 := by
    simp_rw [mul_left_comm _ r,← mul_sum]
    rw [show ∑ l, (n l:ℝ)*x l = 0 by exact_mod_cast hx,mul_zero]
  constructor
  · intro h
    obtain ⟨r,s,hh⟩ := resolve_two (ha u v e) h
    have hz : ∑ l, (n l:ℝ)*y k l = 0 := by
      simp_rw [hh,mul_add,sum_add_distrib,zero _ r ((mem _).mp hu),zero _ s ((mem _).mp hv),add_zero]
    exact_mod_cast hz
  intro hk; by_contra hd
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (normal_ne (ha _ _ hij))
  obtain ⟨r,s,t,hh⟩ := resolve_three hd (Pi.single l 1)
  have hz : ∑ m, (n m:ℝ)*((Pi.single l 1 : XYZ) m:ℝ) = 0 := by
    simp_rw [hh,mul_add,sum_add_distrib,zero _ r ((mem _).mp hu),zero _ s ((mem _).mp hv),
      zero _ t hk,add_zero]
  simp [Pi.single_apply,mul_ite,n] at hz
  exact hl hz

end UniformCount.Columns
