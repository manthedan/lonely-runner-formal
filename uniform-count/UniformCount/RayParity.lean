module

public import UniformCount.HullSupport
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Work inside the generated lattice. On each ray take a shortest
representative. Between two rays take a point minimizing a nonzero
minor with the first ray. Its parity differs both from zero and from
the first representative. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {n : ℕ}

abbrev ParityVector (n : ℕ) := Fin n → ZMod 2

def Halves (y : I → XYZ) (g : (I → ℤ) → ParityVector n) :=
  g 0 = 0 ∧ ∀ a b, g a = g b → ∃ c, ∀ j, 2 * eval y c j = eval y a j + eval y b j

theorem colors (v : I → Fin n → ℤ) :
    ∃ g : (I → ℤ) → ParityVector n, g 0 = 0 ∧
    (∀ a b, g a = g b → ∃ c, ∀ j, 2 * eval v c j = eval v a j + eval v b j) ∧
    ∀ a b c, eval v c + eval v c = eval v a + eval v b → g a = g b := by
  let M := (eval v).range
  let p := (eval v).rangeRestrict
  obtain ⟨e,f,hf⟩ := coordinates M
  refine ⟨fun a l => (e (p a) l : ZMod 2),by ext; simp,?_,?_⟩
  swap
  · intro a b c he
    have hx : p c + p c = p a + p b := Subtype.ext he
    have hh := congrArg e hx
    rw [map_add,map_add] at hh
    funext j
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
    have hj : e (p c) j + e (p c) j = e (p a) j + e (p b) j := congrFun hh j
    exact ⟨e (p b) j-e (p c) j,by omega⟩
  intro a b h
  have hm (l) : ∃ x : ℤ, 2*x = e (p a) l + e (p b) l := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (e (p a) l) (e (p b) l) 2).mp (congrFun h l)
    exact ⟨e (p a) l+k,by omega⟩
  choose x hx using hm
  have he : x+x = e (p a)+e (p b) := by
    funext k; rw [Pi.add_apply,Pi.add_apply,← two_mul,hx]
  have h' := congrArg f he
  rw [map_add,map_add,hf _,hf _] at h'
  obtain ⟨z,hz⟩ := (eval v).rangeRestrict_surjective (f x)
  rw [← hz] at h'
  exact ⟨z,fun l => by rw [two_mul]; exact congrFun (congrArg Subtype.val h') l⟩

theorem colors_plane (a : XYZ) (ha : a ≠ 0) (hp : ∀ i, ∑ l, a l*y i l = 0) :
    ∃ g : (I → ℤ) → ParityVector 2, Halves y g := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ha
  let v (i : I) (l : Fin 2) := y i (k.succAbove l)
  obtain ⟨g,h0,hg,_⟩ := colors v
  refine ⟨g,h0,fun b c h => ?_⟩
  obtain ⟨z,hz⟩ := hg b c h
  have eq (l) (hl : l ≠ k) : 2 * eval y z l = eval y b l + eval y c l := by
    obtain ⟨u,rfl⟩ := Fin.exists_succAbove_eq hl
    simpa only [eval_apply,v] using hz u
  refine ⟨z,fun l => ?_⟩
  by_cases he : l = k
  · subst l
    have hval (t) : ∑ l, a l * eval y t l = 0 := by
      simp_rw [eval_apply,mul_sum]
      rw [sum_comm]
      refine sum_eq_zero fun i _ => ?_
      simp_rw [mul_left_comm _ (t i),← mul_sum,hp,mul_zero]
    apply mul_left_cancel₀ (show a k ≠ 0 from hk)
    apply sub_eq_zero.mp
    calc
      _ = ∑ l, (a l*(2*eval y z l) - a l*(eval y b l+eval y c l)) :=
        (sum_eq_single_of_mem k (mem_univ _) fun l _ hl => by rw [eq l hl,sub_self]).symm
      _ = 0 := by
        simp_rw [mul_left_comm _ (2:ℤ),mul_add,sum_sub_distrib,sum_add_distrib,← mul_sum,hval]
        norm_num
  exact eq l he

def Ray (y : I → XYZ) (i : I) (z : I → ℤ) :=
  ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ l, (eval y z l:ℝ) = r*y i l

def BetweenRays (y : I → XYZ) (i j : I) (z : I → ℤ) :=
  ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ r+s ≤ 1 ∧
    ∀ l, (eval y z l:ℝ) = r*y i l+s*y j l

variable {g : (I → ℤ) → ParityVector n}

theorem Halves.ray (h : Halves y g) (i : I) (hi : y i ≠ 0) :
    ∃ z, Ray y i z ∧ g z ≠ 0 := by
  classical
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hi
  have ex : ∃ d : ℕ, ∃ z, Ray y i z ∧ (eval y z k).natAbs = d := by
    refine ⟨_,Pi.single i 1,⟨1,one_pos,le_rfl,fun l => ?_⟩,rfl⟩
    simp [eval_apply,Pi.single_apply,ite_mul]
  obtain ⟨z,⟨r,hr,hr',he⟩,hz⟩ := Nat.find_spec ex
  refine ⟨z,⟨r,hr,hr',he⟩,fun hg => ?_⟩
  obtain ⟨b,hb⟩ := h.2 z 0 (hg.trans h.1.symm)
  simp only [map_zero,Pi.zero_apply,add_zero] at hb
  have hs : Ray y i b := by
    refine ⟨r/2,by positivity,by linarith,fun l => ?_⟩
    have he' : 2*(eval y b l:ℝ) = eval y z l := by exact_mod_cast hb l
    linarith [he l]
  have := Nat.find_min' ex ⟨b,hs,rfl⟩
  have ne : eval y z k ≠ 0 := by
    have hh : (y i k:ℝ) ≠ 0 := by exact_mod_cast (show y i k ≠ 0 from hk)
    exact_mod_cast (he k).symm ▸ (mul_ne_zero hr.ne' hh)
  have := hb k
  omega

theorem Halves.between (h : Halves y g) {i j : I} (hn : ¬Parallel (y i) (y j))
    {a b} (ha : Ray y i a) (hb : Ray y j b) (he : g a = g b) :
    ∃ z, BetweenRays y i j z ∧ g z ≠ 0 ∧ g z ≠ g a := by
  classical
  unfold Parallel at hn
  push Not at hn
  obtain ⟨k,l,hn⟩ := hn
  obtain ⟨r,hr,hr',hv⟩ := ha
  obtain ⟨s,hs,hs',hw⟩ := hb
  let D (z) := y i k * eval y z l - y i l * eval y z k
  have ex : ∃ d : ℕ, ∃ z, BetweenRays y i j z ∧ (D z).natAbs = d := by
    obtain ⟨z,hz⟩ := h.2 a b he
    refine ⟨_,z,⟨r/2,s/2,by positivity,by positivity,by linarith,fun t => ?_⟩,rfl⟩
    have eq : 2*(eval y z t:ℝ) = eval y a t + (eval y b t:ℝ) := by exact_mod_cast hz t
    rw [hv,hw] at eq; linarith
  obtain ⟨z,hz,hd⟩ := Nat.find_spec ex
  refine ⟨z,hz,?_⟩
  obtain ⟨u,v,hu,hv',huv,he'⟩ := hz
  have eq : (D z:ℝ) = v*(y i k*(y j l:ℝ)-y i l*(y j k:ℝ)) := by
    simp only [D,Int.cast_sub,Int.cast_mul,he']; ring
  have ne : D z ≠ 0 := by
    have hh : y i k*(y j l:ℝ) ≠ y i l*(y j k:ℝ) := by exact_mod_cast hn
    exact_mod_cast (show (D z:ℝ) ≠ 0 by rw [eq]; exact mul_ne_zero hv'.ne' (sub_ne_zero.mpr hh))
  have step (c : I → ℤ) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hc : ∀ m, (eval y c m:ℝ) = t*y i m) (e : g z = g c) : False := by
    obtain ⟨x,hx⟩ := h.2 z c e
    have hmid (m) : 2*(eval y x m:ℝ) = eval y z m + (eval y c m:ℝ) := by exact_mod_cast hx m
    have h1 : BetweenRays y i j x := by
      refine ⟨(u+t)/2,v/2,by positivity,by positivity,by linarith,fun m => ?_⟩
      have := hmid m; rw [hc,he'] at this; linarith
    have h2 : 2*D x = D z := by
      have h3 : 2*(D x:ℝ) = D z := by
        simp only [D,Int.cast_sub,Int.cast_mul]
        linear_combination (y i k:ℝ) * hmid l - (y i l:ℝ) * hmid k +
          (y i k:ℝ) * hc l - (y i l:ℝ) * hc k
      exact_mod_cast h3
    have := Nat.find_min' ex ⟨x,h1,rfl⟩
    omega
  exact ⟨fun hh => step 0 0 le_rfl zero_le_one (by simp) (hh.trans h.1.symm),
    step a r hr.le hr' hv⟩

end UniformCount.Columns
