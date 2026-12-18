module

public import UniformCount.SupportCaps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Four directions in a class of mass greater than three. Three
give coordinates, and the fourth has at least two nonzero coefficients
in them. All caps here concern supported selections. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

def normal (a b : XYZ) : XYZ := fun i =>
  if i = 0 then a 1*b 2-a 2*b 1 else if i = 1 then a 2*b 0-a 0*b 2 else a 0*b 1-a 1*b 0

def triple (a b c : XYZ) := ∑ j, normal a b j * c j

theorem triple_formula (a b c : XYZ) : triple a b c =
    (a 1*b 2-a 2*b 1)*c 0+(a 2*b 0-a 0*b 2)*c 1+(a 0*b 1-a 1*b 0)*c 2 := by
  simp [triple,Fin.sum_univ_succ,normal]; ring

theorem normal_ne {a b : XYZ} (h : ¬Parallel a b) : normal a b ≠ 0 := by
  intro he
  have h0 : a 1*b 2-a 2*b 1 = 0 := congrFun he 0
  have h1 : a 2*b 0-a 0*b 2 = 0 := congrFun he 1
  have h2 : a 0*b 1-a 1*b 0 = 0 := congrFun he 2
  apply h
  intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem directions (hw : ∀ i, 0 < w i) (h : ¬CheapSupport y w)
    (S : Finset I) (hm : 3 < ∑ i ∈ S, w i) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, triple (y a) (y b) (y c) ≠ 0 ∧
      ¬Parallel (y a) (y d) ∧ ¬Parallel (y b) (y d) ∧ ¬Parallel (y c) (y d) := by
  classical
  have ne (i) : y i ≠ 0 := by
    intro he
    have hp := hw i
    apply h
    let s j := if j = i then min (w i/2) 1 else 0
    have hs : 0 < min (w i/2) 1 := lt_min (by linarith) one_pos
    refine ⟨s,0,⟨fun j => ?_,by simpa [s] using hs,fun l => ?_⟩,by simp [s]⟩
    · by_cases hj : j = i
      · subst j; simp [s,hs.le,show min (w i/2) 1 < w i from (min_le_left ..).trans_lt (by linarith)]
      simp [s,hj]
    simp [s,he,ite_mul]
  obtain ⟨a,ha,_⟩ := exists_ne_zero_of_sum_ne_zero ((by norm_num : (0:ℝ) < 3).trans hm).ne'
  obtain ⟨b,hb,hab⟩ : ∃ b ∈ S, ¬Parallel (y a) (y b) := by
    by_contra! hf
    linarith [line_cap h S _ (ne a) hf]
  obtain ⟨c,hc,hc'⟩ : ∃ c ∈ S, triple (y a) (y b) (y c) ≠ 0 := by
    by_contra! hf
    exact hm.not_ge (plane_cap h S _ (normal_ne hab) hf)
  refine ⟨a,ha,b,hb,c,hc,?_⟩
  let T i := S.filter fun j => Parallel (y i) (y j)
  have cap i := line_cap h (T i) _ (ne i) (fun j hj => (mem_filter.mp hj).2)
  by_contra! hf
  have hle : (∑ i ∈ S, w i) ≤ (∑ i ∈ T a, w i)+(∑ i ∈ T b, w i)+(∑ i ∈ T c, w i) := by
    simp only [T,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have := hf i hi hc'
    split_ifs <;> first | linarith [hw i] | tauto
  linarith [cap a,cap b,cap c]

theorem resolve_three {a b c : XYZ} (hd : triple a b c ≠ 0) (x : XYZ) :
    ∃ r s t : ℝ, ∀ j, (x j:ℝ) = r*a j+s*b j+t*c j := by
  let D := triple a b c
  have hh : (D:ℝ) ≠ 0 := by exact_mod_cast hd
  refine ⟨(triple b c x:ℝ)/D,(triple c a x:ℝ)/D,(triple a b x:ℝ)/D,fun j => ?_⟩
  have eq : x j*D = triple b c x*a j+triple c a x*b j+triple a b x*c j := by
    unfold D; simp only [triple_formula]; fin_cases j <;> ring!
  field_simp
  exact_mod_cast eq

theorem parallel_of_scale {x a : XYZ} {r : ℝ} (h : ∀ j, (x j:ℝ) = r*a j) : Parallel a x := by
  intro i j
  have he : (a i:ℝ)*x j = (a j:ℝ)*x i := by rw [h,h]; ring
  exact_mod_cast he

theorem outside_three {a b c d : XYZ} (hd : triple a b c ≠ 0)
    (ha : ¬Parallel a d) (hb : ¬Parallel b d) (hc : ¬Parallel c d)
    (x : XYZ) :
    ∃ A B C D : ℝ, (∀ j, (x j:ℝ) = A*a j+B*b j+C*c j+D*d j) ∧
      ((0 ≤ A ∧ 0 ≤ B) ∨ (0 ≤ A ∧ 0 ≤ C) ∨ (0 ≤ A ∧ 0 ≤ D) ∨
       (0 ≤ B ∧ 0 ≤ C) ∨ (0 ≤ B ∧ 0 ≤ D) ∨ (0 ≤ C ∧ 0 ≤ D)) := by
  obtain ⟨r,s,t,he⟩ := resolve_three hd d
  obtain ⟨u,v,w,hx⟩ := resolve_three hd x
  let N := 1+|u/r|+|v/s|+|w/t|
  have hp : 0 < N := by unfold N; positivity
  have h1 : u/r < N := by unfold N; linarith [le_abs_self (u/r),abs_nonneg (v/s),abs_nonneg (w/t)]
  have h2 : v/s < N := by unfold N; linarith [le_abs_self (v/s),abs_nonneg (u/r),abs_nonneg (w/t)]
  have h3 : w/t < N := by unfold N; linarith [le_abs_self (w/t),abs_nonneg (v/s),abs_nonneg (u/r)]
  suffices h : ∃ D : ℝ, ((0 ≤ u-D*r ∧ 0 ≤ v-D*s) ∨ (0 ≤ u-D*r ∧ 0 ≤ w-D*t) ∨
      (0 ≤ u-D*r ∧ 0 ≤ D) ∨ (0 ≤ v-D*s ∧ 0 ≤ w-D*t) ∨ (0 ≤ v-D*s ∧ 0 ≤ D) ∨ (0 ≤ w-D*t ∧ 0 ≤ D)) by
    obtain ⟨D,hD⟩ := h
    exact ⟨_,_,_,_,fun j => by rw [hx,he]; ring,hD⟩
  by_cases hr : r < 0
  · exact ⟨N,Or.inr (Or.inr (Or.inl ⟨by linarith [(div_lt_iff_of_neg hr).mp h1],hp.le⟩))⟩
  by_cases hs : s < 0
  · exact ⟨N,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith [(div_lt_iff_of_neg hs).mp h2],hp.le⟩))))⟩
  by_cases ht : t < 0
  · exact ⟨N,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by linarith [(div_lt_iff_of_neg ht).mp h3],hp.le⟩))))⟩
  have ar (h : r ≠ 0) : 0 ≤ u-(-N)*r := by
    have h' : -N ≤ u/r := by unfold N; linarith [neg_le_abs (u/r),abs_nonneg (v/s),abs_nonneg (w/t)]
    exact sub_nonneg.mpr ((le_div_iff₀ (lt_of_le_of_ne (le_of_not_gt hr) h.symm : 0 < r)).mp h')
  have bs (h : s ≠ 0) : 0 ≤ v-(-N)*s := by
    have h' : -N ≤ v/s := by unfold N; linarith [neg_le_abs (v/s),abs_nonneg (u/r),abs_nonneg (w/t)]
    exact sub_nonneg.mpr ((le_div_iff₀ (lt_of_le_of_ne (le_of_not_gt hs) h.symm : 0 < s)).mp h')
  have ct (h : t ≠ 0) : 0 ≤ w-(-N)*t := by
    have h' : -N ≤ w/t := by unfold N; linarith [neg_le_abs (w/t),abs_nonneg (u/r),abs_nonneg (v/s)]
    exact sub_nonneg.mpr ((le_div_iff₀ (lt_of_le_of_ne (le_of_not_gt ht) h.symm : 0 < t)).mp h')
  refine ⟨-N,?_⟩
  by_cases h : r = 0
  · have h' : s ≠ 0 := fun h' => hc (parallel_of_scale (r := t) (by simpa [h,h'] using he))
    have h'' : t ≠ 0 := fun h'' => hb (parallel_of_scale (r := s) (by simpa [h,h''] using he))
    exact .inr (.inr (.inr (.inl ⟨bs h',ct h''⟩)))
  by_cases h' : s = 0
  · have h'' : t ≠ 0 := fun h'' => ha (parallel_of_scale (r := r) (by simpa [h',h''] using he))
    exact .inr (.inl ⟨ar h,ct h''⟩)
  exact .inl ⟨ar h,bs h'⟩

end UniformCount.Columns
