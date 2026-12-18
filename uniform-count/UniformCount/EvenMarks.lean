module

public import UniformCount.ShortOrder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The preimage of the even marks has at most four columns outside
it. Doubling those columns preserves the box and leaves weight above
four. The smaller selection theorem forces at least two even marks. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {a b : Point} {u : Seven} {q : ℕ} {χ : XYZ →+ ZMod q} {A : Finset (ZMod q)}

def bit (x : ZMod 2) : ℤ := if x = 0 then 0 else 1

theorem four_bits : ∀ e f g h j : ZMod 2, (h = 0 → j = 0 → e = 0 ∧ f = 0) →
    bit e+bit f+bit (e+f)+bit g+bit (g+h)+bit (g+j)+bit (g+(h+j)) ≤ 4 := by decide

theorem odd_bound (h : Center.Frame a b) (r : XYZ →+ ZMod 2) :
    ∑ i, bit (r (columns a b i)) ≤ 4 := by
  let f := side r
  have low (ha : f a = 0) (hb : f b = 0) (x) : f x = 0 := by
    rw [← h.coords x,map_add,map_zsmul,map_zsmul,ha,hb,smul_zero,smul_zero,add_zero]
  have hh := four_bits (f (1,0)) (f (0,1)) (r (level 1 0)) (f a) (f b)
    (fun ha hb => ⟨low ha hb _,low ha hb _⟩)
  have e : r (level 0 (1,1)) = f (1,0)+f (0,1) :=
    show f ((1,0)+(0,1)) = f (1,0)+f (0,1) from map_add ..
  have eq x : r (level 1 x) = r (level 1 0)+f x := by rw [level_mark r 1 x,one_smul]
  simp [Fin.sum_univ_succ,columns]
  rw [e,eq a,eq b,eq (a+b),map_add]
  simpa only [add_assoc] using! hh

theorem Normal.even (H : Normal a b u χ A) (r : ZMod q →+ ZMod 2) :
    1 < (A.filter (fun x => r x = 0)).card := by
  classical
  let v := columns a b
  let h := r.comp χ
  let k i := 1+bit (h (v i))
  let V i := k i • v i
  let w i := u i/(k i:ℝ)
  have pos i : 0 < (k i:ℝ) := by unfold k bit; split <;> norm_num
  have low i : u i-(bit (h (v i)):ℝ)/2 ≤ w i := by
    simp only [w,k,bit]
    split <;> push_cast <;> linarith [(H.hw i).2]
  have hm : 4 < ∑ i, w i := by
    have le := sum_le_sum (s := univ) fun i _ => low i
    rw [sum_sub_distrib,← sum_div,← Int.cast_sum] at le
    have hh : (∑ i, bit (h (v i)):ℤ) ≤ 4 := odd_bound H.frame h
    have hh' : ((∑ i, bit (h (v i)):ℤ):ℝ) ≤ 4 := by exact_mod_cast hh
    linarith [H.mass]
  have ev i : r (χ (V i)) = 0 := by
    change h (k i • v i) = 0
    rw [map_zsmul]; unfold k bit; split
    next e => rw [e,smul_zero]
    exact (show ∀ x : ZMod 2, ((1:ℤ)+1) • x = 0 by decide) _
  let B := A.filter fun x => r x = 0
  by_contra! hc
  change B.card ≤ 1 at hc
  apply H.small (Fin 7) V w (fun i => div_pos (H.hw i).1 (pos i)) q H.hq (χ ∘ V) B
    (by rw [H.card]; omega) (fun h => H.avoid (mem_filter.mp h).1)
    (by have : (B.card:ℝ) ≤ 1 := by exact_mod_cast hc
        linarith)
  intro t z ht
  refine mem_filter.mpr ⟨?_,?_⟩
  · let x i := (k i:ℝ)*t i
    have eq : eval V z = eval v (fun i => z i*k i) := by
      change ∑ i, z i • k i • v i = ∑ i, (z i*k i) • v i
      simp only [mul_smul]
    rw [← eval_map,eq,eval_map]
    apply H.hit
    have nn i : 0 ≤ x i := mul_nonneg (pos i).le (ht.1 i).1
    refine ⟨x,fun i => ⟨nn i,fun h => ?_⟩,?_,nn,fun l => ?_⟩
    · have lt : t i < u i/(k i:ℝ) := (ht.1 i).2.1 (by intro e; exact h (by simp [x,e]))
      rw [lt_div_iff₀ (pos i),mul_comm] at lt; exact lt
    · obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht.2.1.ne'
      exact (mul_pos (pos i) ((ht.1 i).1.lt_of_ne (Ne.symm hi))).trans_le
        (single_le_sum (f := x) (fun i _ => nn i) (mem_univ i))
    rw [← eq,← ht.2.2]
    apply sum_congr rfl
    intro i _
    change (k i:ℝ)*t i*v i l = t i*((k i • v i) l:ℝ)
    rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul]; ring
  change r (∑ i, z i • χ (V i)) = 0
  simp only [map_sum,map_zsmul,ev,smul_zero,sum_const_zero]

end UniformCount.Columns
