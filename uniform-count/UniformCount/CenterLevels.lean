module

public import UniformCount.CenterBox
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! A closed unit segment lifts every transverse level. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {v : I → Point} {w u : I → ℝ} {p q : Point} {a : Vec}
  {χ : Point →+ G} {A : Finset G}

def breadth (v : I → Point) (w : I → ℝ) (p : Point) :=
  ∑ i, w i * |(det p (v i):ℝ)|

def Holds (v : I → Point) (w : I → ℝ) (a : Vec) (χ : Point →+ G) (A : Finset G) :=
  ∀ x, Hit v w a x → χ x ∈ A

theorem side_bound (hw : ∀ i, 0 ≤ w i) (v : I → Point) (p : Point) :
    ∑ i, w i ≤ mass v w p + breadth v w p := by
  simp only [mass,line,sum_filter,breadth,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  next h => simp [h]
  next h =>
    rw [zero_add]
    exact le_mul_of_one_le_right (hw i) (by exact_mod_cast
      (show 1 ≤ |det p (v i)| from Int.add_one_le_iff.mpr (abs_pos.mpr h)))

theorem breadth_sub (v : I → Point) (w u : I → ℝ) (p : Point) :
    breadth v (w-u) p = breadth v w p - breadth v u p := by
  simp [breadth,sub_mul,sum_sub_distrib]

theorem breadth_part (v : I → Point) (w : I → ℝ) (p : Point) :
    breadth v (part v w p) p = 0 := by
  apply sum_eq_zero
  intro i _
  unfold part; split
  next h => simp [h]
  simp

theorem Frame.expand (h : Frame p q) (v : I → Point) (t : I → ℝ) :
    mix v t = (∑ i, t i*(det (v i) q:ℝ)) • real p + (∑ i, t i*(det p (v i):ℝ)) • real q := by
  rw [sum_smul,sum_smul,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  conv_lhs => rhs; rw [← h.coords (v i),map_add,real_mul,real_mul]
  rw [smul_add,smul_smul,smul_smul]

theorem Frame.transverse (h : Frame p q) (hw : ∀ i, 0 ≤ w i)
    {b : ℝ} (hb : 2*|b| ≤ breadth v w p) :
    ∃ x : ℝ, Box v w (x • real p + b • real q) := by
  let B := breadth v w p
  by_cases hz : B = 0
  · have he : b = 0 := abs_eq_zero.mp (le_antisymm (by change 2*|b| ≤ B at hb; linarith) (abs_nonneg _))
    exact ⟨0,by simpa [he] using Box.zero v hw⟩
  have hp : 0 < B := (sum_nonneg fun i _ => mul_nonneg (hw i) (abs_nonneg _)).lt_of_ne (Ne.symm hz)
  let t (i) := (if det p (v i) < 0 then -w i else w i) * b/B
  have fit (i) : 2*|t i| ≤ w i := by
    simp only [t,abs_div,abs_mul,abs_of_pos hp,← mul_div_assoc,div_le_iff₀ hp]
    change 2*|b| ≤ B at hb
    split <;> simp only [abs_neg,abs_of_nonneg (hw i)] <;>
      nlinarith [mul_le_mul_of_nonneg_left hb (hw i)]
  have ey : (∑ i, t i * (det p (v i):ℝ)) = b := by
    have eq (i) : t i*(det p (v i):ℝ) = b/B * (w i * |(det p (v i):ℝ)|) := by
      unfold t
      split
      next hi => rw [abs_of_neg (by exact_mod_cast hi : (det p (v i):ℝ) < 0)]; ring
      next hi => rw [abs_of_nonneg (by exact_mod_cast le_of_not_gt hi : (0:ℝ) ≤ det p (v i))]; ring
    simp_rw [eq,← mul_sum]
    exact div_mul_cancel₀ _ hz
  refine ⟨∑ i, t i*(det (v i) q:ℝ),t,fit,?_⟩
  rw [h.expand v t,ey]

theorem round (x : ℝ) : ∃ k : ℤ, 2*|(k:ℝ)-x| ≤ 1 := by
  refine ⟨⌊x+1/2⌋,?_⟩
  have h := Int.floor_le (x+1/2)
  have h' := Int.lt_floor_add_one (x+1/2)
  linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ : |(⌊x+1/2⌋:ℝ)-x| ≤ 1/2)]

theorem Frame.levels (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hm : 1 ≤ mass v w p) (a : Vec) :
    ∃ l : ℝ, ∀ j : ℤ, l ≤ j → (j:ℝ) ≤ l+breadth v w p →
      ∃ i : ℤ, Hit v w a (i • p + j • q) := by
  obtain ⟨s,t,rfl⟩ := h.solve a
  refine ⟨t-breadth v w p/2,fun j hj hj' => ?_⟩
  let u := w-part v w p
  have hu (i) : 0 ≤ u i := by simp only [u,part,Pi.sub_apply]; split <;> simp [hw]
  have width : breadth v u p = breadth v w p := by rw [breadth_sub,breadth_part,sub_zero]
  obtain ⟨r,hr⟩ := h.transverse hu (b := j-t) (by
    rw [width]
    linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ : |(j:ℝ)-t| ≤ breadth v w p/2)])
  obtain ⟨i,hi⟩ := round (s+r)
  have hs := hr.add (h.segment hw hn (hi.trans hm))
  rw [show u+part v w p = w from sub_add_cancel ..] at hs
  refine ⟨i,?_⟩
  unfold Hit
  rw [map_add,real_mul,real_mul]
  convert hs using 1
  module

theorem Frame.hit (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hm : 1 ≤ mass v w p) (hb : 1 ≤ breadth v w p) (a : Vec) : ∃ x, Hit v w a x := by
  obtain ⟨l,hl⟩ := h.levels hw hn hm a
  obtain ⟨i,hi⟩ := hl ⌈l⌉ (Int.le_ceil _) (by linarith [Int.ceil_lt_add_one l])
  exact ⟨_,hi⟩

theorem Frame.count [Finite G] (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hm : 1 ≤ mass v w p) (hz : χ p = 0) (ha : Holds v w a χ A) (h0 : 0 ∉ A) :
    breadth v w p ≤ (A.card:ℝ)+1 := by
  obtain ⟨l,hl⟩ := h.levels hw hn hm a
  by_contra! he
  have hh := interval_cosets (⊥ : AddSubgroup G) (χ q) A h0 (a := l) (b := l+breadth v w p)
    (m := A.card+1) (by push_cast; linarith) (by
      intro j hj hj' x hx
      obtain ⟨i,hi⟩ := hl j hj.le hj'.le
      have e := ha _ hi
      have : x = 0 := hx
      simpa only [map_add,map_zsmul,hz,this,smul_zero,zero_add,add_zero] using e)
  have hpos : 0 < Nat.card (⊥ : AddSubgroup G) := Nat.card_pos
  exact (Nat.lt_succ_self _).not_ge ((Nat.le_mul_of_pos_right _ hpos).trans hh)

end UniformCount.Center
