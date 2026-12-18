module

public import UniformCount.PlanarRay
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! In a half-plane with both reaches above one, every off-axis
representation at height one costs at most one. It must stay within
one fixed gap (k,k+1), even after spending the unused cost horizontally.
This replaces the translated counting step for the residual model. -/

@[expose] public section
namespace UniformCount.Planar
open Finset Width

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {m h : ℕ} {δ : ℝ} {w s t : I → ℝ} {x y : I → ℤ} {χ : Point →+ G} {C : Finset G}

def Layer (w : I → ℝ) (y : I → ℤ) (t : I → ℝ) :=
  Fits w t ∧ (∀ i, y i = 0 → t i = 0) ∧ dot t y = 1

theorem interpolate (hs : Layer w y s) (ht : Layer w y t) {u : ℝ} (hl : dot s x ≤ u)
    (hr : u ≤ dot t x) : ∃ a, Layer w y a ∧ dot a x = u := by
  rcases hl.eq_or_lt with he|he
  · exact ⟨s,hs,he⟩
  let r := (u-dot s x)/(dot t x-dot s x)
  have hp := sub_pos.mpr (he.trans_le hr)
  have h1 : 0 < r := div_pos (sub_pos.mpr he) hp
  have h2 : r ≤ 1 := (div_le_one hp).mpr (by linarith)
  let a i := (1-r)*s i+r*t i
  have eq (v) : dot a v = (1-r)*dot s v+r*dot t v := by
    simp only [dot,a,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  refine ⟨a,⟨fun i => ?_,fun i hi => by simp [a,hs.2.1 _ hi,ht.2.1 _ hi],
    by rw [eq,hs.2.2,ht.2.2]; ring⟩,?_⟩
  · unfold a
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h2) (hs.1 i).1) (mul_nonneg h1.le (ht.1 i).1)
    nlinarith [mul_le_mul_of_nonneg_left (hs.1 i).2.le (sub_nonneg.mpr h2),
      mul_lt_mul_of_pos_left (ht.1 i).2 h1]
  rw [eq]; linarith [show r * (dot t x-dot s x) = u-dot s x from div_mul_cancel₀ _ hp.ne']

theorem adjust_right (hw : ∀ i, 0 < w i) (hn : ∀ i, 0 ≤ y i) (hu : 1 < U w x y) (ht : Layer w y t)
    {z : ℤ} (hl : dot t x ≤ z) (hr : (z:ℝ)-dot t x ≤ 1-∑ i, t i) :
    ∃ a, Cheap w x y a (z,1) := by
  classical
  let d := (z:ℝ)-dot t x
  have hd : 0 ≤ d := sub_nonneg.mpr hl
  have hd' : d ≤ 1 := hr.trans (sub_le_self _ (sum_nonneg fun i _ => (ht.1 i).1))
  obtain ⟨b,hb,hc,hx,hy⟩ := unit_step hw hu
  have b0 (i) (hi : y i ≠ 0) : b i = 0 := by
    -- Choose a step supported on the axis.
    by_contra he
    exact hi (height_zero (fun j => (hb j).1) hn (by simpa using hy) i he)
  refine ⟨fun i => t i+d*b i,fun i => ?_,?_,?_,?_⟩
  · by_cases hi : y i = 0
    · dsimp only; rw [ht.2.1 _ hi,zero_add]
      exact ⟨mul_nonneg hd (hb i).1,(mul_le_of_le_one_left (hb i).1 hd').trans_lt (hb i).2⟩
    simpa [b0 _ hi] using ht.1 i
  · rw [sum_add_distrib,← mul_sum]
    change d ≤ _ at hr
    linarith [mul_le_of_le_one_right hd hc]
  · rw [dot_shift,hx]; simp [d]
  rw [dot_shift,hy,ht.2.2]; simp

theorem Board.gap_at_one (H : Board m h δ w x y χ C) (hy : ∀ i, 0 ≤ y i)
    (hu : 1 < U w x y) (hv : 1 < V w x y) (hs : Layer w y s) :
    ∃ k : ℤ, ∀ t, Layer w y t →
      (k:ℝ)+1-(∑ i, t i) < dot t x ∧ dot t x < k+(∑ i, t i) := by
  have cheap (a : I → ℝ) (z : ℤ) (ha : Cheap w x y a (z,1)) : False :=
    H.cost a _ ha (half_open ha.1 ha.2.2 (H.has_above hy) (.inl one_pos)
      (has_pos (one_pos.trans hu)) (has_neg (one_pos.trans hv)))
  have cost (a) (ha : Layer w y a) : ∑ i, a i ≤ 1 := by
    rw [← ha.2.2]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : y i = 0
    · simp [ha.2.1 _ hi]
    exact le_mul_of_one_le_right (ha.1 i).1 (by exact_mod_cast
      (show 1 ≤ y i by have := hy i; omega))
  have right (a) (ha : Layer w y a) (z : ℤ) (hl : dot a x ≤ z) :
      1-(∑ i, a i) < (z:ℝ)-dot a x := by
    by_contra! hr
    obtain ⟨u,hh⟩ := adjust_right H.hw hy hu ha hl hr
    exact cheap u z hh
  have left (a) (ha : Layer w y a) (z : ℤ) (hl : (z:ℝ) ≤ dot a x) :
      1-(∑ i, a i) < dot a x-z := by
    by_contra! hr
    let v i := -x i
    have ev (u) : dot u v = -dot u x := by simp [dot,v,sum_neg_distrib]
    have hv' : 1 < U w v y := by simpa [U,V,pos,neg,v] using hv
    obtain ⟨u,hf,hc,hx,hy'⟩ := adjust_right H.hw hy hv' ha (z := -z)
      (by rw [ev,Int.cast_neg]; linarith) (by rw [ev,Int.cast_neg]; linarith)
    rw [ev] at hx
    exact cheap u z ⟨hf,hc,by simpa using hx,hy'⟩
  let k := ⌊dot s x⌋
  have lo : (k:ℝ) ≤ dot s x := Int.floor_le _
  have hi : dot s x ≤ ((k+1:ℤ):ℝ) := by push_cast; exact (Int.lt_floor_add_one _).le
  refine ⟨k,fun a ha => ?_⟩
  have avoid (z : ℤ) (u) (hu : Layer w y u) (he : dot u x = z) : False := by
    linarith [right u hu z he.le,cost u hu]
  have h1 : (k:ℝ) < dot a x := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := interpolate ha hs h lo
    exact avoid k u hu he
  have h2 : dot a x < ((k+1:ℤ):ℝ) := by
    by_contra! h
    obtain ⟨u,hu,he⟩ := interpolate hs ha hi h
    exact avoid _ u hu he
  have hh := right a ha _ h2.le
  push_cast at hh
  constructor <;> linarith [left a ha k h1.le]

end UniformCount.Planar
