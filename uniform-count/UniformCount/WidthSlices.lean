module

public import UniformCount.WidthReduction
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A large reduced width gives uniformly long slices in a slightly
larger box. Cap the number of steps by the size of the allowed set,
even when the order of the horizontal color is arbitrarily large. -/

public section
namespace UniformCount.Width
open Finset

variable {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
  {w : I → ℝ} {x y : I → ℤ} {σ : ℝ}

omit [Finite G] in
theorem run_bound (c d : G) (A : Finset G) {l r : ℝ} (h : l+(A.card:ℝ)+1 < r)
    (ha : ∀ i : ℤ, l < i → i < r → i • c + d ∈ A) : addOrderOf c ≤ A.card := by
  by_contra! hlt
  let k := ⌊l⌋+1
  let f (i : ℕ) := k • c + i • c + d
  have hsub : Set.MapsTo f (↑(range (A.card+1))) A := by
    intro i hi
    have hi' : i ≤ A.card := Nat.le_of_lt_succ (mem_range.mp hi)
    unfold f
    rw [← natCast_zsmul,← add_smul]
    apply ha
    · unfold k; push_cast; linarith [Int.lt_floor_add_one l,Nat.cast_nonneg (α := ℝ) i]
    unfold k; push_cast; linarith [Int.floor_le l,Nat.cast_le (α := ℝ) |>.mpr hi']
  have hinj : Set.InjOn f (↑(range (A.card+1))) := by
    intro i hi j hj he
    have eq : i • c = j • c := add_left_cancel (add_right_cancel he)
    exact (nsmul_eq_nsmul_iff_modEq.mp eq).eq_of_lt_of_lt
      ((mem_range.mp hi).trans_le hlt) ((mem_range.mp hj).trans_le hlt)
  have := card_le_card_of_injOn f hsub hinj
  rw [card_range] at this; omega

theorem levels (hw : ∀ i, 0 < w i) (hs : σ < 1/2)
    (hx : 0 < width w x) :
    ∃ l r : ℝ, r-l = (1-2*σ)*width w x ∧
      ∀ z : ℝ, l < z → z < r →
        ∃ t : I → ℝ, (∀ i, σ*w i ≤ t i ∧ t i ≤ (1-σ)*w i) ∧ dot t x = z := by
  obtain ⟨a,ha,he⟩ := support_point hw (fun i => (x i:ℝ))
  change dot a x = width w x at he
  let b := dot w x / 2
  let e := 1/2-σ
  have ep : 0 < e := by unfold e; linarith
  refine ⟨b-e*width w x,b+e*width w x,by unfold e; ring,?_⟩
  intro z hl hr
  let u := (z-b)/width w x
  have hu : |u| ≤ e := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ hx).mpr (by linarith),(div_le_iff₀ hx).mpr (by linarith)⟩
  refine ⟨fun i => (1/2)*w i+u*a i,fun i => ?_,?_⟩
  · have hi : |u*a i| ≤ e*w i := by
      rw [abs_mul]; exact mul_le_mul hu (ha i) (abs_nonneg _) ep.le
    rw [abs_le] at hi; unfold e at hi
    constructor <;> linarith
  simp only [dot,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  change 1/2*dot w x+u*dot a x = z
  unfold u; rw [he,div_mul_cancel₀ _ hx.ne']; unfold b; ring

theorem long_slices (hσ : 0 < σ)
    (t : I → ℝ) (ht : ∀ i, σ*w i ≤ t i ∧ t i ≤ (1-σ)*w i)
    (a : I → ℝ) (ha : ∀ i, |a i| ≤ 2*w i) (hx : dot a x = 0) (hy : 0 < dot a y) :
    ∃ l r : ℝ, r-l = σ/2*dot a y ∧ ∀ z : ℝ, l < z → z < r →
      ∃ u : I → ℝ, (∀ i, σ/2*w i ≤ u i ∧ u i ≤ (1-σ/2)*w i) ∧
        dot u x = dot t x ∧ dot u y = z := by
  refine ⟨dot t y-σ/4*dot a y,dot t y+σ/4*dot a y,by ring,?_⟩
  intro z hl hr
  let b := (z-dot t y)/dot a y
  have hb : |b| ≤ σ/4 := by
    rw [abs_le]
    exact ⟨(le_div_iff₀ hy).mpr (by linarith),(div_le_iff₀ hy).mpr (by linarith)⟩
  have eq (v : I → ℤ) : dot (fun i => t i+b*a i) v = dot t v + b*dot a v := by
    simp only [dot,add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  refine ⟨fun i => t i+b*a i,fun i => ?_,by rw [eq,hx,mul_zero,add_zero],?_⟩
  · have hi : |b*a i| ≤ σ/4*(2*w i) := by
      rw [abs_mul]; exact mul_le_mul hb (ha i) (abs_nonneg _) (by positivity)
    rw [abs_le] at hi
    constructor <;> linarith [(ht i).1,(ht i).2]
  rw [eq]; unfold b; rw [div_mul_cancel₀ _ hy.ne']; ring

theorem narrow (hw : ∀ i, 0 < w i) (hσ : 0 < σ) (hs : σ < 1/2)
    (hxy : width w x ≤ width w y)
    (hred : ∀ k : ℤ, width w y ≤ width w (fun i => y i - k*x i))
    (c d : G) (A : Finset G) (h0 : 0 ∉ A) (m : ℕ)
    (hm : (m:ℝ) < (1-2*σ)*width w x) (hA : A.card < m*addOrderOf c)
    (ha : ∀ t : I → ℝ, (∀ i, σ/2*w i ≤ t i ∧ t i ≤ (1-σ/2)*w i) →
      ∀ i j : ℤ, dot t y = i → dot t x = j → i • c + j • d ∈ A) :
    σ * width w y ≤ 4*(A.card+1:ℝ) := by
  by_contra! hbad
  have hx : 0 < width w x := pos_of_mul_pos_right
    (lt_of_le_of_lt (Nat.cast_nonneg _) hm) (by linarith)
  obtain ⟨a,hb,hx',hy⟩ := adjustment hw hx hxy hred
  obtain ⟨l,r,he,ht⟩ := levels hw hs hx
  have hl : l+m < r := by linarith
  refine hA.not_ge (planar_slices c d A h0 hl ?_)
  intro j hj hj'
  obtain ⟨t,ht',htx⟩ := ht j hj hj'
  have hpos : 0 < dot a y := by linarith
  obtain ⟨u,v,hwid,hits⟩ := long_slices hσ t ht' a hb hx' hpos
  have hwide : u+(A.card:ℝ)+1 < v := by
    linarith [mul_le_mul_of_nonneg_left hy hσ.le]
  have hit (i : ℤ) (hi : u < i) (hi' : (i:ℝ) < v) : i • c+j • d ∈ A := by
    obtain ⟨s,hs,hx,hy⟩ := hits i hi hi'
    exact ha s hs i j hy (hx.trans htx)
  have hc := run_bound c (j • d) A hwide hit
  exact ⟨u,v,by linarith [Nat.cast_le (α := ℝ) |>.mpr hc],hit⟩

end UniformCount.Width
