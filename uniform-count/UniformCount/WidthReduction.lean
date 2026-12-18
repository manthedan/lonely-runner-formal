module

public import UniformCount.PlanarSlices
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An elementary alternative to the Euclidean normalization in Limits §7.
Minimize total coordinate width among lattice bases. The longer row
cannot be shortened by shearing along the shorter row. -/

@[expose] public section
namespace UniformCount.Width
open Finset

abbrev Chart := (ℤ × ℤ) ≃+ (ℤ × ℤ)

variable {I : Type} [Fintype I] {w : I → ℝ} {x y : I → ℤ}

def width (w : I → ℝ) (x : I → ℤ) : ℝ := ∑ i, w i * |(x i : ℝ)|

def shear (k : ℤ) : Chart where
  toFun p := (p.1, p.2-k*p.1)
  invFun p := (p.1, p.2+k*p.1)
  left_inv := by intro p; simp
  right_inv := by intro p; simp
  map_add' := by intros; ext <;> simp; ring

set_option maxHeartbeats 500000 in
theorem reduced (v : I → ℤ × ℤ) (hw : ∀ i, 0 < w i) :
    ∃ e : Chart, let x := fun i => (e (v i)).1
                 let y := fun i => (e (v i)).2
                 width w x ≤ width w y ∧
                 ∀ k : ℤ, width w y ≤ width w (fun i => y i - k*x i) := by
  classical
  let X (e : Chart) := fun i => (e (v i)).1
  let Y (e : Chart) := fun i => (e (v i)).2
  let cost (e : Chart) := width w (X e) + width w (Y e)
  let id' : Chart := AddEquiv.refl _
  let B (i) := ⌈cost id'/w i⌉
  let E := Fintype.piFinset fun i => Icc (-B i) (B i)
  have hp (z : I → ℤ) : 0 ≤ width w z :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (abs_nonneg _)
  have box (z : I → ℤ) (h : width w z ≤ cost id') : z ∈ E := by
    refine Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (abs_le.mp ?_)
    have hh : |(z i:ℝ)| ≤ B i := by
      apply le_trans _ (Int.le_ceil _)
      rw [le_div_iff₀ (hw i),mul_comm]
      exact (single_le_sum (f := fun i => w i * |(z i:ℝ)|)
        (fun i _ => mul_nonneg (hw i).le (abs_nonneg _)) (mem_univ i)).trans h
    exact_mod_cast hh
  let T := (E ×ˢ E).filter fun p => ∃ e : Chart, X e = p.1 ∧ Y e = p.2
  have mem (e) (h : cost e ≤ cost id') : (X e,Y e) ∈ T :=
    mem_filter.mpr ⟨mem_product.mpr ⟨box _ ((le_add_of_nonneg_right (hp _)).trans h),
      box _ ((le_add_of_nonneg_left (hp _)).trans h)⟩,e,rfl,rfl⟩
  obtain ⟨⟨u,z⟩,ht,hmin⟩ := exists_min_image T (fun p => width w p.1 + width w p.2)
    ⟨_,mem id' le_rfl⟩
  obtain ⟨e,rfl,rfl⟩ := (mem_filter.mp ht).2
  have low (g : Chart) : cost e ≤ cost g := by
    rcases le_total (cost g) (cost id') with h | h
    · exact hmin (X g,Y g) (mem _ h)
    exact (hmin (X id',Y id') (mem id' le_rfl)).trans h
  have best (g : Chart) (h : cost g = cost e) (k : ℤ) :
      width w (Y g) ≤ width w (fun i => Y g i - k*X g i) := by
    have hh := h.le.trans (low (g.trans (shear k)))
    exact le_of_add_le_add_left (show width w (X g)+width w (Y g) ≤
      width w (X g)+width w (fun i => Y g i-k*X g i) from hh)
  rcases le_total (width w (X e)) (width w (Y e)) with h | h
  · exact ⟨e,h,best e rfl⟩
  let g := e.trans AddEquiv.prodComm
  exact ⟨g,h,best g (add_comm (width w (Y e)) (width w (X e)))⟩

def dot (t : I → ℝ) (x : I → ℤ) := ∑ i, t i * x i

theorem dot_bound {t : I → ℝ} (ht : ∀ i, |t i| ≤ w i) (x : I → ℤ) :
    |dot t x| ≤ width w x := by
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ht i) (abs_nonneg _)

theorem support_point (hw : ∀ i, 0 < w i) (z : I → ℝ) :
    ∃ t : I → ℝ, (∀ i, |t i| ≤ w i) ∧ ∑ i, t i * z i = ∑ i, w i * |z i| := by
  refine ⟨fun i => if z i < 0 then -w i else w i,fun i => ?_,sum_congr rfl fun i _ => ?_⟩
  · dsimp only; split <;> simp [abs_of_pos (hw i)]
  dsimp only; split
  next h => rw [abs_of_neg h]; ring
  next h => rw [abs_of_nonneg (le_of_not_gt h)]

/-- The centered box has a long segment parallel to the second axis.
Take a support point in the first coordinate. Subtracting a multiple
of this point cancels the first component at cost at most a factor two. -/
theorem adjustment (hw : ∀ i, 0 < w i) (hx : 0 < width w x)
    (hxy : width w x ≤ width w y)
    (hs : ∀ k : ℤ, width w y ≤ width w (fun i => y i - k*x i)) :
    ∃ r : I → ℝ, (∀ i, |r i| ≤ 2*w i) ∧ dot r x = 0 ∧ width w y ≤ 2*dot r y := by
  obtain ⟨a,ha,he⟩ := support_point hw (fun i => (x i:ℝ))
  change dot a x = width w x at he
  let s := dot a y / width w x
  obtain ⟨b,hb,hb'⟩ := support_point hw (fun i => (y i:ℝ)-s*x i)
  let k := ⌊s+1/2⌋
  have hround : |s-k| ≤ 1/2 := by
    rw [abs_le]; unfold k
    constructor <;> linarith [Int.floor_le (s+1/2),Int.lt_floor_add_one (s+1/2)]
  have bound : width w y ≤ (∑ i, w i * |(y i:ℝ)-s*x i|) + 1/2*width w x := by
    apply (hs k).trans
    unfold width
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    push_cast
    rw [show (y i:ℝ)-k*x i = ((y i:ℝ)-s*x i) + (s-k)*x i by ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) (hw i).le).trans
    rw [mul_add,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hround
      (abs_nonneg (x i:ℝ))) (hw i).le]
  let q := dot b x / width w x
  have hq : |q| ≤ 1 := by
    unfold q; rw [abs_div,abs_of_pos hx,div_le_one hx]
    exact dot_bound hb x
  refine ⟨fun i => b i-q*a i,fun i => ?_,?_,?_⟩
  · apply (abs_sub ..).trans
    rw [abs_mul,two_mul]
    exact add_le_add (hb i) ((mul_le_of_le_one_left (abs_nonneg _) hq).trans (ha i))
  · simp only [dot,sub_mul,sum_sub_distrib,mul_assoc,← mul_sum]
    change dot b x - q * dot a x = 0
    unfold q; rw [he,div_mul_cancel₀ _ hx.ne',sub_self]
  have eq : dot (fun i => b i-q*a i) y = ∑ i, w i * |(y i:ℝ)-s*x i| := by
    rw [← hb']
    simp only [dot,sub_mul,mul_sub,sum_sub_distrib,mul_assoc,
      mul_left_comm (b _) s,← mul_sum]
    change dot b y - q*dot a y = dot b y - s*dot b x
    unfold q s; ring
  rw [eq]; linarith

end UniformCount.Width
