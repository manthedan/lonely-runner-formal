module

public import UniformCount.PlanarExclusion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Centered closed planar boxes. The centers are arbitrary, and weights
may be zero. This permits splitting off a segment without changing the
index type. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)
open Width (Chart)

abbrev Vec := ℝ × ℝ

def real : Point →+ Vec where
  toFun p := (p.1,p.2)
  map_zero' := by simp
  map_add' := by intros; simp

@[simp] theorem real_fst (p : Point) : (real p).1 = p.1 := rfl
@[simp] theorem real_snd (p : Point) : (real p).2 = p.2 := rfl

theorem real_mul (k : ℤ) (p : Point) : real (k • p) = (k:ℝ) • real p := by
  rw [map_zsmul,Int.cast_smul_eq_zsmul]

def det (p q : Point) := p.1*q.2-p.2*q.1

def Frame (p q : Point) := det p q = 1

theorem Frame.coords {p q} (h : Frame p q) (a : Point) :
    det a q • p + det p a • q = a := by
  unfold Frame det at h
  ext <;> simp [det] <;> nlinarith [congrArg (a.1 * ·) h,congrArg (a.2 * ·) h]

theorem Frame.solve {p q} (h : Frame p q) (a : Vec) :
    ∃ s t : ℝ, a = s • real p + t • real q := by
  have he : (p.1:ℝ)*q.2-p.2*q.1 = 1 := by unfold Frame det at h; exact_mod_cast h
  refine ⟨a.1*q.2-a.2*q.1,p.1*a.2-p.2*a.1,?_⟩
  ext <;> simp <;> nlinarith [congrArg (a.1 * ·) he,congrArg (a.2 * ·) he]

theorem frame_of_ne {v : Point} (h : v ≠ 0) :
    ∃ p q : Point, Frame p q ∧ ∃ d : ℤ, 0 < d ∧ v = d • p := by
  obtain ⟨x,y⟩ := v
  let d : ℤ := x.gcd y
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun e => by
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp e
    exact h rfl)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  refine ⟨(a,b),(-x.gcdB y,x.gcdA y),?_,d,hd,Prod.ext ha hb⟩
  change a*x.gcdA y-b*(-x.gcdB y) = 1
  apply mul_left_cancel₀ hd.ne'
  calc
    _ = x*x.gcdA y+y*x.gcdB y := by rw [mul_sub,← mul_assoc,← mul_assoc,← ha,← hb]; ring
    _ = d*1 := by rw [mul_one]; exact (Int.gcd_eq_gcd_ab x y).symm

theorem Frame.ne {p q} (h : Frame p q) : p ≠ 0 := by
  intro e; simp [Frame,det,e] at h

theorem Frame.flip {p q} (h : Frame p q) : Frame q (-p) := by
  simp only [Frame,det,Prod.fst_neg,Prod.snd_neg] at *
  linarith

variable {I : Type} [Fintype I] {v : I → Point} {w u r t : I → ℝ} {a : Vec} {p q : Point}

def mix (v : I → Point) (t : I → ℝ) := ∑ i, t i • real (v i)

def Box (v : I → Point) (w : I → ℝ) (a : Vec) :=
  ∃ t : I → ℝ, (∀ i, 2*|t i| ≤ w i) ∧ mix v t = a

def Hit (v : I → Point) (w : I → ℝ) (a : Vec) (p : Point) :=
  Box v w (real p-a)

theorem Box.zero (v : I → Point) (h : ∀ i, 0 ≤ w i) : Box v w 0 :=
  ⟨0,by simpa using h,by simp [mix]⟩

theorem Box.add {b : Vec} (ha : Box v w a) (hb : Box v u b) :
    Box v (w+u) (a+b) := by
  obtain ⟨x,hx,rfl⟩ := ha
  obtain ⟨y,hy,rfl⟩ := hb
  exact ⟨x+y,fun i => by simp only [Pi.add_apply]; linarith [abs_add_le (x i) (y i),hx i,hy i],
    by simp [mix,add_smul,sum_add_distrib]⟩

theorem Box.mono {b : Vec} (ha : Box v w b) (hu : ∀ i, w i ≤ u i) : Box v u b := by
  obtain ⟨x,hx,rfl⟩ := ha
  exact ⟨x,fun i => (hx i).trans (hu i),rfl⟩

theorem mix_scale (s : ℝ) (v : I → Point) (t : I → ℝ) :
    mix v (fun i => s*t i) = s • mix v t := by simp [mix,smul_sum,mul_smul]

theorem Box.scale (ha : Box v w a) {s : ℝ} (hs : |s| ≤ 1) : Box v w (s • a) := by
  obtain ⟨t,ht,rfl⟩ := ha
  exact ⟨_,fun i => by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (abs_nonneg _) hs) (by norm_num : (0:ℝ) ≤ 2)).trans (ht i),mix_scale s v t⟩

theorem Box.neg (ha : Box v w a) : Box v w (-a) := by
  simpa using ha.scale (s := -1) (by norm_num)

def line (v : I → Point) (p : Point) := univ.filter fun i => det p (v i) = 0

def mass (v : I → Point) (w : I → ℝ) (p : Point) := ∑ i ∈ line v p, w i

def part (v : I → Point) (w : I → ℝ) (p : Point) (i : I) :=
  if det p (v i) = 0 then w i else 0

theorem part_sum (v : I → Point) (w : I → ℝ) (p : Point) :
    ∑ i, part v w p i = mass v w p := by simp [mass,line,part,sum_filter]

theorem det_swap (p q : Point) : det p q = -det q p := by unfold det; ring

@[simp] theorem det_self (p : Point) : det p p = 0 := by unfold det; ring

@[simp] theorem det_mul (p q : Point) (k : ℤ) : det p (k • q) = k*det p q := by
  simp [det]; ring

theorem Frame.parallel (h : Frame p q) {x} (hx : det p x = 0) :
    x = det x q • p := by simpa [hx] using (h.coords x).symm

theorem Frame.same (h : Frame p q) {x} (hx : det p x = 0) (hn : x ≠ 0) :
    line v x = line v p := by
  have nz : det x q ≠ 0 := fun e => hn (by rw [h.parallel hx,e,zero_smul])
  ext i
  simp only [line,mem_filter,mem_univ,true_and]
  conv_lhs => rw [h.parallel hx,det_swap,det_mul]
  rw [neg_eq_zero,mul_eq_zero,or_iff_right nz,det_swap,neg_eq_zero]

theorem Frame.segment (h : Frame p q) (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    {s : ℝ} (hs : 2*|s| ≤ mass v w p) :
    Box v (part v w p) (s • real p) := by
  by_cases hz : mass v w p = 0
  · have he : s = 0 := abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
    rw [he,zero_smul]
    exact Box.zero _ fun i => by unfold part; split; exact hw _; exact le_rfl
  let b i := part v w p i * s / mass v w p
  let t i := b i / (det (v i) q:ℝ)
  have hm : 0 < mass v w p := (sum_nonneg fun i _ => hw i).lt_of_ne (Ne.symm hz)
  have nz (i) (hi : det p (v i) = 0) : det (v i) q ≠ 0 :=
    fun e => hn i (by rw [h.parallel hi,e,zero_smul])
  have eq i : t i • real (v i) = b i • real p := by
    by_cases hi : det p (v i) = 0
    · conv_lhs => rhs; rw [h.parallel hi,real_mul]
      rw [smul_smul,show t i * _ = b i from div_mul_cancel₀ _ (by exact_mod_cast nz i hi)]
    simp [t,b,part,hi]
  refine ⟨t,fun i => ?_,?_⟩
  · by_cases hi : det p (v i) = 0
    · have hd : (1:ℝ) ≤ |(det (v i) q:ℝ)| := by
        exact_mod_cast (show 1 ≤ |det (v i) q| from Int.add_one_le_iff.mpr (abs_pos.mpr (nz i hi)))
      have hb : 2*|b i| ≤ w i := by
        simp only [b,part,hi,ite_true,abs_div,abs_mul,abs_of_nonneg (hw i),abs_of_pos hm]
        rw [← mul_div_assoc,div_le_iff₀ hm]
        nlinarith [mul_le_mul_of_nonneg_left hs (hw i)]
      simp only [part,hi,ite_true,t,abs_div]
      exact (mul_le_mul_of_nonneg_left (div_le_self (abs_nonneg _) hd) (by norm_num : (0:ℝ) ≤ 2)).trans hb
    simp [t,b,part,hi]
  simp only [mix,eq,← sum_smul,b,← sum_div,← sum_mul,part_sum]
  rw [mul_comm, mul_div_cancel_right₀ _ hz]

end UniformCount.Center
