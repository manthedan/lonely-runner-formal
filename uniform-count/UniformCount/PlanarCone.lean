module

public import UniformCount.PlanarCheap
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An elementary face test. Straighten a nonzero vector with Bézout.
A positive representation without upper bounds can be mixed into the
original box. This also works at a nontrivial representation of zero. -/

public section
namespace UniformCount.Planar
open Finset Width Columns

theorem straighten (p : Point) (hp : p ≠ 0) :
    ∃ e : Chart, 0 < (e p).1 ∧ (e p).2 = 0 := by
  obtain ⟨x,y⟩ := p
  let d : ℤ := x.gcd y
  have hd : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h => by
    obtain ⟨rfl,rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact hp rfl)
  obtain ⟨a,ha⟩ := Int.gcd_dvd_left x y
  obtain ⟨b,hb⟩ := Int.gcd_dvd_right x y
  let u := x.gcdA y
  let v := x.gcdB y
  have he : a*u+b*v = 1 := by
    apply mul_left_cancel₀ hd.ne'
    rw [mul_one,mul_add,← mul_assoc,← mul_assoc,← ha,← hb,mul_comm x,mul_comm y]
    exact (by simpa [u,v,d,mul_comm] using (Int.gcd_eq_gcd_ab x y).symm)
  let e : Chart := {
    toFun := fun p => (p.1*u+p.2*v,p.2*a-p.1*b)
    invFun := fun p => (p.1*a-p.2*v,p.1*b+p.2*u)
    left_inv := by
      intro p; ext <;> dsimp <;> nlinarith [congrArg (p.1 * ·) he,congrArg (p.2 * ·) he]
    right_inv := by
      intro p; ext <;> dsimp <;> nlinarith [congrArg (p.1 * ·) he,congrArg (p.2 * ·) he]
    map_add' := by intros; ext <;> simp; all_goals ring }
  refine ⟨e,show 0 < x*u+y*v by rw [← Int.gcd_eq_gcd_ab]; exact hd,?_⟩
  change y*a-x*b = 0
  calc
    _ = (d*b)*a - (d*a)*b := by rw [← hb,← ha]
    _ = 0 := by ring

variable {I : Type} [Fintype I] {w t : I → ℝ} {x y : I → ℤ} {p : Point}

theorem mix_open (ht : Fits w t) (he : Site x y t p)
    (u : I → ℝ) (hu : ∀ i, 0 < u i) (hs : Site x y u p) : Open w x y p := by
  obtain ⟨s,h,_,he'⟩ := mix_counts ht (fun i => (hu i).le) one_pos
  exact ⟨s,fun i => ⟨lt_of_le_of_ne (h i).1 (fun e => (hu i).ne' ((h i).2.2 e.symm).1),
    (h i).2.1⟩,(he' x (he.1.trans hs.1.symm)).trans he.1,
    (he' y (he.2.trans hs.2.symm)).trans he.2⟩

theorem dot_shift (a b : I → ℝ) (c : ℝ) (v : I → ℤ) :
    dot (fun i => a i+c*b i) v = dot a v + c*dot b v := by
  simp only [dot,add_mul,mul_assoc,sum_add_distrib,← mul_sum]

theorem dot_unit (i : I) (v : I → ℤ) [DecidableEq I] :
    dot (fun k => if k = i then 1 else 0) v = v i := by simp [dot,ite_mul]

theorem positive_height (hy : ∃ i, 0 < y i) {h : ℝ} (hh : 0 < h ∨ ∃ i, y i < 0) :
    ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ dot u y = h := by
  classical
  obtain ⟨j,hj⟩ := hy
  have adjust (a : I → ℝ) (ha : ∀ i, 0 < a i) (i : I)
      (hi : 0 < (y i:ℝ) ∧ dot a y < h ∨ (y i:ℝ) < 0 ∧ h < dot a y) :
      ∃ u : I → ℝ, (∀ i, 0 < u i) ∧ dot u y = h := by
    let b (k) : ℝ := if k = i then 1 else 0
    let c := (h - dot a y) / y i
    have hc : 0 < c := by
      rcases hi with h|h
      · exact div_pos (sub_pos.mpr h.2) h.1
      exact div_pos_of_neg_of_neg (sub_neg.mpr h.2) h.1
    refine ⟨fun k => a k + c*b k,fun k => add_pos_of_pos_of_nonneg (ha k)
      (mul_nonneg hc.le (by unfold b; split <;> norm_num)),?_⟩
    rw [dot_shift,dot_unit,show c*(y i:ℝ) = h-dot a y from
      div_mul_cancel₀ _ (by rcases hi with h|h; exact h.1.ne'; exact h.1.ne),add_sub_cancel]
  let a (_ : I) := (1:ℝ)
  rcases lt_trichotomy (dot a y) h with h'|h'|h'
  · exact adjust a (fun _ => one_pos) j (.inl ⟨by exact_mod_cast hj,h'⟩)
  · exact ⟨a,fun _ => one_pos,h'⟩
  rcases hh with hh|⟨i,hi⟩
  · have hp := hh.trans h'
    refine ⟨fun i => h / dot a y * a i,fun _ => mul_pos (div_pos hh hp) one_pos,?_⟩
    simp only [dot,mul_assoc,← mul_sum]; exact div_mul_cancel₀ _ hp.ne'
  exact adjust a (fun _ => one_pos) i (.inr ⟨by exact_mod_cast hi,h'⟩)

theorem half_open (ht : Fits w t) (he : Site x y t p)
    (hy : ∃ i, 0 < y i) (hh : 0 < p.2 ∨ ∃ i, y i < 0)
    (hp : ∃ i, y i = 0 ∧ 0 < x i)
    (hn : ∃ i, y i = 0 ∧ x i < 0) : Open w x y p := by
  classical
  obtain ⟨u,hu,hs⟩ := positive_height hy (h := p.2) (by exact_mod_cast hh)
  have adj (i : I) (hi : y i = 0) (hx : (x i:ℝ) ≠ 0)
      (hc : 0 ≤ ((p.1:ℝ)-dot u x) / x i) : Open w x y p := by
    let b (k) : ℝ := if k = i then 1 else 0
    apply mix_open ht he (fun k => u k + ((p.1:ℝ)-dot u x) / x i * b k)
      (fun k => add_pos_of_pos_of_nonneg (hu _) (mul_nonneg hc (by unfold b; split <;> norm_num)))
    constructor <;> rw [dot_shift,dot_unit]
    · rw [div_mul_cancel₀ _ hx,add_sub_cancel]
    simp [hi,hs]
  rcases le_total (dot u x) (p.1:ℝ) with h|h
  · obtain ⟨i,hi,hx⟩ := hp
    have h' : 0 < (x i:ℝ) := by exact_mod_cast hx
    exact adj i hi h'.ne' (div_nonneg (sub_nonneg.mpr h) h'.le)
  obtain ⟨i,hi,hx⟩ := hn
  have h' : (x i:ℝ) < 0 := by exact_mod_cast hx
  exact adj i hi h'.ne (div_nonneg_of_nonpos (sub_nonpos.mpr h) h'.le)

theorem opposite_open (ht : Fits w t) (he : Site x y t p) (hp : 0 < p.1)
    (hz : p.2 = 0) (hy : ∃ i, 0 < y i) (hy' : ∃ i, y i < 0) : Open w x y p := by
  obtain ⟨u,hu,hs⟩ := positive_height hy (h := 0) (.inr hy')
  have hx : 0 < dot t x := he.1.symm ▸ (show (0:ℝ) < p.1 by exact_mod_cast hp)
  have ht' : dot t y = 0 := by rw [he.2,hz,Int.cast_zero]
  let c := |dot u x| / dot t x + 1
  have hc : 0 ≤ c := by unfold c; positivity
  let v i := u i + c*t i
  have hv : 0 < dot v x := by
    unfold v; rw [dot_shift]; unfold c; rw [add_mul,div_mul_cancel₀ _ hx.ne']
    linarith [neg_le_abs (dot u x)]
  apply mix_open ht he (fun i => dot t x / dot v x * v i) (fun i =>
    mul_pos (div_pos hx hv) (add_pos_of_pos_of_nonneg (hu i) (mul_nonneg hc (ht i).1)))
  constructor <;> simp only [dot,mul_assoc,← mul_sum]
  · exact (div_mul_cancel₀ _ hv.ne').trans he.1
  change dot t x / dot v x * dot v y = _
  unfold v; rw [dot_shift u t c y,hs,ht',hz]; simp

theorem zero_open (ht : Fits w t) (he : Site x y t 0)
    (hy : ∃ i, 0 < y i) (hn : ∃ i, y i < 0)
    (i : I) (hi : 0 < t i) (hx : 0 < x i) (hz : y i = 0) : Open w x y 0 := by
  classical
  obtain ⟨u,hu,hs⟩ := positive_height hy (h := 0) (.inr hn)
  let c := -dot u x / (x i:ℝ)
  let d := |c| / t i
  have hd : 0 ≤ d := div_nonneg (abs_nonneg _) hi.le
  let b (k) : ℝ := if k = i then 1 else 0
  apply mix_open ht he (fun k => (u k+d*t k)+c*b k)
  · intro k
    by_cases h : k = i
    · subst k; simp only [b,ite_true,mul_one,d,div_mul_cancel₀ _ hi.ne']
      linarith [neg_le_abs c,hu i]
    simp only [b,h,ite_false,mul_zero,add_zero]
    exact add_pos_of_pos_of_nonneg (hu _) (mul_nonneg hd (ht _).1)
  have hc : c*(x i:ℝ) = -dot u x := div_mul_cancel₀ _ (by exact_mod_cast hx.ne')
  constructor <;> rw [dot_shift,dot_shift,dot_unit] <;> simp [he.1,he.2,hc,hs,hz]

theorem transverse_open {b : I → ℝ} (ht : Fits w t) (hb : Fits (w-t) b)
    (he : Site x y t (1,0)) (hs : Site x y b p) (hp : 0 < p.2) :
    Open w x y (p+(1,0)) := by
  have hn : Fits w (b+t) := fun i => ⟨add_nonneg (hb i).1 (ht i).1,
    lt_sub_iff_add_lt.mp (hb i).2⟩
  have hs' : Site x y (b+t) (p+(1,0)) := by
    constructor <;> simp only [dot,Pi.add_apply,add_mul,sum_add_distrib,Prod.fst_add,
      Prod.snd_add,Int.cast_add] <;> first | exact congrArg₂ (· + ·) hs.1 he.1 | exact congrArg₂ (· + ·) hs.2 he.2
  have hpy : 0 < dot b y := hs.2.symm ▸ (show (0:ℝ) < p.2 by exact_mod_cast hp)
  let a (_ : I) := (1:ℝ)
  let r := -dot a y / dot b y
  let s := -(dot a x + r * dot b x)
  let u i := (a i+r*b i)+s*t i
  have hz (v : I → ℤ) (hv : v = x ∨ v = y) : dot u v = 0 := by
    unfold u; rw [dot_shift,dot_shift]
    rcases hv with rfl|rfl
    · rw [he.1]; simp [s]
    rw [he.2]; simp [r,div_mul_cancel₀ _ hpy.ne']
  let k := 1 + |r| + |s|
  have hk : 0 < k := by unfold k; positivity
  apply mix_open hn hs' (fun i => (b+t) i+(1/k)*u i)
  · intro i
    rw [one_div,inv_mul_eq_div,add_div' _ _ _ hk.ne',div_pos_iff_of_pos_right hk]
    change 0 < (b i+t i)*k + ((1+r*b i)+s*t i)
    have hr : 0 ≤ k+r := by unfold k; linarith [neg_le_abs r,abs_nonneg s]
    have hs : 0 ≤ k+s := by unfold k; linarith [neg_le_abs s,abs_nonneg r]
    nlinarith [mul_nonneg (hb i).1 hr,mul_nonneg (ht i).1 hs]
  constructor <;> rw [dot_shift,hz _ (by simp),mul_zero,add_zero]
  · exact hs'.1
  exact hs'.2

end UniformCount.Planar
