module

public import UniformCount.AxisParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Lift a lattice point by varying the coefficient of the reserved
axis. Either endpoint convention is possible. The positive convention
will be used for the transverse kernel lines. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {t u w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {p r : Point}

theorem line_point {v : I → Point} (h : Center.Frame p r) (hw : ∀ i, 0 ≤ w i)
    (hv : ∀ i, w i ≠ 0 → Center.det p (v i) = 0 ∧ v i ≠ 0)
    (hm : 1 < ∑ i, w i) :
    ∃ t, Center.Open w t ∧ ∃ n : ℤ, Center.mix v t = Center.real (n • p) := by
  let d i := Center.det (v i) r
  let a := ∑ i, w i/2*(d i:ℝ)
  obtain ⟨n,hn⟩ := Center.round a
  let b := ((n:ℝ)-a)/(∑ i, w i)
  have hb : |b| < 1/2 := by
    have hp : 0 < ∑ i, w i := by linarith
    rw [show b = _ from rfl,abs_div,abs_of_pos hp,div_lt_iff₀ hp]; linarith
  let t i := w i/2 + w i*b/d i
  have nz (i) (hi : w i ≠ 0) : d i ≠ 0 :=
    fun e => (hv i hi).2 (by rw [h.parallel (hv i hi).1,show Center.det _ _ = 0 from e,zero_smul])
  have ht i (hi : w i ≠ 0) : |w i*b/d i| < w i/2 := by
    have hd : (1:ℝ) ≤ |(d i:ℝ)| := by
      exact_mod_cast (show 1 ≤ |d i| from Int.add_one_le_iff.mpr (abs_pos.mpr (nz i hi)))
    rw [abs_div,abs_mul,abs_of_nonneg (hw i)]
    exact (div_le_self (mul_nonneg (hw i) (abs_nonneg _)) hd).trans_lt
      (by linarith [mul_lt_mul_of_pos_left hb ((hw i).lt_of_ne (Ne.symm hi))])
  have val i : t i • Center.real (v i) = (w i/2*d i + w i*b) • Center.real p := by
    by_cases hi : w i = 0
    · simp [t,hi]
    conv_lhs => rw [h.parallel (hv i hi).1,Center.real_mul,smul_smul]
    congr 1
    change t i*d i = _
    rw [show t i = _ from rfl,add_mul,div_mul_cancel₀ _ (by exact_mod_cast nz i hi : (d i:ℝ) ≠ 0)]
  refine ⟨t,fun i => ?_,n,?_⟩
  · by_cases hi : w i = 0
    · left; simp [t,hi]
    right; unfold t; constructor <;> linarith [(abs_lt.mp (ht i hi)).1,(abs_lt.mp (ht i hi)).2]
  simp only [Center.mix,val,← sum_smul,sum_add_distrib,← sum_mul,Center.real_mul]
  congr 1
  change a + (∑ i, w i)*b = _
  rw [mul_comm,show b = _ from rfl,div_mul_cancel₀ _ (by linarith : (∑ i, w i) ≠ 0)]
  ring

namespace AxisBasis
variable (B : AxisBasis y) {x : Point}

theorem lift (hu : ∀ l, ∑ i, u i*y i l = (eval y B.e l:ℝ))
    (hz : eval c B.e = 0) (hx : Center.mix B.v t = Center.real x)
    (g : ℝ → ℤ) :
    ∃ a z, a = g (∑ i, t i*B.u i 0) - (∑ i, t i*B.u i 0) ∧ eval c z = B.mark c x ∧
      ∀ l, ∑ i, (t i+a*u i)*y i l = (eval y z l:ℝ) := by
  let m := g (∑ i, t i*B.u i 0)
  let a := (m:ℝ)-(∑ i, t i*B.u i 0)
  have ec (j) : ∑ i, u i*B.u i j = (if j = 0 then (1:ℝ) else 0) := by
    rw [B.coord hu,e,B.inv]; split <;> simp
  have ev : Center.mix B.v u = 0 := by
    ext
    · simpa [Center.mix,v,Prod.fst_sum] using ec 1
    simpa [Center.mix,v,Prod.snd_sum] using ec 2
  refine ⟨a,m • B.e+B.back x,rfl,by
    rw [map_add,map_zsmul,hz,smul_zero,zero_add]; rfl,?_⟩
  apply B.integral (m := m) (x := x) (t := fun i => t i+a*u i)
  · have he : Center.mix B.v (fun i => t i+a*u i) =
        Center.mix B.v t + a • Center.mix B.v u := by
      simp [Center.mix,add_smul,sum_add_distrib,mul_smul,smul_sum]
    rw [he,ev,smul_zero,add_zero,hx]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum,ec,ite_true,mul_one,a]
  ring

theorem kernel_side (H : Tight y w c A) (ht : Lift y w t B.e) (hz : eval c B.e = 0)
    (h : Center.Frame p r) (ht' : ¬Confined (B.plane p) t) (hk : B.mark c p = 0) :
    ∑ i ∈ B.side p, w i ≤ 1 := by
  classical
  by_contra! hm
  have ho : ¬OpenCounts y w t := fun he =>
    H.avoid (hz ▸ H.open_mark he ht.2)
  obtain ⟨F,hf,he⟩ := separate_edge (fun i => (H.hw i).1) ht.1 ho
  have off i (hi : i ∈ B.side p) : t i = 0 := by
    by_contra hn
    obtain ⟨h1,h2⟩ := (B.mem_side ..).mp hi
    exact B.vanish (fun m => (ht.1 m).1) ht.2 h ht' hf h1 h2 (mem_filter.mp ((hf.confined (fun i => (ht.1 i).1) he).mem
      ((ht.1 i).1.lt_of_ne (Ne.symm hn)))).2 he
  let d i := if i ∈ B.side p then w i else 0
  have dh : 1 < ∑ i, d i := by simpa only [d,← sum_filter,filter_mem_eq_inter,univ_inter] using hm
  have dv i (hi : d i ≠ 0) : Center.det p (B.v i) = 0 ∧ B.v i ≠ 0 := by
    have hh : i ∈ B.side p := by_contra fun e => hi (by simp only [d,ite_eq_right e])
    simpa using hh
  obtain ⟨s,hs,n,hn⟩ := line_point h (fun i => by unfold d; split; exact (H.hw i).1.le; exact le_rfl) dv dh
  obtain ⟨a,z,ha,hz',he'⟩ := B.lift ht.2 hz hn (fun x => ⌊x⌋+1)
  have pa : 0 < a := by rw [ha]; push_cast; exact sub_pos.mpr (Int.lt_floor_add_one _)
  have la : a ≤ 1 := by rw [ha]; push_cast; linarith [Int.floor_le (∑ i, s i*B.u i 0)]
  have fit i : 0 ≤ s i+a*t i ∧ s i+a*t i < w i := by
    rcases hs i with ⟨_,h⟩|⟨hp,hl⟩
    · rw [h,zero_add]
      exact ⟨mul_nonneg pa.le (ht.1 i).1,(mul_le_of_le_one_left (ht.1 i).1 la).trans_lt (ht.1 i).2⟩
    have hi : i ∈ B.side p := by_contra fun e => by simp only [d,ite_eq_right e] at hl; linarith
    simpa only [off i hi,mul_zero,add_zero] using (show 0 ≤ s i ∧ s i < w i from
      ⟨hp.le,by simpa only [d,ite_eq_left hi] using hl⟩)
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero ((by norm_num : (0:ℝ) < 1).trans hm).ne'
  have si : 0 < s i := (hs i).resolve_left (fun h => (H.hw i).1.ne'
    (by simpa only [d,ite_eq_left hi] using h.1)) |>.1
  have pos : 0 < s i+a*t i := by rw [off i hi,mul_zero,add_zero]; exact si
  have int : InteriorCounts y (fun i => s i+a*t i) := by
    apply interior_of_cuts (fun i => (fit i).1)
    intro G hg hg'
    obtain ⟨h1,h2⟩ := (B.mem_side ..).mp hi
    apply B.vanish (fun m => (ht.1 m).1) ht.2 h ht' hg h1 h2 (hg' i pos)
    apply sum_eq_zero; intro j _
    rcases (ht.1 j).1.eq_or_lt with e|e
    · rw [← e,zero_mul]
    have hh : 0 ≤ s j := (hs j).elim (fun h => h.2.ge) (fun h => h.1.le)
    rw [hg' j (add_pos_of_nonneg_of_pos hh (mul_pos pa e)),mul_zero]
  have mem := H.trap.interior fit int (sum_pos' (fun i _ => (fit i).1) ⟨i,mem_univ _,pos⟩) he'
  rw [hz',map_zsmul,hk,smul_zero] at mem
  exact H.avoid mem

end AxisBasis
end UniformCount.Columns
