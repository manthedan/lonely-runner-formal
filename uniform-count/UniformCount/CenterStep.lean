module

public import UniformCount.CenterCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cheap primitive segment. Unused mass on its line can be spent
instead of mass off the line without increasing the total cost. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {v : I → Point} {w u : I → ℝ} {p q : Point}

def Step (v : I → Point) (w u : I → ℝ) (p : Point) :=
  (∀ i, 0 ≤ u i ∧ u i ≤ w i) ∧ (∑ i, u i) ≤ 1 ∧ Box v u ((1/2:ℝ) • real p)

omit [Fintype I] in
theorem oriented (hn : ∀ i, v i ≠ 0) :
    ∃ x y : I → ℤ, (∀ i, (x i,y i) = v i ∨ (x i,y i) = -v i) ∧
      (∀ i, 0 ≤ x i) ∧ ∀ i, x i = 0 → 0 < y i := by
  let f i := if 0 < (v i).1 ∨ (v i).1 = 0 ∧ 0 < (v i).2 then v i else -v i
  refine ⟨fun i => (f i).1,fun i => (f i).2,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · simp only [Prod.mk.eta]; dsimp only [f]; split; exact .inl rfl; exact .inr rfl
  · dsimp only [f]; split <;> first | omega | (simp only [Prod.fst_neg]; omega)
  have nz : (v i).1 ≠ 0 ∨ (v i).2 ≠ 0 := by
    by_contra! h; exact hn i (Prod.ext h.1 h.2)
  dsimp only [f]; split <;> first | omega | (simp only [Prod.fst_neg,Prod.snd_neg]; omega)

theorem raw_step (hw : ∀ i, 0 < w i) (hn : ∀ i, v i ≠ 0) (hm : 3 < ∑ i, w i) :
    ∃ p q u, Frame p q ∧ Step v w u p := by
  classical
  obtain ⟨x,y,hxy,hx,hy⟩ := oriented hn
  obtain ⟨t,z,hp,ht,hc,h1,h2⟩ := Planar.planar_cheap w x y hw hm
  have ne : z ≠ 0 := by
    intro e
    rw [e] at h1 h2
    simp only [Prod.fst_zero,Prod.snd_zero,Int.cast_zero] at h1 h2
    have on (i) (hi : t i ≠ 0) : x i = 0 := Planar.height_zero (fun j => (ht j).1) hx h1 i hi
    obtain ⟨j,hj,hj'⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    change ∑ i, t i*(y i:ℝ) = 0 at h2
    apply h2.not_gt
    refine sum_pos' (fun i _ => ?_) ⟨j,hj,mul_pos ((ht j).1.lt_of_ne (Ne.symm hj'))
      (show (0:ℝ) < y j by exact_mod_cast hy j (on j hj'))⟩
    by_cases h : t i = 0
    · simp [h]
    exact mul_nonneg (ht i).1 (by exact_mod_cast (hy i (on i h)).le)
  obtain ⟨p,q,h,d,hd,e⟩ := frame_of_ne ne
  let s i := if (x i,y i) = v i then t i/2 else -(t i/2)
  have hs (i) : s i • real (v i) = (t i/2) • real (x i,y i) := by
    unfold s
    split
    next e => rw [e]
    next e => rw [(hxy i).resolve_left e,map_neg,neg_smul,smul_neg]
  have hz : Box v t ((1/2:ℝ) • real z) := by
    refine ⟨s,fun i => ?_,?_⟩
    · have := (ht i).1
      unfold s; split <;> simp only [abs_neg,abs_of_nonneg (by linarith : 0 ≤ t i/2)] <;> linarith
    simp only [mix,hs]
    unfold Width.dot at h1 h2
    ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,real_fst,real_snd,
      smul_eq_mul,div_mul_eq_mul_div,← sum_div,h1,h2] <;> ring
  have hle : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hd' : (0:ℝ) < d := by linarith
  have h' := hz.scale (s := 1/d) (by rw [abs_of_pos (by positivity : (0:ℝ) < 1/d)]; exact one_div_le_one_div_of_le one_pos hle |>.trans (by norm_num))
  rw [e,real_mul,smul_smul,smul_smul,show 1/(d:ℝ)*(1/2)*d = 1/2 by field_simp] at h'
  exact ⟨p,q,t,h,fun i => ⟨(ht i).1,(ht i).2.le⟩,hc,h'⟩

theorem step (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0) (hm : 3 < ∑ i, w i) :
    ∃ p q u, Frame p q ∧ Step v w u p := by
  classical
  let S := univ.filter fun i => 0 < w i
  have hs (i : S) := (mem_filter.mp i.property).2
  have h : 3 < ∑ i : S, w i := by
    rw [sum_coe_sort,sum_subset (subset_univ S) (fun i _ hi => le_antisymm
      (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hw i))]
    exact hm
  obtain ⟨p,q,u,hf,hu,hc,t,ht,he⟩ := raw_step hs (fun i => hn i) h
  let lift (f : S → ℝ) (i : I) := if hi : i ∈ S then f ⟨i,hi⟩ else 0
  have eq (f : S → ℝ) (i : S) : lift f i = f i := by simp [lift]
  refine ⟨p,q,lift u,hf,fun i => ?_,?_,lift t,fun i => ?_,?_⟩
  · unfold lift; split
    next hi => exact hu ⟨i,hi⟩
    exact ⟨le_rfl,hw i⟩
  · rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [lift,hi]),← sum_coe_sort]
    simp only [eq]; exact hc
  · unfold lift; split
    next hi => exact ht ⟨i,hi⟩
    simp
  unfold mix
  rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [lift,hi]),← sum_coe_sort]
  simp only [eq]; exact he

theorem Frame.absorb (h : Frame p q) (hn : ∀ i, v i ≠ 0)
    (hl : mass v w p ≤ 1) (hs : Step v w u p) :
    ∃ d, Step v w d p ∧ mass v (w-d) p = 0 := by
  let c := mass v w p
  let l := mass v u p
  have hl' : l ≤ c := sum_le_sum fun i _ => (hs.1 i).2
  have h1 : c ≤ 1 := hl
  have ex : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ c-s*l = 1-s := by
    rcases h1.eq_or_lt with e|e
    · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
    exact ⟨(1-c)/(1-l),div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith : 0 < 1-l)).mpr (by linarith),
      by linarith [div_mul_cancel₀ (1-c) (by linarith : 1-l ≠ 0)]⟩
  obtain ⟨s,hs0,hs1,he⟩ := ex
  let a i := s*u i
  have ha i : 0 ≤ a i ∧ a i ≤ w i :=
    ⟨mul_nonneg hs0 (hs.1 i).1,(mul_le_of_le_one_left (hs.1 i).1 hs1).trans (hs.1 i).2⟩
  let d := part v (w-a) p
  have hd i : 0 ≤ d i ∧ d i ≤ w i-a i := by
    unfold d part; split <;> simp [sub_nonneg.mpr (ha i).2]
  have hd' : mass v (w-a) p = 1-s := by
    simp only [mass,a,Pi.sub_apply,sum_sub_distrib,← mul_sum]; exact he
  have hb := h.segment (w := w-a) (fun i => sub_nonneg.mpr (ha i).2) hn
    (s := (1-s)/2) (by rw [hd',abs_of_nonneg (by linarith : 0 ≤ (1-s)/2)]; linarith)
  have ha' : Box v a (s • (1/2:ℝ) • real p) := by
    obtain ⟨t,ht,ht'⟩ := hs.2.2
    refine ⟨_,fun i => ?_,(mix_scale s v t).trans (by rw [ht'])⟩
    rw [abs_mul,abs_of_nonneg hs0]
    unfold a; nlinarith [mul_le_mul_of_nonneg_left (ht i) hs0]
  refine ⟨a+d,⟨fun i => ?_,?_,?_⟩,?_⟩
  · simp only [Pi.add_apply]; constructor <;> linarith [ha i,hd i]
  · rw [Pi.add_def,sum_add_distrib,show ∑ i, d i = 1-s by rw [part_sum,hd']]
    unfold a; rw [← mul_sum]; nlinarith [hs.2.1]
  · convert ha'.add hb using 1; module
  apply sum_eq_zero
  intro i hi
  simp [d,part,(mem_filter.mp hi).2]

end UniformCount.Center
