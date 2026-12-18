module

public import UniformCount.HullMinimum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Restrict a minimizing transfer to its positive entries. Every
eligible point of the resulting hull is a vertex. -/

public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w : I → ℝ}
  {v : J → XYZ} {u : J → ℝ}

theorem fiber_transfer [DecidableEq J] (hw : ∀ i, 0 < w i) (f : I → J) (he : ∀ i, v (f i) = y i) :
    let b j := ∑ i ∈ univ.filter (fun i => f i = j), w i
    (∀ j, 0 ≤ b j) ∧ (∑ j, b j) = (∑ i, w i) ∧ Transfer y w v b := by
  classical
  let U j := univ.filter fun i => f i = j
  let b j := ∑ i ∈ U j, w i
  have pos (i) : 0 < b (f i) := sum_pos (fun j _ => hw j) ⟨i,by simp [U]⟩
  have sub (i) (_ : i ∈ univ) := mem_univ (f i)
  refine ⟨fun j => sum_nonneg fun i _ => (hw i).le,sum_fiberwise_of_maps_to sub w,?_⟩
  intro t ht hp
  let s i := w i * (t (f i)/b (f i))
  have eq (g : J → ℝ) : ∑ i, s i * g (f i) = ∑ j, t j * g j := by
    rw [← sum_fiberwise_of_maps_to sub]
    refine sum_congr rfl fun j _ => ?_
    change (∑ i ∈ U j, _) = _
    by_cases e : t j = 0
    · rw [e,zero_mul]; exact sum_eq_zero fun i hi => by simp [s,(mem_filter.mp hi).2,e]
    have hb : b j ≠ 0 := ((ht j).1.trans_lt ((ht j).2 e)).ne'
    calc
      _ = ∑ i ∈ U j, w i * (t j / b j) * g j := sum_congr rfl fun i hi => by
        simp only [s,(mem_filter.mp hi).2]
      _ = _ := by rw [← sum_mul,← sum_mul,show ∑ i ∈ U j, w i = b j from rfl,mul_div_cancel₀ _ hb]
  have sum : ∑ i, s i = ∑ j, t j := by simpa using eq (fun _ => 1)
  refine ⟨s,fun i => ⟨mul_nonneg (hw i).le (div_nonneg (ht _).1 (pos i).le),?_⟩,
    hp.trans_eq sum.symm,sum.le,fun l => ?_⟩
  · apply mul_lt_of_lt_one_right (hw _)
    rw [div_lt_one (pos i)]
    by_cases h : t (f i) = 0
    · rw [h]; exact pos i
    exact (ht _).2 h
  simpa only [he] using eq (fun j => v j l)

theorem first_transfer (hw : ∀ i, 0 < w i) (f : I → J) (he : ∀ i, v (f i) = y i) :
    ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ (∑ j, u j) = (∑ i, w i) ∧ Transfer y w v u := by
  classical
  exact ⟨_,fiber_transfer hw f he⟩

theorem best_support (hw : ∀ i, 0 < w i) (hx : Expensive y w) :
    ∃ (J : Type) (_ : Fintype J) (v : J → XYZ) (u : J → ℝ),
      Function.Injective v ∧ Vertex v ∧ (∀ j, 0 < u j ∧ u j ≤ 1) ∧
      (∑ i, w i) ≤ (∑ j, u j) ∧ Transfer y w v u ∧ ∀ j, Available y (v j) := by
  classical
  let B := (univ.sup fun i => univ.sup fun j => (y i j).natAbs : ℕ)
  let V := (Fintype.piFinset fun _ : Fin 3 => Icc (-(B:ℤ)) B).filter (Available y)
  have inV (i) : y i ∈ V := by
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j => mem_Icc.mpr ?_,available_self ..⟩
    have h : (y i j).natAbs ≤ B := (le_sup (f := fun j => (y i j).natAbs) (mem_univ j)).trans
      (le_sup (f := fun i => univ.sup fun j => (y i j).natAbs) (mem_univ i))
    omega
  let v (j : V) := j.val
  have av (j : V) : Available y (v j) := (mem_filter.mp j.property).2
  obtain ⟨b,hb,hb',ht⟩ := first_transfer (v := v) hw (fun i => ⟨_,inV i⟩) (fun _ => rfl)
  obtain ⟨u,hu,hl,hp,hmin⟩ := best_transfer hx av ht hb
  let S := univ.filter fun j => 0 < u j
  let x (i : S) := v i
  have pos (i : S) : 0 < u i := (mem_filter.mp i.property).2
  have lift (t : S → ℝ) : ∃ s : V → ℝ, (∀ i : S, s i = t i) ∧
      (∀ j ∉ S, s j = 0) ∧ ∀ g : V → ℝ, ∑ i, s i*g i = ∑ j : S, t j*g j := by
    let s (j : V) := if h : j ∈ S then t ⟨j,h⟩ else 0
    have hs (i : S) : s i = t i := by simp [s]
    refine ⟨s,hs,fun j hj => by simp [s,hj],fun g => ?_⟩
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [s,hi]),← sum_coe_sort]
    simp only [hs]
  refine ⟨S,inferInstance,x,fun i => u i,fun i j h => Subtype.ext (Subtype.ext h),?_,
    fun i => ⟨pos i,(hu i).2⟩,?_,?_,fun i => av i⟩
  · intro z hz a ha hs he i hi
    obtain ⟨s,hs',ho,he'⟩ := lift a
    have mem : z ∈ V := by
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun l => mem_Icc.mpr ?_,
        hz.trans fun i => av i⟩
      have bounds (j : S) : -(B:ℝ) ≤ x j l ∧ (x j l:ℝ) ≤ B := by
        have hh := mem_Icc.mp (Fintype.mem_piFinset.mp (mem_filter.mp j.val.property).1 l)
        exact_mod_cast hh
      have le := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) B)
      have upper := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (bounds j).2 (ha j)
      have lower := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (bounds j).1 (ha j)
      rw [he,← sum_mul] at upper
      rw [he,← sum_mul,mul_neg] at lower
      exact_mod_cast (show -(B:ℝ) ≤ z l ∧ (z l:ℝ) ≤ B by constructor <;> linarith)
    apply hmin ⟨z,mem⟩ s _ _ _ i ((hs' i).symm ▸ hi)
    · intro j
      by_cases hj : j ∈ S
      · let k : S := ⟨j,hj⟩
        exact ⟨(hs' k).symm ▸ ha k,fun _ => pos k⟩
      simp [ho _ hj]
    · simpa using (show (∑ j, s j*1) ≤ 1 by rw [he' (fun _ => 1)]; simpa using hs)
    exact fun l => (he' (fun i => v i l)).trans (he l)
  · rw [sum_coe_sort,sum_subset (subset_univ S) (fun j _ hj =>
      le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) (hu j).1)]
    exact hb'.symm.le.trans hl
  intro t ht ht'
  obtain ⟨s,hs,ho,he⟩ := lift t
  have sum : ∑ i, s i = ∑ i, t i := by simpa using he (fun _ => 1)
  have under : Under u s := by
    intro i
    by_cases h : i ∈ S
    · let j : S := ⟨i,h⟩
      rw [show s i = t j from hs j]; exact ht j
    simp [ho _ h]
  obtain ⟨r,hr,hr',hc,hy⟩ := hp s under (ht'.trans_eq sum.symm)
  exact ⟨r,hr,hr',hc.trans_eq sum,fun l => (hy l).trans (he (fun i => v i l))⟩

end UniformCount.Columns
