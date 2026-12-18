module

public import UniformCount.PlanarExclusion
public import UniformCount.UniformSites
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform open-site containment after discarding types. Insert every
lower endpoint at once, then cancel its total displacement on two
retained columns. The scaled displacement is bounded by the first
moment independently of the original number of classes. -/

public section
namespace UniformCount.Planar
open Finset Width Columns

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem independent (v : I → Point) (h : ∀ e, ∃ i, Y v e i ≠ 0) :
    ∃ i j, (v i).1*(v j).2 - (v i).2*(v j).1 ≠ 0 := by
  obtain ⟨i,hi⟩ := h (AddEquiv.refl _)
  change (v i).2 ≠ 0 at hi
  obtain ⟨e,_,he⟩ := straighten (v i) (fun h => hi (by rw [h]; rfl))
  obtain ⟨j,hj⟩ := h e
  refine ⟨i,j,fun hd => ?_⟩
  have eq : (v i).2 • v j = (v j).2 • v i := by
    ext <;> simp [zsmul_eq_mul] <;> linarith
  have hy := congrArg Prod.snd (congrArg e eq)
  rw [map_zsmul,map_zsmul,Prod.smul_snd,Prod.smul_snd,he,smul_zero,zsmul_eq_mul] at hy
  exact hj ((mul_eq_zero.mp hy).resolve_left hi)

theorem compensate (v : I → Point) (h : ∀ e, ∃ i, Y v e i ≠ 0) (C : ℝ) :
    ∃ R : ℝ, ∀ a b : ℝ, |a| ≤ C → |b| ≤ C →
      ∃ u : I → ℝ, (∀ i, |u i| ≤ R) ∧ dot u (fun i => (v i).1) = a ∧
        dot u (fun i => (v i).2) = b := by
  classical
  obtain ⟨i,j,hd⟩ := independent v h
  let x k := ((v k).1:ℝ)
  let y k := ((v k).2:ℝ)
  let D := x i*y j-y i*x j
  have hn : D ≠ 0 := by unfold D x y; exact_mod_cast hd
  let r k := (C*|y k|+C*|x k|)/|D|
  refine ⟨r i+r j,fun a b ha hb => ?_⟩
  let t k := (a*y k-b*x k)/D
  have ht (k) : |t k| ≤ r k := by
    unfold t r; rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    apply (abs_sub ..).trans; rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hb (abs_nonneg _))
  let u k := (if k = i then t j else 0) - (if k = j then t i else 0)
  have eq (g : I → ℤ) : dot u g = t j*g i-t i*g j := by
    simp [dot,u,sub_mul,ite_mul,sum_sub_distrib]
  refine ⟨u,fun k => (abs_sub ..).trans ?_,?_,?_⟩
  · rw [add_comm (r i)]
    exact add_le_add (by split <;> simp [ht,(abs_nonneg _).trans (ht j)])
      (by split <;> simp [ht,(abs_nonneg _).trans (ht i)])
  · rw [eq]; change t j*x i-t i*x j = a
    unfold t; field_simp; unfold D; ring
  rw [eq]; change t j*y i-t i*y j = b
  unfold t; field_simp; unfold D; ring

theorem extend_dot {f : I → J} (hf : Function.Injective f) (u : I → ℝ) (v : J → ℤ) :
    dot (Function.extend f u 0) v = dot u (v ∘ f) := by
  classical
  unfold dot
  rw [← sum_subset (subset_univ (univ.image f)) (fun j _ hj => by
    rw [Function.extend_apply' _ _ _ (by simpa using hj),Pi.zero_apply,zero_mul]),
    sum_image hf.injOn]
  simp [hf.extend_apply]

theorem slack (v : I → Point) (w : I → ℝ) (C : ℝ) :
    ∃ N : ℕ, ∀ L ≥ N, (∀ e, ∃ i, Y v e i ≠ 0) →
    ∀ (J : Type) [Fintype J] (l : J → Point) (r : J → ℝ) (f : I → J),
    Function.Injective f → (∀ i, l (f i) = v i) → (∀ i, w i ≤ r (f i)) →
    (∀ i, 0 ≤ r i ∧ r i ≤ C) → |dot r (fun i => (l i).1)| ≤ C →
    |dot r (fun i => (l i).2)| ≤ C →
    ∀ p, Open w (fun i => (v i).1) (fun i => (v i).2) p →
    ∃ t, (∀ i, r i ≤ L*t i ∧ r i ≤ L*(r i-t i)) ∧
      Site (fun i => (l i).1) (fun i => (l i).2) t p := by
  classical
  by_cases h : ∀ e, ∃ i, Y v e i ≠ 0
  case neg => exact ⟨0,fun _ _ h' => (h h').elim⟩
  obtain ⟨R,hR⟩ := compensate v h C
  obtain ⟨D,hD⟩ := exists_nat_gt (R+2*|C|)
  let a (i) (j : Fin 2) := if j = 0 then (v i).1 else (v i).2
  obtain ⟨N,hN⟩ := uniform_slack a w D
  refine ⟨N+2,?_⟩
  intro L hL _ J _ l r f hf hl hw hr h1 h2 p ho
  have hp : (2:ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hp' : (0:ℝ) < L := by linarith
  let z (j : Fin 2) := if j = 0 then p.1 else p.2
  obtain ⟨s,hs,he⟩ := hN L (by omega) z (by
    obtain ⟨t,ht,ht1,ht2⟩ := ho
    refine ⟨t,ht,fun j => ?_⟩; fin_cases j
    · exact ht1
    exact ht2)
  obtain ⟨u,hu,hu1,hu2⟩ := hR _ _ h1 h2
  let g i := (L:ℝ)*s i-u i
  let d := Function.extend f g 0
  let t j := (r j+d j)/L
  have eq (j) : L*t j = r j+d j := mul_div_cancel₀ _ hp'.ne'
  have bound (j) : 0 ≤ d j ∧ 2*r j+d j ≤ L*r j := by
    by_cases hj : ∃ i, f i = j
    · obtain ⟨i,rfl⟩ := hj
      unfold d; rw [hf.extend_apply]; unfold g
      have hle := mul_le_mul_of_nonneg_left (hw i) hp'.le
      constructor <;> linarith [(abs_le.mp (hu i)).1,(abs_le.mp (hu i)).2,
        (hs i).1,(hs i).2,(hr (f i)).2,le_abs_self C,abs_nonneg C]
    unfold d; rw [Function.extend_apply' _ _ _ hj,Pi.zero_apply,add_zero]
    exact ⟨le_rfl,mul_le_mul_of_nonneg_right hp (hr j).1⟩
  have calcDot (q : Point → ℤ) (b : ℤ)
      (hs : dot s (q ∘ v) = b) (hu : dot u (q ∘ v) = dot r (q ∘ l)) :
      dot t (q ∘ l) = b := by
    apply mul_left_cancel₀ hp'.ne'
    calc
      _ = dot r (q ∘ l) + dot d (q ∘ l) := by
        unfold dot; rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun j _ => by rw [← mul_assoc,eq,add_mul]
      _ = _ := by
        unfold d; rw [extend_dot hf,show (q ∘ l) ∘ f = q ∘ v from funext fun i => congrArg q (hl i)]
        have eg : dot g (q ∘ v) = L*dot s (q ∘ v)-dot u (q ∘ v) := by
          simp only [dot,g,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
        rw [eg,hu,hs]; ring
  refine ⟨t,fun j => ?_,calcDot Prod.fst _ (he 0) hu1,calcDot Prod.snd _ (he 1) hu2⟩
  rw [mul_sub,eq]; constructor <;> linarith [(bound j).1,(bound j).2]

end UniformCount.Planar
