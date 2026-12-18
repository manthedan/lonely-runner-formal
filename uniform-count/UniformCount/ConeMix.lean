module

public import UniformCount.LatticeCoordinates
public import UniformCount.SelectionMinimal
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A cost bound for every representation of a supported site.
Allow the positive counts exposing a face to be arbitrarily large. -/

public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I]

theorem mix_counts {t u w : I → ℝ} {δ : ℝ}
    (ht : ∀ i, 0 ≤ t i ∧ t i < w i) (hu : ∀ i, 0 ≤ u i)
    (hδ : 0 < δ) :
    ∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ s i < w i ∧ (s i = 0 → u i = 0 ∧ t i = 0)) ∧
      (∑ i, s i) < (∑ i, t i) + δ ∧
      ∀ y : I → ℤ, (∑ i, t i * y i = ∑ i, u i * y i) → ∑ i, s i * y i = ∑ i, t i * y i := by
  let d i := u i / (w i-t i)
  let a := 2 + (∑ i, d i) + (∑ i, u i)/δ
  have hd (i) : 0 ≤ d i := div_nonneg (hu i) (sub_pos.mpr (ht i).2).le
  have hu' := sum_nonneg (s := univ) fun i _ => hu i
  have hdiv := div_nonneg hu' hδ.le
  have hd' := sum_nonneg (s := univ) fun i _ => hd i
  have ha : 1 < a := by unfold a; linarith
  have hp : 0 < a := by linarith
  have hv : 1/a < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  have hp' : 0 < 1/a := by positivity
  refine ⟨fun i => (1-1/a)*t i+(1/a)*u i,fun i => ?_,?_,?_⟩
  · have hi : d i < a := by
      have := single_le_sum (s := univ) (fun i _ => hd i) (mem_univ i)
      unfold a; linarith
    have hlt := (div_lt_iff₀ (sub_pos.mpr (ht i).2)).mp hi
    have hh : 1/a*u i < w i-t i := by
      rw [one_div,inv_mul_lt_iff₀ hp]; exact hlt
    have h₁ := mul_nonneg (sub_pos.mpr hv).le (ht i).1
    have h₂ := mul_nonneg hp'.le (hu i)
    refine ⟨add_nonneg h₁ h₂,by nlinarith [mul_nonneg hp'.le (ht i).1],fun h => ?_⟩
    exact ⟨(mul_eq_zero.mp (show 1/a*u i = 0 by linarith)).resolve_left hp'.ne',
      (mul_eq_zero.mp (show (1-1/a)*t i = 0 by linarith)).resolve_left (sub_pos.mpr hv).ne'⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum]
    have hh : 1/a*(∑ i, u i) < δ := by
      rw [one_div,inv_mul_lt_iff₀ hp]
      exact (div_lt_iff₀ hδ).mp (by unfold a; linarith)
    nlinarith [mul_nonneg hp'.le (sum_nonneg (s := univ) fun i _ => (ht i).1)]
  intro y he
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]
  rw [he]; ring

theorem normalize_trapped {y : I → XYZ} {w : I → ℝ} {q : ℕ} {c : I → ZMod q}
    {A : Finset (ZMod q)} (h : Trapped y w c A) :
    ∃ v : I → XYZ, Trapped v w c A ∧
      ∀ t : I → ℝ, ∀ x : XYZ, (∀ j, ∑ i, t i * v i j = (x j:ℝ)) → x ∈ (eval v).range := by
  obtain ⟨v,f,hf,hs⟩ := intrinsic y
  refine ⟨v,fun t z hz => h t z ⟨hz.1,hz.2.1,fun j => ?_⟩,hs⟩
  have e : f (eval v z) = eval y z := by
    change f (∑ i, z i • v i) = ∑ i, z i • y i
    simp only [map_sum,map_zsmul,hf]
  simpa only [e,hf] using transport f v t _ hz.2.2 j

theorem face_cost {y : I → XYZ} {w : I → ℝ} {k : ℕ}
    (hc : ∀ t z, Witness y w t z → (∑ i, w i) ≤ 2+(k:ℝ)+(∑ i, t i))
    (t : I → ℝ) (ht : ∀ i, 0 ≤ t i ∧ t i < w i) (hp : 0 < ∑ i, t i)
    (u : I → ℝ) (z : I → ℤ) (hu : ∀ i, 0 ≤ u i ∧ (u i = 0 → z i = 0))
    (he : ∀ j, ∑ i, t i * y i j = (eval y z j:ℝ))
    (he' : ∀ j, ∑ i, u i * y i j = (eval y z j:ℝ)) :
    (∑ i, w i) ≤ 2+(k:ℝ)+(∑ i, t i) := by
  by_contra! hbad
  obtain ⟨s,hs,hs',hm⟩ := mix_counts ht (fun i => (hu i).1) (sub_pos.mpr hbad)
  have hpos : 0 < ∑ i, s i := by
    by_contra! h
    have hz (i) : s i = 0 := le_antisymm
      ((single_le_sum (s := univ) (fun j _ => (hs j).1) (mem_univ i)).trans h) (hs i).1
    rw [sum_eq_zero (fun i _ => ((hs i).2.2 (hz i)).2)] at hp
    exact lt_irrefl _ hp
  have hw : Witness y w s z := by
    refine ⟨fun i => ⟨(hs i).1,fun _ => (hs i).2.1,fun h => (hu i).2 ((hs i).2.2 h).1⟩,
      hpos,fun j => ?_⟩
    exact (hm _ ((he j).trans (he' j).symm)).trans (he j)
  linarith [hc s z hw]

end UniformCount.Columns
