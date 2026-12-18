module

public import UniformCount.HullCharge
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Minimize energy with fixed total weight. A point with a convex
representation of cost below one receives just the weight removed,
so the face budgets remain valid. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

theorem Few.cap (H : Few y w c A) (hv : ∀ j, v j ∈ (eval y).range)
    (h : Transfer y w v u) (j) : u j ≤ 1 := by
  classical
  by_contra! hl
  let t (k : J) : ℝ := if k = j then 1 else 0
  have ht : Under u t := by intro k; by_cases e : k = j <;> simp [t,e,hl]
  obtain ⟨s,hs,hp,hc,he⟩ := h t ht (by simp [t])
  obtain ⟨z,hz⟩ := hv j
  exact H.no_cheap (z := z) ⟨hs,hp,by simpa [t] using hc,fun l => by rw [he,hz]; simp [t,ite_mul]⟩

theorem Few.best (H : Few y w c A) (hv : ∀ j, v j ∈ (eval y).range)
    (hey : ∀ j, InHull y (v j))
    (h : Transfer y w v u) (hc : Charges y w v u) (hu : ∀ j, 0 ≤ u j) :
    ∃ b : J → ℝ, (∀ j, 0 ≤ b j ∧ b j ≤ 1) ∧ (∑ j, u j) = (∑ j, b j) ∧
      Transfer y w v b ∧ Charges y w v b ∧
      ∀ (d : J) (a : J → ℝ), (∀ j, 0 ≤ a j ∧ (a j ≠ 0 → 0 < b j)) → (∑ j, a j) ≤ 1 →
        (∀ l, ∑ j, a j*v j l = (v d l:ℝ)) → ∀ j, 0 < a j → v j = v d := by
  classical
  let K := Set.Icc (0 : J → ℝ) 1 ∩ {b : J → ℝ | (∑ j, u j) = ∑ j, b j} ∩
    {b | Transfer y w v b} ∩ {b | Charges y w v b}
  have hK : IsCompact K := ((isCompact_Icc.inter_right (isClosed_eq continuous_const
    (continuous_finsetSum _ fun j _ => continuous_apply j))).inter_right
      (transfer_closed ..)).inter_right (charges_closed ..)
  let E (b : J → ℝ) := ∑ j, b j*square (v j)
  have hE : Continuous E := continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const
  obtain ⟨b,⟨⟨⟨⟨hl,hr⟩,hm⟩,hp⟩,hg⟩,hmin⟩ := hK.exists_isMinOn
    ⟨u,⟨⟨⟨⟨hu,H.cap hv h⟩,rfl⟩,h⟩,hc⟩⟩ hE.continuousOn
  refine ⟨b,fun j => ⟨hl j,hr j⟩,hm,hp,hg,?_⟩
  intro d a hf hs he j hj
  by_contra hn
  have ht := square_strict (fun i => (hf i).1) hs he hj hn
  let D := 1 + ∑ i, a i / b i
  have nn (i) (_ : i ∈ univ) := div_nonneg (hf i).1 (show 0 ≤ b i from hl i)
  have hd : 0 < D := add_pos_of_pos_of_nonneg one_pos (sum_nonneg nn)
  have small (i) (hi : a i ≠ 0) : D⁻¹*a i < b i := by
    rw [inv_mul_lt_iff₀ hd,← div_lt_iff₀ ((hf i).2 hi)]
    exact (single_le_sum nn (mem_univ i)).trans_lt (lt_add_of_pos_left _ one_pos)
  have less (i) : D⁻¹*a i ≤ b i := by
    by_cases h : a i = 0
    · rw [h,mul_zero]; exact hl i
    exact (small i h).le
  have pos : 0 < ∑ i, a i := sum_pos' (fun i _ => (hf i).1) ⟨j,mem_univ _,hj⟩
  let r i := b i - D⁻¹*a i + if i = d then D⁻¹*(∑ l, a l) else 0
  have ht' : Transfer y w v r := (hp.move d a (fun i => (hf i).1) hs pos he
    (inv_pos.mpr hd) less small).decrease (by
      intro i; unfold r; split; exact add_le_add_right (mul_le_of_le_one_right (by positivity) hs) _
      exact le_rfl)
  have hr' : r ∈ K := by
    refine ⟨⟨⟨⟨fun i => add_nonneg (sub_nonneg.mpr (less i)) (by split <;> positivity),
      H.cap hv ht'⟩,?_⟩,ht'⟩,hg.move hey d ⟨fun i => (hf i).1,he⟩ (inv_pos.mpr hd) less⟩
    change (∑ i, u i) = ∑ i, r i
    simp only [r,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,← mul_sum]
    rwa [sub_add_cancel]
  have hh : E b ≤ E r := hmin hr'
  simp only [E,r,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true] at hh
  simp_rw [mul_assoc,← mul_sum] at hh
  have hs' : (∑ i, a i)*square (v d) ≤ square (v d) :=
    mul_le_of_le_one_left (sum_nonneg fun i _ => sq_nonneg _) hs
  linarith [mul_lt_mul_of_pos_left (hs'.trans_lt ht) (inv_pos.mpr hd)]

end UniformCount.Columns
