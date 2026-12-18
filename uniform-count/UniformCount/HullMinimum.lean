module

public import UniformCount.HullTransfer
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Minimize energy among transfers into available points of a fixed
integer cube. A small move may replace arbitrary real fractions, so the
vertex test works for all convex combinations, including zero. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w : I → ℝ}
  {v : J → XYZ} {u : J → ℝ}

def Vertex (v : J → XYZ) :=
  ∀ (x : XYZ), Available v x → ∀ a : J → ℝ, (∀ j, 0 ≤ a j) → (∑ j, a j) ≤ 1 →
    (∀ l, ∑ j, a j*v j l = (x l:ℝ)) → ∀ j, 0 < a j → v j = x

def square (x : XYZ) : ℝ := ∑ l, (x l:ℝ)^2

theorem square_strict {x : XYZ} {a : J → ℝ} (ha : ∀ j, 0 ≤ a j)
    (hs : (∑ j, a j) ≤ 1) (he : ∀ l, ∑ j, a j*v j l = (x l:ℝ))
    {j : J} (hj : 0 < a j) (hn : v j ≠ x) :
    square x < ∑ j, a j*square (v j) := by
  have h (l : Fin 3) : (x l:ℝ)^2 + (∑ i, a i*((v i l:ℝ)-x l)^2) ≤
      ∑ i, a i*(v i l:ℝ)^2 := by
    have h1 : ∀ i, a i*((v i l:ℝ)-x l)^2 =
        a i*(v i l:ℝ)^2 - (a i*v i l)*(2*x l:ℝ) + a i*(x l:ℝ)^2 := by intro i; ring
    simp_rw [h1,sum_add_distrib,sum_sub_distrib,← sum_mul,he]
    nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (x l:ℝ))]
  unfold square
  simp_rw [mul_sum]
  rw [sum_comm (s := (univ : Finset J))]
  apply sum_lt_sum
  · intro l _
    exact (le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (ha i) (sq_nonneg _))).trans (h l)
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  refine ⟨l,mem_univ _,lt_of_lt_of_le (lt_add_of_pos_right _ ?_) (h l)⟩
  exact sum_pos' (fun i _ => mul_nonneg (ha i) (sq_nonneg _))
    ⟨j,mem_univ _,mul_pos hj (sq_pos_of_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hl)))⟩

theorem best_transfer (hx : Expensive y w) (ha : ∀ j, Available y (v j))
    (h : Transfer y w v u) (hu : ∀ j, 0 ≤ u j) :
    ∃ b : J → ℝ, (∀ j, 0 ≤ b j ∧ b j ≤ 1) ∧ (∑ j, u j) ≤ (∑ j, b j) ∧ Transfer y w v b ∧
    ∀ (d : J) (a : J → ℝ), (∀ j, 0 ≤ a j ∧ (a j ≠ 0 → 0 < b j)) → (∑ j, a j) ≤ 1 →
      (∀ l, ∑ j, a j*v j l = (v d l:ℝ)) → ∀ j, 0 < a j → v j = v d := by
  classical
  let K := Set.Icc (0 : J → ℝ) 1 ∩ {b : J → ℝ | (∑ j, u j) ≤ ∑ j, b j} ∩
    {b | Transfer y w v b}
  have hK : IsCompact K := (isCompact_Icc.inter_right (isClosed_le continuous_const
    (continuous_finsetSum _ fun j _ => continuous_apply j))).inter_right (transfer_closed ..)
  let E (b : J → ℝ) := ∑ j, b j*square (v j)
  have hE : Continuous E := continuous_finsetSum _ fun j _ => (continuous_apply j).mul continuous_const
  obtain ⟨b,⟨⟨⟨hl,hr⟩,hm⟩,hp⟩,hmin⟩ := hK.exists_isMinOn
    ⟨u,⟨⟨hu,h.cap hx ha⟩,show (∑ j, u j) ≤ ∑ j, u j from le_rfl⟩,h⟩ hE.continuousOn
  refine ⟨b,fun j => ⟨hl j,hr j⟩,hm,hp,?_⟩
  intro d a hf hs he j hj
  by_contra hn
  have ht := square_strict (fun i => (hf i).1) hs he hj hn
  let D := 1 + ∑ i, a i / b i
  have nn (i) (_ : i ∈ univ) := div_nonneg (hf i).1 (show 0 ≤ b i from hl i)
  have hd : 0 < D := add_pos_of_pos_of_nonneg one_pos (sum_nonneg nn)
  have small (i) (hi : a i ≠ 0) : D⁻¹*a i < b i := by
    rw [inv_mul_lt_iff₀ hd,← div_lt_iff₀ ((hf i).2 hi)]
    exact (single_le_sum nn (mem_univ i)).trans_lt (lt_add_of_pos_left _ one_pos)
  let r (i) := b i - D⁻¹*a i + if i = d then D⁻¹ else 0
  have less (i) : D⁻¹*a i ≤ b i := by
    by_cases h : a i = 0
    · rw [h,mul_zero]; exact hl i
    exact (small i h).le
  have ht' : Transfer y w v r := hp.move d a (fun i => (hf i).1) hs
    (sum_pos' (fun i _ => (hf i).1) ⟨j,mem_univ _,hj⟩) he (inv_pos.mpr hd) less small
  have hr' : r ∈ K := by
    refine ⟨⟨⟨fun i => add_nonneg (sub_nonneg.mpr (less i)) (by split <;> simp [hd.le]),ht'.cap hx ha⟩,
      ?_⟩,ht'⟩
    change (∑ i, u i) ≤ ∑ i, r i
    simp only [r,sum_add_distrib,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [← mul_sum]; exact le_trans hm (by linarith [mul_le_mul_of_nonneg_left hs (inv_pos.mpr hd).le])
  have hh : E b ≤ E r := hmin hr'
  simp only [E,r,add_mul,sub_mul,ite_mul,zero_mul,sum_add_distrib,sum_sub_distrib,
    sum_ite_eq',mem_univ,ite_true] at hh
  simp_rw [mul_assoc,← mul_sum] at hh
  linarith [mul_lt_mul_of_pos_left ht (inv_pos.mpr hd)]

end UniformCount.Columns
