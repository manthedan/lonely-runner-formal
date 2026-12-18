module

public import UniformCount.DiagonalShift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Above seven there is no vertex configuration satisfying the period
and survival tests. This removes four allowed marks from the induction. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w : I → ℝ} {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

theorem Vertex.survival_bound (hv : Vertex y) (hi : Function.Injective y)
    (hn : ∀ l, y l ≠ 0) (hw : ∀ l, 0 < w l ∧ w l < 1)
    (ht : Trapped y w c A) (h0 : 0 ∉ A) (hp : ∀ x, (∀ b ∈ A, b+x ∈ A) → x = 0)
    (hs : Survives y w c A) : ∑ l, w l ≤ 7 := by
  classical
  by_contra! hm
  have cap := hv.eight hi hn
  have len := sum_le_sum (s := univ) fun l _ => (hw l).2.le
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at len
  have large : 7 < Fintype.card I := by exact_mod_cast hm.trans_le len
  have card : Fintype.card I = 8 := by omega
  have pair (i j : I) (hne : i ≠ j) : 1 < w i+w j := by
    have le := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,j} : Finset I))
      (f := fun l => 1-w l) (fun l _ _ => sub_nonneg.mpr (hw l).2.le)
    rw [sum_pair hne,sum_sub_distrib,sum_const,card_univ,card,nsmul_eq_mul] at le
    norm_num at le
    linarith
  obtain ⟨i,j,k,r,a,s,hd,hf,hl⟩ := hv.short_diagonal hi hn large
  have hik := (mul_le_of_le_one_left (sub_nonneg.mpr (hw k).2.le) hd.2.2.2.2.1).trans_lt
    (show 1-w k < w i by linarith [pair i k hd.2.1])
  exact hd.obstruction (hv.apart hn hi) hv hn hw hik (pair _ _ hd.2.2.1)
    ht h0 hp hs hf hl

theorem critical_four_of_smaller (ih : Smaller 4) : Critical 4 := by
  classical
  intro I _ y w hw hm q hq c A hA h0 ht _ _ _ hc _
  obtain ⟨E,u,a,_,hn,_,hv,hu,hm',_,htrap⟩ :=
    eight_failure (fun i => (hw i).1) hm (expensive_of_cost hm hc) ht
  rw [← hA] at hm' ih
  have ne := card_pos.mp (show 0 < A.card by omega)
  have period := selection_period hq (fun i => (hu i).1) ne h0 hm' htrap ih
  have surv := selection_survival hq h0 hm' htrap ih
  have le := hv.survival_bound Subtype.val_injective hn hu htrap h0 period surv
  rw [hA] at hm'
  norm_num at hm'
  exact hm'.not_ge le

theorem critical_four_of_three (h : ∀ k, 1 ≤ k → k ≤ 3 → Critical k) : Critical 4 :=
  critical_four_of_smaller (smaller_of_critical 4 (fun k hk hl => h k hk (by omega)))

theorem selection_of_three {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ k, 1 ≤ k → k ≤ 3 → Critical k) : Selection m :=
  selection_of_four hm fun k hk hl => by
    rcases lt_or_eq_of_le hl with hh|rfl
    · exact h k hk (by omega)
    exact critical_four_of_three h

end UniformCount.Columns
