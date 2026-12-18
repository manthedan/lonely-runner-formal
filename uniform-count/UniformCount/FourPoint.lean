module

public import UniformCount.RowEquality
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Four-point reflection for supported sites, with one interior input.
All inequalities refer to the original columns, including zeros of the counts. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

open Reflection

theorem Tight.rank (H : Tight y w c A) : ∃ i j k, triple (y i) (y j) (y k) ≠ 0 := by
  classical
  have le := sum_le_sum (s := univ) fun l _ => (H.hw l).2.le
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at le
  have hc : 4 < Fintype.card I := by exact_mod_cast H.mass.trans_le le
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (show 1 < (univ : Finset I).card by simp; omega)
  by_contra! he
  have hh := H.hv.plane_set H.apart H.hn hij univ (fun l _ => he i j l)
  rw [card_univ] at hh; omega

theorem dependence {F : Fin 4 → I → ℝ} (hr : ∃ i j k, triple (y i) (y j) (y k) ≠ 0)
    (hf : ∀ j, Respects y (F j)) :
    ∃ d : Fin 4 → ℝ, (∃ j, 0 < d j) ∧ (∀ j, 0 ≤ d j) ∧
      ∀ l, Reflection.Balanced (fun j => d j*F j l) := by
  obtain ⟨u,v,w,hd⟩ := hr
  let a : Fin 3 → I := ![u,v,w]
  let M (i : Fin 4) (j : Fin 3) := F i (a j)
  have hn : ¬LinearIndependent ℝ M := by
    intro e
    have := e.fintype_card_le_finrank
    simp at this
  obtain ⟨d,hh,i,hi⟩ := Fintype.not_linearIndependent_iff.mp hn
  have eq (m) : ∑ j, d j*F j (a m) = 0 := by
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,M] using congrFun hh m
  refine ⟨fun j => |d j|,⟨i,abs_pos.mpr hi⟩,fun j => abs_nonneg _,fun l j => ?_⟩
  obtain ⟨r,s,t,he⟩ := resolve_three hd (y l)
  have zero : ∑ j, d j*F j l = 0 := by
    simp_rw [fun j => (hf j).frame he,mul_add,mul_left_comm (d _) r,
      mul_left_comm (d _) s,mul_left_comm (d _) t,sum_add_distrib,← mul_sum]
    rw [show ∑ j, d j*F j u = 0 from eq 0,show ∑ j, d j*F j v = 0 from eq 1,
      show ∑ j, d j*F j w = 0 from eq 2]; ring
  rw [← sum_erase_add _ _ (mem_univ j)] at zero
  have hh := abs_sum_le_sum_abs (fun j => d j*F j l) (univ.erase j)
  rw [eq_neg_of_add_eq_zero_left zero,abs_neg] at hh
  simpa only [abs_mul,abs_abs] using hh

theorem Tight.reflect (H : Tight y w c A)
    {B : Fin 4 → Fin 4 → ℝ} {s : ℝ} (h : Rows B s)
    {T : Fin 4 → I → ℝ} {Z : Fin 4 → I → ℤ}
    (ht : ∀ i, Witness y w (T i) (Z i)) {base : Fin 4} (hi : ∀ m, 0 < T base m)
    (hd : Function.Injective (fun i => eval y (Z i))) :
    ∃ i, OpenCounts y w (fun m => row B (fun j => T j m) i) := by
  classical
  by_contra! he
  choose F hf hn hv using fun i => separate_counts (fun m => (H.hw m).1) (he i)
  obtain ⟨d,⟨i,di⟩,hpos,hbal⟩ := dependence H.rank hf
  let g (m) (i) := d i*F i m
  let R (m) (i) := row B (fun j => T j m) i
  have le i : ∑ m, w m*max (g m i) 0 ≤ ∑ m, R m i*g m i := by
    have hh := mul_le_mul_of_nonneg_left (hv i) (hpos i)
    simp only [mul_sum,mul_left_comm (d i) (w _),mul_left_comm (d i) (row ..),
      mul_max_of_nonneg _ _ (hpos i),mul_zero] at hh
    exact hh
  have sum := sum_le_sum (s := univ) (fun i _ => le i)
  rw [sum_comm,sum_comm (f := fun i m => R m i*g m i)] at sum
  have under (m) (i) := ((ht i).lift (fun l => (H.hw l).1)).1 m
  have bound m : ∑ j, R m j*g m j ≤ ∑ j, w m*max (g m j) 0 :=
    h.support (fun i => ⟨(under m i).1,(under m i).2.le⟩) (hbal m)
  have eq m : ∑ j, w m*max (g m j) 0 ≤ ∑ j, R m j*g m j := by
    by_contra! hx
    exact sum.not_gt (sum_lt_sum (fun l _ => bound l) ⟨_,mem_univ m,hx⟩)
  have vanish m := h.vanish (under m) (hbal m) (eq m)
  have zero (k : Fin 4) (hk : k ≠ base) : d k = 0 := by
    by_contra hne
    have pos := (hpos k).lt_of_ne (Ne.symm hne)
    have cut : Cut y (-F k) := by
      refine ⟨fun v he => by simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,hf k v he,neg_zero],
        neg_ne_zero.mpr (hn k),fun m => neg_nonneg.mpr ?_⟩
      exact nonpos_of_mul_nonpos_right ((vanish m).1 k) pos
    have zz (j : Fin 4) (hj : j ≠ base) (hne' : k ≠ j) : ∑ m, T j m*(-F k) m = 0 := by
      apply (cut.at_zero (ht j)).mpr
      intro m hm
      have hh := (vanish m).2 base j k hj.symm hk hne' (hi m) hm
      simp [(mul_eq_zero.mp hh).resolve_left hne]
    obtain ⟨j,l,hj,hl,hkj,hkl,hjl⟩ :
        ∃ j l : Fin 4, j ≠ base ∧ l ≠ base ∧ k ≠ j ∧ k ≠ l ∧ j ≠ l := by
      revert hk; fin_cases k <;> fin_cases base <;> decide
    exact hjl (hd (H.unique cut.law cut.ne cut.pos (ht j) (ht l) (zz j hj hkj) (zz l hl hkl)))
  have nz : i = base := by_contra fun e => di.ne' (zero _ e)
  subst i
  apply hn base
  funext m
  have hh := hbal m base
  rw [sum_eq_zero (fun j hj => by dsimp only; rw [zero j (mem_erase.mp hj).1,zero_mul,abs_zero])] at hh
  exact (mul_eq_zero.mp (abs_nonpos_iff.mp hh)).resolve_left di.ne'

end UniformCount.Columns
