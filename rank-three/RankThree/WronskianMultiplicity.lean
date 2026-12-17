module

public import RankThree.WronskianTail
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A vanishing Wronskian identifies the two multiplicities modulo p.
Comparing the total multiplicity of the roots avoids passage to a
rational function in lowest terms. -/

public section
namespace RankThree.Wronskian
open Finset Polynomial

variable {K ι : Type} [Field K]

private theorem derivative_factor (a : K) (n : ℕ) (P : K[X]) :
    (X - C a) * derivative ((X - C a)^n * P) =
      (X - C a)^n * (C (n : K) * P + (X - C a) * derivative P) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_mul, derivative_pow, derivative_X_sub_C, Nat.succ_sub_one, pow_succ]
    ring

theorem multiplicity_cast {F G : K[X]} (hF : F ≠ 0) (hG : G ≠ 0)
    (hw : derivative F * G = F * derivative G) (a : K) :
    (F.rootMultiplicity a : K) = (G.rootMultiplicity a : K) := by
  obtain ⟨U, hu, hu'⟩ := F.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hF a
  obtain ⟨V, hv, hv'⟩ := G.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hG a
  have hu₀ : U.eval a ≠ 0 := fun h => hu' (dvd_iff_isRoot.mpr h)
  have hv₀ : V.eval a ≠ 0 := fun h => hv' (dvd_iff_isRoot.mpr h)
  let m := F.rootMultiplicity a
  let n := G.rootMultiplicity a
  let L := X - C a
  have hL : L ≠ 0 := (monic_X_sub_C a).ne_zero
  have he : (C (m : K) * U + L * derivative U) * V =
      U * (C (n : K) * V + L * derivative V) := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero m hL) (pow_ne_zero n hL))
    calc
      _ = (L^m * (C (m : K) * U + L * derivative U)) * (L^n * V) := by ring
      _ = (L * derivative F) * G := by rw [← derivative_factor a, ← hu, ← hv]
      _ = F * (L * derivative G) := by rw [mul_assoc, hw]; ring
      _ = (L^m * U) * (L^n * (C (n : K) * V + L * derivative V)) := by
        rw [← derivative_factor a, ← hu, ← hv]
      _ = _ := by ring
  have h := congrArg (eval a) he
  simp only [L, eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero] at h
  rw [← mul_assoc, mul_comm (U.eval a)] at h
  exact mul_right_cancel₀ hu₀ (mul_right_cancel₀ hv₀ h)

variable [DecidableEq ι]

theorem product_multiplicity (s : Finset ι) (c : ι → K) [DecidableEq K] (a : K) :
    (∏ i ∈ s, (X - C (c i))).rootMultiplicity a = (s.filter fun i => c i = a).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hne : (X - C (c i)) * ∏ j ∈ s, (X - C (c j)) ≠ 0 :=
      mul_ne_zero (monic_X_sub_C _).ne_zero (prod_ne_zero_iff.mpr fun j _ => (monic_X_sub_C _).ne_zero)
    rw [prod_insert hi, rootMultiplicity_mul hne, rootMultiplicity_X_sub_C, ih, filter_insert]
    by_cases he : c i = a
    · rw [ite_eq_left he, card_insert_of_notMem (by simp [hi]), ite_eq_left he.symm, Nat.add_comm]
    · rw [ite_eq_right he, ite_eq_right (Ne.symm he), zero_add]

variable {p : ℕ} [Fact p.Prime]

/-- The upper part has total multiplicity at most |s|−n, and each positive
multiplicity in the original product is matched by a positive, congruent one. -/
theorem multiplicity_budget (s : Finset ι) (c : ι → ZMod p) {n : ℕ} (hn : 0 < n)
    (hchar : (n : ZMod p) = 0) (hs : n ≤ s.card)
    (h : ∀ i ∈ s, (∏ j ∈ s.erase i, (X - C (c j))).coeff (n-1) = 0) :
    ∃ m : ZMod p → ℕ, (∑ a, m a) ≤ s.card - n ∧
      ∀ a, let r := (s.filter fun i => c i = a).card
           r ≡ m a [MOD p] ∧ (0 < r → 0 < m a) := by
  let F := ∏ i ∈ s, (X - C (c i))
  let G := upper n F
  have hF : F ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => (monic_X_sub_C _).ne_zero
  have hd : F.natDegree = s.card := by
    unfold F
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (c i))]
    simp
  have hG : G ≠ 0 := upper_nonzero (by rw [hd]; exact hs) hF
  refine ⟨fun a => G.rootMultiplicity a, ?_, ?_⟩
  · have hsum := Multiset.sum_count_eq_card (s := univ) (m := G.roots)
      (fun a _ => mem_univ a)
    simp only [count_roots] at hsum
    rw [hsum, ← hd, ← upper_degree]
    exact card_roots' G
  · intro a
    dsimp only
    constructor
    · apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      rw [← product_multiplicity]
      exact multiplicity_cast hF hG (product_wronskian s c hn hchar hs h) a
    · intro hr
      obtain ⟨i, hi⟩ := card_pos.mp hr
      obtain ⟨his, rfl⟩ := mem_filter.mp hi
      exact (rootMultiplicity_pos hG).mpr (product_upper_zero s c hn h his)

end RankThree.Wronskian
