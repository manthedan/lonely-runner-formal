module

public import RankThree.BooleanBinomial
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Tactic.Ring

/-! Top Boolean coefficients of products of two binomial functions. Pascal's
rule in each coordinate gives the two terms of polynomial multiplication.
The formula works in characteristic p even for orders exceeding p. -/

public section
namespace RankThree
open Finset Polynomial

variable {ι : Type} {p : ℕ} (a b : ι → ℕ) (S : Finset ι)

private def delta (m n s t : ℕ) : ZMod p :=
  ∑ U ∈ S.powerset, (-1 : ZMod p)^U.card *
    ((((∑ i ∈ U, a i) + s).choose m : ℕ) : ZMod p) *
    ((((∑ i ∈ U, b i) + t).choose n : ℕ) : ZMod p)

private theorem delta_insert [DecidableEq ι] {i : ι} (hi : i ∉ S) (m n s t : ℕ) :
    delta a b (insert i S) m n s t = (delta a b S m n s t : ZMod p) -
      delta a b S m n (s + a i) (t + b i) := by
  unfold delta
  rw [sum_powerset_insert hi, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro U hU
  have hn : i ∉ U := fun h => hi (mem_powerset.mp hU h)
  rw [sum_insert hn, sum_insert hn, card_insert_of_notMem hn, pow_succ,
    add_comm (a i), add_comm (b i), add_assoc, add_assoc, add_comm (a i), add_comm (b i)]
  ring

private theorem delta_step (m n s t : ℕ) :
    delta a b S (m+1) n (s+1) t =
      (delta a b S (m+1) n s t : ZMod p) + delta a b S m n s t ∧
    delta a b S m (n+1) s (t+1) =
      (delta a b S m (n+1) s t : ZMod p) + delta a b S m n s t := by
  unfold delta
  constructor <;> rw [← sum_add_distrib] <;> apply sum_congr rfl <;> intro U hU <;>
    rw [← Nat.add_assoc _ _ 1, Nat.choose_succ_succ, Nat.cast_add] <;> ring

private theorem walk (f : ℕ → ZMod p) (g : ZMod p) (h : ∀ s, f (s+1) = f s + g)
    (s r : ℕ) : f (s+r) = f s + r*g := by
  induction r with
  | zero => simp
  | succ r ih => rw [← Nat.add_assoc, h, ih, Nat.cast_succ]; ring

private theorem top_degree (p : ℕ) [NeZero p] [Nontrivial (ZMod p)] :
    (∏ i ∈ S, (C (a i : ZMod p) * X + C (b i : ZMod p))).natDegree ≤ S.card := by
  apply (natDegree_prod_le _ _).trans
  have h (i : ι) : (C (a i : ZMod p) * X + C (b i : ZMod p)).natDegree ≤ 1 := by
    apply (natDegree_add_le _ _).trans
    exact max_le ((natDegree_C_mul_le _ _).trans natDegree_X.le) (by simp)
  simpa using sum_le_card_nsmul S _ 1 (fun i _ => h i)

theorem top_choose [Fact p.Prime] (m n s t : ℕ) (h : m+n = S.card) :
    ∑ U ∈ S.powerset, (-1 : ZMod p)^U.card *
      ((((∑ i ∈ U, a i) + s).choose m : ℕ) : ZMod p) *
      ((((∑ i ∈ U, b i) + t).choose n : ℕ) : ZMod p) =
      (-1 : ZMod p)^S.card *
        (∏ i ∈ S, (C (a i : ZMod p) * X + C (b i : ZMod p))).coeff m := by
  classical
  change delta a b S m n s t = _
  induction S using Finset.induction_on generalizing m n s t with
  | empty =>
    rw [card_empty] at h
    simp [delta, show m = 0 by omega, show n = 0 by omega]
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at h
    let P := ∏ j ∈ S, (C (a j : ZMod p) * X + C (b j : ZMod p))
    let z := (-1 : ZMod p)^S.card
    have h1 : delta a b S m n (s+a i) t =
        (delta a b S m n s t : ZMod p) + (a i : ZMod p) * (z * (X * P).coeff m) := by
      cases m with
      | zero => simp [delta]
      | succ m =>
        rw [coeff_X_mul]
        apply walk (fun r => delta a b S (m+1) n r t)
        intro r
        rw [(delta_step a b S m n r t).1, ih m n r t (by omega)]
    have h2 : delta a b S m n (s+a i) (t+b i) =
        (delta a b S m n (s+a i) t : ZMod p) + (b i : ZMod p) * (z * P.coeff m) := by
      cases n with
      | zero =>
        have hz : P.coeff m = 0 := coeff_eq_zero_of_natDegree_lt
          ((top_degree a b S p).trans_lt (by omega))
        simp [delta, hz]
      | succ n =>
        apply walk (fun r => delta a b S m (n+1) (s+a i) r)
        intro r
        rw [(delta_step a b S m n (s+a i) r).2, ih m n (s+a i) r (by omega)]
    rw [delta_insert a b S hi, h2, h1, prod_insert hi, card_insert_of_notMem hi, pow_succ,
      add_mul, mul_assoc (C _) X, coeff_add, coeff_C_mul, coeff_C_mul]
    unfold z P
    ring

end RankThree
