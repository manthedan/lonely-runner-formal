module

public import UniformCount.AxisExclude
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Global compression keeps a budget on each original face. A point
counts towards the budget of a set of columns if every nonnegative
representation of it uses only those columns. -/

@[expose] public section
noncomputable section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u a : J → ℝ} {x : XYZ}

def Realizes (y : I → XYZ) (t : I → ℝ) (x : XYZ) :=
  (∀ i, 0 ≤ t i) ∧ ∀ l, ∑ i, t i*y i l = (x l:ℝ)

def InHull (y : I → XYZ) (x : XYZ) := ∃ t, Realizes y t x ∧ (∑ i, t i) ≤ 1

def Only (y : I → XYZ) (S : Finset I) (x : XYZ) :=
  ∀ t, Realizes y t x → Confined S t

def Charges (y : I → XYZ) (w : I → ℝ) (v : J → XYZ) (u : J → ℝ) :=
  ∀ (S : Finset I) (T : Finset J), (∀ j ∈ T, Only y S (v j)) → ∑ j ∈ T, u j ≤ ∑ i ∈ S, w i

theorem realizes_self (y : I → XYZ) [DecidableEq I] (i : I) : Realizes y (Pi.single i 1) (y i) := by
  refine ⟨fun j => ?_,fun l => by simp [Pi.single_apply,ite_mul]⟩
  simp only [Pi.single_apply]; split <;> norm_num

theorem Realizes.combine {f : J → I → ℝ} (ha : Realizes v a x) (hf : ∀ j, Realizes y (f j) (v j)) :
    Realizes y (fun i => ∑ j, a j*f j i) x := by
  refine ⟨fun i => sum_nonneg fun j _ => mul_nonneg (ha.1 j) ((hf j).1 i),fun l => ?_⟩
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,fun j => (hf j).2 l,ha.2]

theorem InHull.combine (ha : Realizes v a x) (hs : (∑ j, a j) ≤ 1)
    (hv : ∀ j, InHull y (v j)) : InHull y x := by
  choose f hf hm using hv
  refine ⟨_,ha.combine hf,?_⟩
  rw [sum_comm]
  exact (sum_le_sum fun j _ => by rw [← mul_sum]; exact mul_le_of_le_one_right (ha.1 j) (hm j)).trans hs

theorem Only.member {S : Finset I} (hv : ∀ j, InHull y (v j)) (h : Only y S x)
    (ha : Realizes v a x) {j} (hj : 0 < a j) : Only y S (v j) := by
  classical
  intro t ht i hi
  choose f hf hm using hv
  let g := Function.update f j t
  have hg (l) : Realizes y (g l) (v l) := by
    by_cases e : l = j
    · simpa [g,e] using ht
    simpa [g,e] using hf l
  have eq := h _ (ha.combine hg) i hi
  have le := single_le_sum (s := univ) (f := fun l => a l*g l i)
    (fun l _ => mul_nonneg (ha.1 l) ((hg l).1 i)) (mem_univ j)
  rw [eq,show g j = t by simp [g]] at le
  exact le_antisymm (nonpos_of_mul_nonpos_right le hj) (ht.1 i)

omit [Fintype J] in
theorem charges_closed (y : I → XYZ) (w : I → ℝ) (v : J → XYZ) :
    IsClosed {u | Charges y w v u} := by
  simp only [Charges,Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun T => isClosed_iInter fun _ =>
    isClosed_le (continuous_finsetSum T fun j _ => continuous_apply _) continuous_const

theorem charges_self (hw : ∀ i, 0 < w i) (f : I → J) (he : ∀ i, v (f i) = y i) :
    ∃ u, (∀ j, 0 ≤ u j) ∧ (∑ j, u j) = (∑ i, w i) ∧ Transfer y w v u ∧ Charges y w v u := by
  classical
  obtain ⟨hu,hm,hp⟩ := fiber_transfer hw f he
  let b j := ∑ i ∈ univ.filter (fun i => f i = j), w i
  have sum (T : Finset J) : ∑ j ∈ T, b j = ∑ i ∈ univ.filter (fun i => f i ∈ T), w i := by
    simp only [b,sum_filter]
    rw [sum_comm]
    simp
  refine ⟨b,hu,hm,hp,fun S T ht => ?_⟩
  rw [sum]
  refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun i _ _ => (hw i).le)
  have h := ht _ (mem_filter.mp hi).2
  rw [he] at h
  exact (h _ (realizes_self y i)).mem (by simp)


theorem Charges.move [DecidableEq J] (hc : Charges y w v u) (hv : ∀ j, InHull y (v j))
    (d : J) (ha : Realizes v a (v d)) {b : ℝ} (hb : 0 < b) (hf : ∀ j, b*a j ≤ u j) :
    Charges y w v (fun j => u j-b*a j+if j = d then b*(∑ l, a l) else 0) := by
  classical
  intro S T ht
  let U := univ.filter fun j => Only y S (v j)
  have sub : T ⊆ U := fun j hj => mem_filter.mpr ⟨mem_univ _,ht j hj⟩
  refine (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => add_nonneg (sub_nonneg.mpr (hf j))
    (by split; exact mul_nonneg hb.le (sum_nonneg fun l _ => ha.1 _); exact le_rfl))).trans ?_
  rw [sum_add_distrib,sum_sub_distrib,sum_ite_eq',← mul_sum]
  apply le_trans _ (hc S U (fun j hj => (mem_filter.mp hj).2))
  split
  next h =>
    have he : (∑ j ∈ U, a j) = ∑ j, a j := by
      apply sum_subset (subset_univ U)
      intro j _ hj
      by_contra hn
      have ev : Only y S (v d) := (mem_filter.mp h).2
      exact hj (mem_filter.mpr ⟨mem_univ _,ev.member hv ha ((ha.1 j).lt_of_ne (Ne.symm hn))⟩)
    rw [he]; linarith
  rw [add_zero]
  exact sub_le_self _ (mul_nonneg hb.le (sum_nonneg fun j _ => ha.1 _))

theorem Transfer.decrease {b : J → ℝ} (h : Transfer y w v u) (he : ∀ j, b j ≤ u j) :
    Transfer y w v b :=
  fun t ht => h t fun i => ⟨(ht i).1,fun e => ((ht i).2 e).trans_le (he i)⟩

omit [Fintype J] in
theorem Charges.decrease {b : J → ℝ} (h : Charges y w v u) (he : ∀ j, b j ≤ u j) :
    Charges y w v b :=
  fun S T ht => (sum_le_sum fun j _ => he j).trans (h S T ht)

end UniformCount.Columns
