module

public import UniformCount.PlanarSurvivors
public import UniformCount.Horizontal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Realize the packet obstruction on the original positions. The moving
coordinates only detect cancellation, and need not label individual
positions by elements of the lifted quotient. -/

public section
namespace UniformCount.Planar
open Finset Width Row

variable {I P G : Type} [Fintype I] [DecidableEq P] [AddCommGroup G]
  {n p k D B : ℕ} {η δ : ℝ}

set_option maxHeartbeats 600000 in
theorem packet_bound (hp : p.Prime) (hn : n = p^k) (hη : 0 < η)
    (hD : (2*10^114+1:ℝ) ≤ η*D) (hb : D^2*B ≤ n)
    (a : P → G) (π : G →+ Cube n) (K : AddSubgroup G)
    (hsmall : Nat.card (K.map π) ≤ B*n) (hinj : ∀ g ∈ K, π g = 0 → g = 0)
    (hfree : ∀ T : Finset P, T.Nonempty → ∑ i ∈ T, a i ≠ 0)
    (E : I → Finset P) (hd : Pairwise (Function.onFun Disjoint E))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) (hfit : ∀ i, (n:ℝ)*w i ≤ (E i).card)
    (x y : I → ℤ) (v : P → Point) (hv : ∀ i, ∀ j ∈ E i, v j = (x i,y i))
    (hcancel : ∀ T ⊆ univ.biUnion E, ∑ i ∈ T, v i = 0 → ∑ i ∈ T, a i ∈ K)
    (hcost : (Fintype.card I:ℝ)*Fintype.card I + 1 ≤ (δ-η)*n)
    (R : ℝ) (hR : 0 < R) (hu : U w x y ≤ R) (hv' : V w x y ≤ R) :
    (∑ i ∈ zeros x y, w i)+(∑ i ∈ pos x y, w i)*(∑ i ∈ neg x y, w i)/R ≤ 1+δ := by
  classical
  by_contra! hbad
  let J := pos x y
  let L := neg x y
  let Z := zeros x y
  let S : Option (J ⊕ L) → Finset I
    | none => Z
    | some (.inl i) => {i.val}
    | some (.inr i) => {i.val}
  have dis : Pairwise (Function.onFun Disjoint S) := by
    rintro (_| (i|i)) (_| (j|j)) h <;>
      simp only [Function.onFun,S,disjoint_left,mem_singleton] <;>
      simp [J,L,Z,pos,neg,zeros] at * <;> grind
  let C i := (S i).biUnion E
  have hdis : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    exact (disjoint_biUnion_left ..).mpr fun u hu => (disjoint_biUnion_right ..).mpr
      fun z hz => hd (fun he => disjoint_left.mp (dis hij) hu (he.symm ▸ hz))
  have hs : univ.biUnion C ⊆ univ.biUnion E :=
    biUnion_subset.mpr fun i _ => biUnion_subset.mpr fun j _ => subset_biUnion_of_mem _ (mem_univ _)
  let r (i : J) := (x i).toNat
  let s (i : L) := (-x i).toNat
  have hj (i : J) : y i = 0 ∧ 0 < x i := (mem_filter.mp i.property).2
  have hl (i : L) : y i = 0 ∧ x i < 0 := (mem_filter.mp i.property).2
  have er (i : J) : (r i:ℤ) = x i := Int.toNat_of_nonneg (hj i).2.le
  have es (i : L) : (s i:ℤ) = -x i := Int.toNat_of_nonneg (neg_pos.mpr (hl i).2).le
  suffices ∃ T ⊆ univ.biUnion C, T.Nonempty ∧ ∑ j ∈ T, a j = 0 by
    obtain ⟨T,_,ht,he⟩ := this
    exact hfree T ht he
  apply horizontal_of_cancel hp hn hη hD hb a π K hsmall hinj C hdis v
    (fun T ht => hcancel T (ht.trans hs)) (1,0) r s
    (fun i => by have := hj i; unfold r; omega) (fun i => by have := hl i; unfold s; omega)
    _ _ _ (∑ i ∈ Z, w i) R (fun i => w i) (fun i => w i)
    (sum_nonneg fun i _ => (hw i).le) hR (fun i => (hw _).le) (fun i => (hw _).le)
  · change _ ≤ ((Z.biUnion E).card:ℝ)
    rw [card_biUnion (show (↑Z : Set I).PairwiseDisjoint E from fun _ _ _ _ h => hd h),
      mul_sum,Nat.cast_sum]
    exact sum_le_sum fun i _ => hfit i
  · intro i; simpa [C,S] using hfit i
  · intro i; simpa [C,S] using hfit i
  · have eq (i : J) : (r i:ℝ) = x i := by exact_mod_cast er i
    simp_rw [eq]; rw [sum_coe_sort J (fun i => w i * (x i:ℝ))]; exact hu
  · have eq (i : L) : (s i:ℝ) = -(x i:ℝ) := by exact_mod_cast es i
    simp_rw [eq]; rw [sum_coe_sort L (fun i => w i * -(x i:ℝ))]; exact hv'
  · rw [sum_coe_sort,sum_coe_sort,Fintype.card_coe,Fintype.card_coe]
    have hle : (J.card:ℝ)*L.card ≤ (Fintype.card I:ℝ)*Fintype.card I :=
      mul_le_mul (Nat.cast_le.mpr J.card_le_univ) (Nat.cast_le.mpr L.card_le_univ) (by positivity) (by positivity)
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (by rw [hn]; exact pow_pos hp.pos _)
    change (1:ℝ)+δ < (∑ i ∈ Z, w i)+(∑ i ∈ J, w i)*(∑ i ∈ L, w i)/R at hbad
    linarith [mul_lt_mul_of_pos_left hbad hn']
  · intro i hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    obtain ⟨hy,hx⟩ := (mem_filter.mp (show j ∈ Z from hj)).2
    rw [hv j i hij,hx,hy]; rfl
  · intro i j h
    rw [hv i j (by simpa [C,S] using h)]
    simp [er,(hj i).1]
  intro i j h
  rw [hv i j (by simpa [C,S] using h)]
  simp [es,(hl i).1]

end UniformCount.Planar
