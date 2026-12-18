module

public import UniformCount.PlanarSlack
public import UniformCount.NormalizedCase
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A finite mesh in place of diagonal subsequences. After the tail
cutoff, subtract at least one mesh step on every retained type, to
absorb the error in the bound on the zero column. -/

@[expose] public section
namespace UniformCount.Planar
open Finset Width Columns

def diamondBox (R : ℕ) : Finset Point :=
  Icc (-(R:ℤ)) R ×ˢ Icc (-(R:ℤ)) R

abbrev Cell := Point × ℕ

noncomputable def grid (R : ℕ) (C η : ℝ) : Finset Cell :=
  diamondBox R ×ˢ range (⌊C/η⌋₊ + 1)

def vector (E : Finset Cell) (i : E) : Point := i.val.1
def weight (η : ℝ) (E : Finset Cell) (i : E) : ℝ := i.val.2*η

variable {I : Type} [Fintype I] {R : ℕ} {C η : ℝ}

theorem prune (v : I → Point) (r : I → ℝ) (hinj : Function.Injective v)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ C) (hη : 0 < η)
    (R : ℕ) :
    ∃ E ⊆ grid R C η, ∃ f : E → I, Function.Injective f ∧
      (∀ i, v (f i) = vector E i) ∧
      (∀ i, 0 < weight η E i ∧ weight η E i + η ≤ r (f i)) ∧
      (∑ i ∈ univ.filter (fun i => (v i).1.natAbs+(v i).2.natAbs ≤ R), r i)
        ≤ (∑ i, weight η E i) + (diamondBox R).card*(2*η) := by
  classical
  let T := univ.filter fun i => (v i).1.natAbs+(v i).2.natAbs ≤ R
  let k i := ⌊r i/η⌋₊ - 1
  let g i := (v i,k i)
  have hg : Function.Injective g := fun _ _ he => hinj (congrArg Prod.fst he)
  let S := T.filter fun i => 0 < k i
  let E := S.image g
  have mem (i) (hi : i ∈ T) : v i ∈ diamondBox R := by
    have := (mem_filter.mp hi).2
    exact mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  have hE : E ⊆ grid R C η := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hl := Nat.floor_mono (div_le_div_of_nonneg_right (hr i).2 hη.le)
    exact mem_product.mpr ⟨mem i (mem_filter.mp hi).1,mem_range.mpr
      (show k i < ⌊C/η⌋₊+1 by unfold k; omega)⟩
  have pick (x : E) : ∃ i ∈ S, g i = x.val := mem_image.mp x.property
  choose f hf he using pick
  refine ⟨E,hE,f,fun i j h => Subtype.ext (by rw [← he,← he,h]),
    fun i => congrArg Prod.fst (he i),fun i => ?_,?_⟩
  · have hi := (mem_filter.mp (hf i)).2
    have hl := (le_div_iff₀ hη).mp (Nat.floor_le (div_nonneg (hr (f i)).1 hη.le))
    change 0 < (i.val.2:ℝ)*η ∧ (i.val.2:ℝ)*η+η ≤ _
    rw [← he]; change 0 < (k (f i):ℝ)*η ∧ (k (f i):ℝ)*η+η ≤ _
    have h1 : (k (f i):ℝ)+1 = ⌊r (f i)/η⌋₊ := by
      exact_mod_cast (show k (f i)+1 = ⌊r (f i)/η⌋₊ by unfold k at *; omega)
    exact ⟨mul_pos (Nat.cast_pos.mpr hi) hη,by rw [← h1] at hl; linarith⟩
  have heq : (∑ i, weight η E i) = ∑ i ∈ T, (k i:ℝ)*η := by
    rw [show (∑ i, weight η E i) = ∑ i ∈ E, (i.2:ℝ)*η from
      sum_coe_sort E (fun i => (i.2:ℝ)*η),sum_image hg.injOn]
    apply sum_subset (filter_subset ..)
    intro i hi hi'
    have hz : k i = 0 := Nat.eq_zero_of_not_pos fun h => hi' (mem_filter.mpr ⟨hi,h⟩)
    simp [g,hz]
  have bound : T.card ≤ (diamondBox R).card :=
    card_le_card_of_injOn v mem hinj.injOn
  have hi (i) : r i ≤ (k i:ℝ)*η+2*η := by
    have hl := (div_lt_iff₀ hη).mp (Nat.lt_floor_add_one (r i/η))
    have hh : (⌊r i/η⌋₊:ℝ) ≤ k i + (1:ℝ) := by
      exact_mod_cast (show ⌊r i/η⌋₊ ≤ k i + 1 by unfold k; omega)
    nlinarith
  rw [heq]
  apply (sum_le_sum (s := T) fun i _ => hi i).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bound) (by positivity))

theorem grid_slack (R : ℕ) (C η : ℝ) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ E ⊆ grid R C η,
    (∀ e, ∃ i, Y (vector E) e i ≠ 0) →
    ∀ (I : Type) [Fintype I] (v : I → Point) (r : I → ℝ) (f : E → I),
    Function.Injective f → (∀ i, v (f i) = vector E i) →
    (∀ i, weight η E i ≤ r (f i)) → (∀ i, 0 ≤ r i ∧ r i ≤ C) →
    |dot r (fun i => (v i).1)| ≤ C → |dot r (fun i => (v i).2)| ≤ C →
    ∀ p, Open (weight η E) (fun i => (vector E i).1) (fun i => (vector E i).2) p →
    ∃ t, (∀ i, r i ≤ L*t i ∧ r i ≤ L*(r i-t i)) ∧
      Site (fun i => (v i).1) (fun i => (v i).2) t p := by
  classical
  choose N hN using fun E => slack (vector E) (weight η E) C
  exact ⟨(grid R C η).powerset.sup N, fun L hL E hE =>
    hN E L ((le_sup (f := N) (mem_powerset.mpr hE)).trans hL)⟩

end UniformCount.Planar
