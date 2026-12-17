module

public import RankThree.Alternating
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Ring

/-! Split off one line in the two-dimensional quotient.
The inside sum takes a finite difference for each position on the line. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] {p : ℕ}
  [Fact p.Prime] [Module (ZMod p) G]

theorem powerset_split_sum {R : Type} [AddCommMonoid R] (S T : Finset ι)
    (hst : Disjoint S T) (f : Finset ι → R) :
    ∑ I ∈ (S ∪ T).powerset, f I =
      ∑ J ∈ T.powerset, ∑ U ∈ S.powerset, f (U ∪ J) := by
  rw [← sum_product T.powerset S.powerset (fun z => f (z.2 ∪ z.1))]
  refine sum_bij' (fun I _ => (I ∩ T, I ∩ S)) (fun z _ => z.2 ∪ z.1) ?_ ?_ ?_ ?_ ?_
  · intro I _
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right, mem_powerset.mpr inter_subset_right⟩
  · rintro ⟨J,U⟩ h
    obtain ⟨hJ,hU⟩ := mem_product.mp h
    exact mem_powerset.mpr (union_subset_union (mem_powerset.mp hU) (mem_powerset.mp hJ))
  · intro I hi
    exact (inter_union_distrib_left I S T).symm.trans (inter_eq_left.mpr (mem_powerset.mp hi))
  · rintro ⟨J,U⟩ h
    obtain ⟨hJ,hU⟩ := mem_product.mp h
    have hj := mem_powerset.mp hJ
    have hu := mem_powerset.mp hU
    have hj' := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hj hst.symm)
    have hu' := disjoint_iff_inter_eq_empty.mp (disjoint_of_subset_left hu hst)
    simp only [union_inter_distrib_right, hj', hu', inter_eq_left.mpr hj,
      inter_eq_left.mpr hu, empty_union, union_empty]
  · intro I hi
    dsimp only
    rw [← inter_union_distrib_left, inter_eq_left.mpr (mem_powerset.mp hi)]

/-- Detect membership in W by one linear equation inside V. -/
theorem separating_line (W V : Submodule (ZMod p) G)
    (hw : finrank (ZMod p) W = 1) (hv : finrank (ZMod p) V = 2) (hwv : W ≤ V) :
    ∃ l : G →ₗ[ZMod p] ZMod p, ∀ x, x ∈ W ↔ x ∈ V ∧ l x = 0 := by
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ V, x ∉ W := by
    by_contra! h
    have h' : W = V := le_antisymm hwv h
    rw [h'] at hw
    omega
  obtain ⟨l, hl, h₀⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx' inferInstance
  have hin : W ≤ V ⊓ LinearMap.ker l := by
    refine le_inf hwv ?_
    intro z hz
    apply LinearMap.mem_ker.mpr
    rw [← Submodule.mem_bot (R := ZMod p), ← h₀]
    exact Submodule.mem_map.mpr ⟨z, hz, rfl⟩
  have hlt : V ⊓ LinearMap.ker l < V := by
    exact lt_of_le_not_ge inf_le_left fun h => hl (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (h hx)).2)
  have := Submodule.finrank_lt_finrank_of_lt hlt
  have he := Submodule.eq_of_le_of_finrank_le hin (by omega)
  refine ⟨l, fun z => ?_⟩
  rw [he, Submodule.mem_inf, LinearMap.mem_ker]

theorem split_cancel (W V : Submodule (ZMod p) G) (_hd : finrank (ZMod p) G = 3)
    (hw : finrank (ZMod p) W = 1) (hv : finrank (ZMod p) V = 2) (hwv : W ≤ V)
    (S T : Finset ι) (hst : Disjoint S T) (y : ι → G) (hy : ∀ i ∈ S, y i ∈ V)
    (f : Finset ι → ℤ) (x : ι → ℤ) (g : Finset ι → ℤ)
    (hsplit : ∀ U ⊆ S, ∀ J ⊆ T, ∑ i ∈ U ∪ J, y i ∈ W →
      f (U ∪ J) = (∑ i ∈ U, x i) + g J)
    (d : ℕ) (F : G × ℤ → ZMod p) (hF : DiffDegree d F) (hT : d + 2*(p-1) < (S ∪ T).card)
    (hcancel : ∀ (k : ℕ) (R : G × ℤ → ZMod p), DiffDegree k R → k + (p-1) < T.card →
      ∑ J ∈ T.powerset, (if (∑ i ∈ J, y i) ∈ V then
        (-1 : ZMod p)^J.card * R (∑ i ∈ J, y i, g J) else 0) = 0) :
    ∑ J ∈ (S ∪ T).powerset, (if (∑ i ∈ J, y i) ∈ W then
      (-1 : ZMod p)^J.card * F (∑ i ∈ J, y i, f J) else 0) = 0 := by
  obtain ⟨l, hl⟩ := separating_line W V hw hv hwv
  let a := fun i => (y i, x i)
  let b := fun J : Finset ι => (∑ i ∈ J, y i, g J)
  let w := fun J : Finset ι =>
    if (∑ i ∈ J, y i) ∈ V then (-1 : ZMod p)^J.card else 0
  have hr : p-1+d < T.card - (p-1) + S.card := by
    rw [card_union_of_disjoint hst] at hT
    omega
  have htest := hF.restrict_zero (l.toAddMonoidHom.comp (AddMonoidHom.fst G ℤ))
  have hh := transfer_alternating a S T.powerset w b htest hr (by
    intro k R hR hk
    simpa only [w, b, ite_mul, zero_mul] using hcancel k R hR (by omega))
  rw [powerset_split_sum S T hst]
  refine Eq.trans (sum_congr rfl ?_) hh
  intro J hJ
  rw [mul_sum]
  apply sum_congr rfl
  intro U hU
  have hu := mem_powerset.mp hU
  have hj := mem_powerset.mp hJ
  have hdis := hst.mono hu hj
  have hm : (∑ i ∈ U, y i) ∈ V := V.sum_mem fun i hi => hy i (hu hi)
  have he : (∑ i ∈ U ∪ J, y i) ∈ W ↔
      (∑ i ∈ J, y i) ∈ V ∧ l ((∑ i ∈ U, y i) + ∑ i ∈ J, y i) = 0 := by
    rw [sum_union hdis, hl, V.add_mem_iff_right hm]
  have hp : (∑ i ∈ U, a i) + b J =
      ((∑ i ∈ U, y i) + ∑ i ∈ J, y i, (∑ i ∈ U, x i) + g J) := by
    ext <;> simp [a, b, Prod.fst_sum, Prod.snd_sum]
  rw [hp]
  simp only [w, AddMonoidHom.comp_apply, AddMonoidHom.fst_apply,
    LinearMap.toAddMonoidHom_coe]
  by_cases hz : (∑ i ∈ U ∪ J, y i) ∈ W
  · obtain ⟨h₁,h₂⟩ := he.mp hz
    rw [ite_eq_left hz, ite_eq_left h₁, ite_eq_left h₂, hsplit U hu J hj hz,
      card_union_of_disjoint hdis, sum_union hdis, pow_add]
    ring
  · rw [ite_eq_right hz]
    by_cases hv' : (∑ i ∈ J, y i) ∈ V
    · have hl' := fun h => hz (he.mpr ⟨hv', h⟩)
      rw [ite_eq_right hl', mul_zero, mul_zero]
    · rw [ite_eq_right hv', zero_mul]

end RankThree
