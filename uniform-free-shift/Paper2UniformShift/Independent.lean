module

public import Paper2UniformShift.Baseline
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

/-! # Affinely independent vectors

Runners with affinely independent velocity vectors can all be brought to one point of the circle, so
their separation is `1 / 2`. For three vectors this is the non-collinear case of Theorem 1.3 with
`k = 3`. -/

@[expose] public section
noncomputable section

namespace Paper2

/-- An integer vector as a real vector. -/
def realVec {r : ℕ} (u : Fin r → ℤ) : Fin r → ℝ := fun j => u j

/-- Affinely independent vectors have the largest possible separation. -/
theorem GammaRank_eq_half {r : ℕ} {V : Finset (Fin r → ℤ)} (hV : V.Nonempty)
    (h : AffineIndependent ℝ fun u : V => realVec u.1) : GammaRank V = 1 / 2 := by
  have : Nonempty V := hV.to_subtype
  obtain ⟨u₀⟩ := id this
  refine le_antisymm (freeSep_le_half _) (le_freeSep fun α => ?_)
  choose a ha using fun i => QuotientAddGroup.mk_surjective (α i)
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ u₀] at h
  obtain ⟨t, ht⟩ := LinearIndependent.mulVec_surjective
    (M := Matrix.of fun i : {x : V // x ≠ u₀} => realVec i.1.1 - realVec u₀.1) h
    fun i => a u₀ - a i.1
  have h1 : ∀ u : V, a u + ∑ j, (u.1 j : ℝ) * t j = a u₀ + ∑ j, (u₀.1 j : ℝ) * t j := by
    intro u
    by_cases hu : u = u₀
    · rw [hu]
    have h2 : ∑ j, ((u.1 j : ℝ) - u₀.1 j) * t j = a u₀ - a u := congrFun ht ⟨u, hu⟩
    simp only [sub_mul, Finset.sum_sub_distrib] at h2
    linarith
  refine ⟨((1 / 2 - (a u₀ + ∑ j, (u₀.1 j : ℝ) * t j) : ℝ) : Circ), fun j => ((t j : ℝ) : Circ),
    fun u => ?_⟩
  have h3 : ((1 / 2 - (a u₀ + ∑ j, (u₀.1 j : ℝ) * t j) : ℝ) : Circ) + α u +
      ∑ j, u.1 j • ((t j : ℝ) : Circ) = ((1 / 2 : ℝ) : Circ) := by
    have h4 : ∑ j, u.1 j • ((t j : ℝ) : Circ) = ((∑ j, (u.1 j : ℝ) * t j : ℝ) : Circ) := by
      rw [← QuotientAddGroup.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; rfl
    rw [h4, ← ha u]
    change _ + ((a u : ℝ) : Circ) + _ = _
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    congr 1
    linarith [h1 u]
  rw [h3, UnitAddCircle.norm_eq]
  norm_num

/-- **Theorem 1.3, non-collinear triples.** `3 Γ(V) = 3 / 2` for three vectors that are not on a line. -/
theorem noncollinear_three {r : ℕ} {V : Finset (Fin r → ℤ)} (hV : V.card = 3)
    (h : ¬Collinear ℝ (realVec '' (V : Set (Fin r → ℤ)))) : 3 * GammaRank V = 3 / 2 := by
  have e : Fin 3 ≃ V := (Finset.equivFinOfCardEq hV).symm
  have h1 : Set.range ((fun u : V => realVec u.1) ∘ e) = realVec '' (V : Set (Fin r → ℤ)) := by
    rw [e.surjective.range_comp]
    ext x; simp
  rw [← h1, ← affineIndependent_iff_not_collinear, affineIndependent_equiv] at h
  rw [GammaRank_eq_half (Finset.card_pos.1 (by omega)) h]
  norm_num

end Paper2
