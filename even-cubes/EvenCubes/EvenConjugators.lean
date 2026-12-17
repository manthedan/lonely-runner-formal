module

public import EvenCubes.Definitions

/-!
# Restricting a covering subgroup to the alternating group

A single odd permutation in the subgroup suffices to change the parity of
any conjugator. This allows restriction without doubling the family size.
-/

public section
open Equiv Equiv.Perm
namespace EvenCubes

variable {n : ℕ} {H : Subgroup (Perm (Fin n))}

private theorem correct_sign (ht : ¬ H ≤ alternatingGroup (Fin n))
    (g : Perm (Fin n)) :
    ∃ t ∈ H, t * g ∈ alternatingGroup (Fin n) := by
  rcases Int.units_eq_one_or g.sign with hg|hg
  · exact ⟨1, H.one_mem, by rw [one_mul, mem_alternatingGroup, hg]⟩
  obtain ⟨t, ht, ht'⟩ := Set.not_subset.mp ht
  rw [SetLike.mem_coe, mem_alternatingGroup] at ht'
  refine ⟨t, ht, ?_⟩
  rw [mem_alternatingGroup, map_mul, hg, (Int.units_eq_one_or t.sign).resolve_left ht']
  decide

/-- Restrict a proper subgroup containing an odd permutation. -/
theorem restrict_cover (hne : H ≠ ⊤) (ht : ¬ H ≤ alternatingGroup (Fin n)) :
    ∃ K : Subgroup (alternatingGroup (Fin n)), K ≠ ⊤ ∧
      ∀ σ : alternatingGroup (Fin n),
        (∃ g : Perm (Fin n), g * σ.val * g⁻¹ ∈ H) →
        ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ K := by
  let A := alternatingGroup (Fin n)
  refine ⟨H.comap A.subtype, ?_, ?_⟩
  · intro he
    apply hne
    apply H.eq_top_iff'.mpr
    intro g
    obtain ⟨t, ht, hg⟩ := correct_sign ht g
    exact (H.mul_mem_cancel_left ht).mp
      ((H.comap A.subtype).eq_top_iff'.mp he ⟨t * g, hg⟩)
  rintro σ ⟨g, hg⟩
  obtain ⟨t, ht, ht'⟩ := correct_sign ht g
  refine ⟨⟨t * g, ht'⟩, ?_⟩
  change t * g * σ.val * (t * g)⁻¹ ∈ H
  simpa only [mul_inv_rev, mul_assoc] using
    H.mul_mem ht (H.mul_mem hg (H.inv_mem ht))

end EvenCubes
