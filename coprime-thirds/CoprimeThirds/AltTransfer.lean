module

public import CoprimeThirds.Definitions

/-! A subgroup containing an odd element can absorb the sign of the conjugator. -/

@[expose] public section
namespace CoprimeThirds
open Equiv Equiv.Perm

theorem alt_transfer {n : ℕ} (H : Subgroup (Perm (Fin n))) (hne : H ≠ ⊤)
    (ho : ¬ H ≤ alternatingGroup (Fin n)) :
    ∃ K : Subgroup (alternatingGroup (Fin n)), K ≠ ⊤ ∧ ∀ σ : alternatingGroup (Fin n),
      (∃ g : Perm (Fin n), g * (σ : Perm (Fin n)) * g⁻¹ ∈ H) →
      ∃ g : alternatingGroup (Fin n), g * σ * g⁻¹ ∈ K := by
  have hx : ∃ x ∈ H, x ∉ alternatingGroup (Fin n) := by
    by_contra! h
    exact ho (fun _ => h _)
  obtain ⟨x,hx,hodd⟩ := hx
  have adjust (g : Perm (Fin n)) : ∃ y ∈ H, y*g ∈ alternatingGroup (Fin n) := by
    rcases Int.units_eq_one_or (sign g) with hg|hg
    · exact ⟨1,H.one_mem,by rw [one_mul,mem_alternatingGroup,hg]⟩
    have he := (Int.units_eq_one_or (sign x)).resolve_left (mt mem_alternatingGroup.mpr hodd)
    exact ⟨x,hx,by rw [mem_alternatingGroup,Perm.sign_mul,hg,he]; decide⟩
  refine ⟨H.comap (alternatingGroup (Fin n)).subtype,?_,?_⟩
  · intro h
    apply hne
    apply (Subgroup.eq_top_iff' _).mpr
    intro g
    obtain ⟨y,hy,he⟩ := adjust g
    have hh : y*g ∈ H := (Subgroup.eq_top_iff' _).mp h ⟨y*g,he⟩
    simpa using H.mul_mem (H.inv_mem hy) hh
  · rintro σ ⟨g,hg⟩
    obtain ⟨y,hy,he⟩ := adjust g
    refine ⟨⟨y*g,he⟩,?_⟩
    change y*g * (σ : Perm (Fin n)) * (y*g)⁻¹ ∈ H
    simpa only [mul_inv_rev,mul_assoc] using H.mul_mem (H.mul_mem hy hg) (H.inv_mem hy)

end CoprimeThirds
