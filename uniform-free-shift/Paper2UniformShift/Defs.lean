module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic

/-! # The free-shift separation `Γ(V)` and its elementary bounds -/

@[expose] public section
noncomputable section

namespace Paper2

/-- The circle `𝕋 = ℝ / ℤ`. Its norm is the distance to the nearest integer. -/
abbrev Circ : Type := UnitAddCircle

/-- The free-shift separation `min_α max_{s,t} min_i ‖s + α_i + φ_i(t)‖` of a family of motions
`φ_i : T → 𝕋`. Bounds for this expression are bounds for the minimum and the maximum, by
`freeSep_le`, `le_freeSep` and `lt_freeSep`. -/
def freeSep {ι T : Type*} (φ : ι → T → Circ) : ℝ :=
  ⨅ α : ι → Circ, ⨆ p : Circ × T, ⨅ i, ‖p.1 + α i + φ i p.2‖

/-- `Γ(V) = min_α max_{s,t ∈ 𝕋} min_{v ∈ V} ‖s + α_v + v t‖` for a finite set `V` of integers. -/
def Gamma (V : Finset ℤ) : ℝ := freeSep fun (v : V) (t : Circ) => v.1 • t

/-- `Γ(V) = min_α max_{s ∈ 𝕋, t ∈ 𝕋ʳ} min_{v ∈ V} ‖s + α_v + ⟨v, t⟩‖` for a finite set `V ⊂ ℤʳ`. -/
def GammaRank {r : ℕ} (V : Finset (Fin r → ℤ)) : ℝ :=
  freeSep fun (v : V) (t : Fin r → Circ) => ∑ j, v.1 j • t j

section freeSep
variable {ι T : Type*} {φ : ι → T → Circ} {c : ℝ}

theorem bddBelow_norm (f : ι → Circ) : BddBelow (Set.range fun i => ‖f i‖) :=
  ⟨0, by rintro _ ⟨i, rfl⟩; exact norm_nonneg _⟩

theorem iInf_norm_le_half (f : ι → Circ) : ⨅ i, ‖f i‖ ≤ 1 / 2 := by
  cases isEmpty_or_nonempty ι
  · rw [Real.iInf_of_isEmpty]; norm_num
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact (ciInf_le (bddBelow_norm f) i).trans
      (by simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := f i))

theorem bddAbove_sep (α : ι → Circ) :
    BddAbove (Set.range fun p : Circ × T => ⨅ i, ‖p.1 + α i + φ i p.2‖) :=
  ⟨1 / 2, by rintro _ ⟨p, rfl⟩; exact iInf_norm_le_half _⟩

theorem freeSep_le [Nonempty T] (α : ι → Circ) (h : ∀ s t, ∃ i, ‖s + α i + φ i t‖ ≤ c) :
    freeSep φ ≤ c := by
  refine (ciInf_le ⟨0, ?_⟩ α).trans (ciSup_le fun p => ?_)
  · rintro _ ⟨α, rfl⟩
    exact Real.iSup_nonneg fun p => Real.iInf_nonneg fun i => norm_nonneg _
  · obtain ⟨i, hi⟩ := h p.1 p.2
    exact (ciInf_le (bddBelow_norm _) i).trans hi

theorem le_freeSep [Nonempty ι] (h : ∀ α : ι → Circ, ∃ s t, ∀ i, c ≤ ‖s + α i + φ i t‖) :
    c ≤ freeSep φ := by
  refine le_ciInf fun α => ?_
  obtain ⟨s, t, hst⟩ := h α
  exact (le_ciInf hst).trans (le_ciSup (bddAbove_sep α) (s, t))

theorem lt_freeSep [Fintype ι] [Nonempty ι] [TopologicalSpace T] [CompactSpace T] [Nonempty T]
    (hφ : ∀ i, Continuous (φ i))
    (h : ∀ α : ι → Circ, ∃ s t, ∀ i, c < ‖s + α i + φ i t‖) : c < freeSep φ := by
  have key : Continuous fun α : ι → Circ => ⨆ p : Circ × T, ⨅ i, ‖p.1 + α i + φ i p.2‖ := by
    have hc : Continuous (Function.uncurry fun (α : ι → Circ) (p : Circ × T) =>
        ⨅ i, ‖p.1 + α i + φ i p.2‖) := by
      have : (Function.uncurry fun (α : ι → Circ) (p : Circ × T) =>
          ⨅ i, ‖p.1 + α i + φ i p.2‖) = fun q =>
          Finset.univ.inf' Finset.univ_nonempty fun i => ‖q.2.1 + q.1 i + φ i q.2.2‖ := by
        ext q; rw [Finset.inf'_univ_eq_ciInf]; rfl
      rw [this]
      refine Continuous.finset_inf'_apply _ fun i _ => ?_
      have := hφ i
      fun_prop
    have := isCompact_univ.continuous_sSup
      (f := fun (α : ι → Circ) (p : Circ × T) => ⨅ i, ‖p.1 + α i + φ i p.2‖) hc
    simpa [sSup_image', Function.uncurry, iSup, Set.image_univ] using this
  obtain ⟨α, -, hα⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty) key.continuousOn
  obtain ⟨s, t, hst⟩ := h α
  have h1 : c < ⨅ i, ‖s + α i + φ i t‖ := by
    obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => ‖s + α i + φ i t‖)
    rw [← hi]; exact hst i
  refine h1.trans_le ((le_ciSup (bddAbove_sep α) (s, t)).trans (le_ciInf fun β => ?_))
  exact hα (Set.mem_univ β)

end freeSep
end Paper2
