module

public import EvenCubes.Intervals
public import EvenCubes.Orient
public import EvenCubes.ApplyExclusion
public import EvenCubes.ThreeFree
public import EvenCubes.Endgame

/-! # Uniform constants and the two cases of the additive theorem -/

@[expose] public section
namespace EvenCubes
open Finset Screen

/-- The finite family of moduli may be fixed after selecting the
interval length. The allowable error is chosen last. -/
theorem conditional_density : ConditionalDensity := by
  intro ε hε K
  obtain ⟨κ,hκ,h,hh,L,hdir⟩ := directions ε hε
  obtain ⟨hL,hd⟩ := hdir L le_rfl
  refine ⟨h,hh,?_⟩
  intro ξ hξ
  obtain ⟨δ,hδ,N,hN⟩ := hd (ξ/2) (half_pos hξ)
  let C := ∑ b ∈ range (K+1), period L b
  obtain ⟨J,hJ⟩ := exists_nat_gt (max (((C:ℝ)+6)*C/(κ*κ)) (4*C/ξ))
  refine ⟨δ,hδ,max J N,?_⟩
  intro n hn he A hA hsize hsmall
  obtain ⟨B,hB,D⟩ := hN n (max_le_iff.mp hn).2 A hA hsize hsmall
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp (hJ.le.trans (Nat.cast_le.mpr (max_le_iff.mp hn).1))
  intro b hb ho _
  have hC : (period L b : ℝ) ≤ C := Nat.cast_le.mpr (single_le_sum
    (f := period L) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hb)))
  apply D.local_bound he ho hκ hL
  · calc
      _ ≤ ((C:ℝ)+6)*C := by gcongr
      _ ≤ _ := by linarith only [(div_le_iff₀ (mul_pos hκ hκ)).mp h₁]
  · linarith only [hB,hC,(div_le_iff₀ hξ).mp h₂]

/-- Take the smaller of the two supersaturation constants. -/
theorem density (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
        δ * (n : ℝ)^3 ≤ (cubes n A).card := by
  obtain ⟨u,hu,N,hN⟩ := three_free_density conditional_density ε hε
  obtain ⟨v,hv,M,hM⟩ := six_density (exclusion_of_conditional directions conditional_density) ε hε
  refine ⟨min u v,lt_min hu hv,max N M,?_⟩
  intro n hn he A hA hd
  by_cases h3 : 3 ∣ n
  · have h6 : 6 ∣ n := by rw [even_iff_two_dvd] at he; omega
    exact (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)).trans
      (hM n (max_le_iff.mp hn).2 h6 A hA hd)
  exact (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)).trans
    (hN n (max_le_iff.mp hn).1 he h3 A hA hd)

end EvenCubes
