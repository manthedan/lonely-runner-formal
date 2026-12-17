module

public import RankThree.SmoothFourier
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! An approximate difference-preserving map on a dense set correlates
with a character. The proof uses the fourth moment of its Fourier sums. -/

public section
namespace RankThree
open Finset Smooth
open scoped ComplexConjugate
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem aligned {ι : Type} (s : Finset ι) (v : ι → ℂ) (hn : ∀ i, ‖v i‖ = 1)
    (h : ∀ i ∈ s, ∀ j ∈ s, ‖v i - v j‖ ≤ 1/2) :
    (s.card : ℝ) ≤ 2 * ‖∑ i ∈ s, v i‖ := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
  · simp
  have h1 := norm_sub_norm_le (∑ _i ∈ s, v j) (∑ i ∈ s, v i)
  rw [← sum_sub_distrib] at h1
  have h2 := h1.trans ((norm_sum_le _ _).trans
    (sum_le_card_nsmul s (fun i => ‖v j - v i‖) (1/2) (h j hj)))
  rw [sum_const, nsmul_eq_mul, norm_mul, Complex.norm_natCast, hn, mul_one,
    nsmul_eq_mul] at h2
  linarith

private theorem fourth_moment (S : Finset G) (φ : G → ℂ) (hn : ∀ x, ‖φ x‖ = 1)
    (hf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a-b = c-d →
      ‖φ a * conj (φ b) - φ c * conj (φ d)‖ ≤ 1/2) :
    ((S.card : ℝ)^2)^2 ≤ 4 * ∑ ψ : AddChar G ℂ, (‖∑ x ∈ S, φ x * ψ x‖ ^ 2)^2 := by
  have h (t : G) : smoothW S t ≤ 2 * ‖pairs S φ t‖ := by
    refine aligned _ (fun ab : G × G => φ ab.1 * conj (φ ab.2))
      (fun ab => by rw [norm_mul, Complex.norm_conj, hn, hn, one_mul]) ?_
    intro ab hab cd hcd
    obtain ⟨has, he⟩ := mem_filter.mp hab
    obtain ⟨hcs, hc⟩ := mem_filter.mp hcd
    obtain ⟨ha, hb⟩ := mem_product.mp has
    obtain ⟨hc', hd⟩ := mem_product.mp hcs
    exact hf _ ha _ hb _ hc' _ hd (he.trans hc.symm)
  have hp := parseval univ (pairs S φ)
  simp only [pairs_transform, Complex.norm_real, Real.norm_eq_abs,
    sq_abs] at hp
  rw [hp, ← weight_sum]
  apply (cauchy (smoothW S)).trans
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  have h0 : 0 ≤ smoothW S i := Nat.cast_nonneg _
  exact (pow_le_pow_left₀ h0 (h i) 2).trans (by rw [mul_pow]; norm_num)

/-- The density factor in this estimate is independent of the group. -/
theorem smooth_corr (S : Finset G) (K : ℕ) (hK : 1 ≤ K)
    (hs : Fintype.card G ≤ K*S.card) (φ : G → ℂ) (hn : ∀ x, ‖φ x‖ = 1)
    (hf : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a-b = c-d →
      ‖φ a * conj (φ b) - φ c * conj (φ d)‖ ≤ 1/2) :
    ∃ ψ : AddChar G ℂ, (Fintype.card G : ℝ) ≤ 2*(K:ℝ)^4*‖∑ a ∈ S, φ a * ψ a‖ := by
  let R (ψ : AddChar G ℂ) := ‖∑ x ∈ S, φ x * ψ x‖
  let N := (Fintype.card G : ℝ)
  have hN : 0 < N := by unfold N; positivity
  have hR (ψ) : 0 ≤ R ψ := norm_nonneg _
  have h2 : ∑ ψ, (R ψ)^2 ≤ N*N := by
    unfold R
    rw [parseval]
    simp only [hn, one_pow, sum_const, nsmul_eq_mul, mul_one]
    exact mul_le_mul_of_nonneg_left (by unfold N; exact_mod_cast S.card_le_univ) hN.le
  obtain ⟨ψ, _, hψ⟩ := exists_max_image univ R univ_nonempty
  have hbound : (S.card : ℝ)^2 ≤ 2*R ψ*N := by
    apply le_of_sq_le_sq _ (by have := hR ψ; positivity)
    refine (fourth_moment S φ hn hf).trans ?_
    calc
      4 * (∑ η, ((R η)^2)^2) ≤ 4 * (∑ η, (R ψ)^2 * (R η)^2) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun η _ => ?_) (by norm_num)
        rw [sq ((R η)^2)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hR η) (hψ _ (mem_univ η)) 2)
          (sq_nonneg _)
      _ ≤ 4 * ((R ψ)^2 * (N*N)) := by rw [← mul_sum]; gcongr
      _ = _ := by ring
  have hk : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  refine ⟨ψ, le_of_mul_le_mul_right ?_ hN⟩
  calc
    N * N = N^2 := (sq N).symm
    _ ≤ ((K : ℝ) * S.card)^2 := pow_le_pow_left₀ hN.le (by unfold N; exact_mod_cast hs) 2
    _ = (K:ℝ)^2 * (S.card : ℝ)^2 := mul_pow _ _ _
    _ ≤ (K:ℝ)^4 * (2 * R ψ * N) := by gcongr; norm_num
    _ = 2*(K:ℝ)^4*R ψ*N := by ring

end RankThree
