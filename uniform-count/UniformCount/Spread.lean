module

public import UniformCount.Density
public import UniformCount.Expansion
public import UniformCount.Amplify
public import UniformCount.TwoHalves

/-! Alon–Dubiner for tuples with small intersection with every affine hyperplane. -/
public section
namespace UniformCount
open Finset
variable {p : ℕ} [Fact p.Prime] {ι G : Type} [DecidableEq ι] [AddCommGroup G]
  [Fintype G] [DecidableEq G] [Module (ZMod p) G]

theorem spread_zero (hp : 10^18 ≤ p) (hd : Module.finrank (ZMod p) G ≤ 3)
    (a : ι → G) (S : Finset ι) (hs : 4*p ≤ S.card)
    (h : ∀ f : G →ₗ[ZMod p] ZMod p, f ≠ 0 → ∀ b,
      10^20 * (S.filter fun i => f (a i) = b).card ≤ S.card) :
    ∃ t ⊆ S, t.card = p ∧ ∑ i ∈ t, a i = 0 := by
  let r := p / 10^18
  have hr : 1 ≤ r := by unfold r; omega
  have hr' : 10^18*r ≤ p := by unfold r; omega
  have hr'' : 16*p ≤ 32*10^18*r := by unfold r; omega
  apply two_halves a S p (by omega)
  intro U hu hU
  apply amplify a U hr' hp
  · apply initial_density (by omega) hd a U (by omega)
    intro f hf b
    have h1 := h f hf b
    have h2 := card_le_card (filter_subset_filter (fun i => f (a i) = b) hu)
    have h3 := card_filter_add_card_filter_not (s := U) (fun i => f (a i) = b)
    simp only [ne_eq]
    omega
  intro T ht hT Y hY
  have hsize : S.card ≤ 2*(U \ T).card := by
    have := le_card_sdiff T U
    omega
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (U \ T).card by omega)
  have hf (f : G →ₗ[ZMod p] ZMod p) (hf : f ≠ 0) (b : ZMod p) :
      ((U \ T).filter fun i => f (a i - a j) = b).card * (16*p) ≤ (U \ T).card*r := by
    simp_rw [map_sub, sub_eq_iff_eq_add]
    have h1 := h f hf (b + f (a j))
    have h2 := card_le_card (filter_subset_filter (fun i => f (a i) = b + f (a j))
      (show U \ T ⊆ S from sdiff_subset.trans hu))
    apply (Nat.mul_le_mul_left _ hr'').trans
    rw [← Nat.mul_assoc, Nat.mul_comm _ (32 * 10^18)]
    exact Nat.mul_le_mul_right r (by omega)
  obtain ⟨i, hi, n, hn, hg⟩ :=
    expansion (p := p) (U \ T) (fun i => a i - a j) r hr (by omega) ⟨j, hj⟩ hf Y hY
  refine ⟨i, hi, j, hj, hg.trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ ((boundary_nsmul Y (a i - a j) n).trans
    (Nat.mul_le_mul_right _ hn.le))

end UniformCount
