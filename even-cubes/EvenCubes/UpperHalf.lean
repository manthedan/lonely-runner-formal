module

public import EvenCubes.UpperHalfProfile
public import EvenCubes.ThreeBounds

/-! # Exclusion by the reciprocal sum

The number of intervals depends only on their allowed length. Choose the
uniform error in the local estimates after fixing the maximal row order,
so that even the shortest allowed link absorbs every interval error. -/

@[expose] public section
namespace EvenCubes
open Finset UpperHalf

private theorem choose_tolerance (h ε : ℝ) (hh : 0 < h) (he : 0 < ε) (K : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ N k : ℕ, ∀ n ≥ N, 1 ≤ ξ*n ∧ n ≤ k * ⌊h*n⌋₊ ∧
      ∀ g ≤ K, ∀ m : ℕ, ε*n ≤ m →
        (k:ℝ) * (g * (2 * (g:ℝ) * (ξ*n))) ≤ 1/10000 * g * m := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/h)
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  let ξ := ε / (20000 * k * ((K:ℝ)+1))
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max (1/ξ) (2/h))
  refine ⟨ξ,hξ,N,k,?_⟩
  intro n hn
  have hmax := max_le_iff.mp (hN.le.trans (Nat.cast_le.mpr hn))
  have h₂ := (div_le_iff₀ hh).mp hmax.2
  refine ⟨by rw [mul_comm]; exact (div_le_iff₀ hξ).mp hmax.1,?_,?_⟩
  · have hl : h*n/2 ≤ (⌊h*n⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one (h*n)]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    apply le_trans _ (mul_le_mul_of_nonneg_left hl hk0.le)
    have hkh := (div_le_iff₀ hh).mp hk.le
    linarith [mul_le_mul_of_nonneg_right hkh (Nat.cast_nonneg (α:=ℝ) n)]
  · intro g hg m hm
    have hg' : (g:ℝ) ≤ (K:ℝ)+1 := by linarith [Nat.cast_le (α := ℝ) |>.mpr hg]
    have hξ' : 20000 * k * ((K:ℝ)+1) * ξ = ε := by
      unfold ξ
      field_simp
    have hb : 20000 * k * (g:ℝ) * ξ * n ≤ m := by
      apply le_trans _ hm
      conv_rhs => rw [← hξ']
      gcongr
    linarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) g)]

/-- Section 3, equation (6), for a symmetric cleaned link with any
projected profile satisfying the row lower bounds. -/
theorem exclude_profile (h ε : ℝ) (hh : 0 < h) (he : 0 < ε) (K : ℕ) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ N : ℕ, ∀ n ≥ N, Even n → ∀ A : Finset ℕ, Symmetric n A →
      ∀ (g : ℕ) [NeZero g], g ≤ K → Odd g → ¬3 ∣ g → LocalBound n A g h ξ →
      ∀ m : ℕ, ε*n ≤ m → m ≤ n → Odd m → g ∣ m →
      ∀ Z ⊆ link m A, Symmetric m Z → ∀ f : ZMod g → ℝ,
      Projected (ZMod.castHom (Nat.gcd_dvd_left g n) (ZMod (g.gcd n)))
        (Z.image (Nat.cast : ℕ → ZMod g)) f →
      (g:ℝ)/3 < ∑ i, f i → (∀ i, f i * (↑(m/g : ℕ) : ℝ) ≤ Counts.count Z i) →
      (if 5 ∣ g then 1/25 else 1/5) < ∑ p ∈ g.primeFactors with 7 ≤ p, 1 / (p:ℝ) := by
  obtain ⟨ξ,hξ,N,k,ht⟩ := choose_tolerance h ε hh he K
  refine ⟨ξ,hξ,N,?_⟩
  intro n hn _ A _ g inst hg hgo h3 hb m hε hm ho hd Z hz _ f P hmean hw
  obtain ⟨hξ',hcap,herr⟩ := ht n hn
  have hs := UpperHalf.support_bound hgo h3 P hmean
  have hu := upper_half hgo hb hξ' hh (hm.trans hcap) hm ho.pos
    (herr g hg m hε) ho hd hz P hs hw
  refine three_bounds hgo h3 (Nat.primeFactors_mono (Nat.gcd_dvd_left g n) (NeZero.ne g))
    (fun i => mem_iff i) P.nonneg P.le_one P.symm ?_ hmean hs hu
  intro i hi j h₁ h₂ h₃
  exact P.unit (mem_units.mp hi) (P.support i h₁) (P.support j h₂) (P.support _ h₃)

end EvenCubes
