module

public import EvenCubes.Conditional
public import EvenCubes.FirstProfile
public import EvenCubes.UpperHalf

/-! # Even degrees prime to three

The row order at the first step divides the degree. All its primes are
therefore tested, and the projection in §3 preserves coprimality in both
directions. Its allowed reciprocal sum of 1/6 contradicts (6). -/

public section
namespace EvenCubes
open Finset

private theorem projected_of_dvd {g n : ℕ} [NeZero g] {S : Finset (ZMod g)}
    {f : ZMod g → ℝ} (hgn : g ∣ n) (P : Profile S f) :
    Projected (UpperHalf.project g n) S f := by
  let π := ZMod.castHom (Nat.dvd_gcd (dvd_refl g) hgn) (ZMod g)
  have h (i : ZMod g) : π (UpperHalf.project g n i) = i := by
    conv_lhs => rw [← ZMod.natCast_zmod_val i, map_natCast, map_natCast]
    exact ZMod.natCast_zmod_val i
  refine ⟨P,?_⟩
  intro i hi j hj hk hc
  apply P.triple i hi j hj hk
  simpa only [h] using hc.map π

private theorem small_reciprocal {g : ℕ} (h : Eligible.mass g.primeFactors ≤ 1/6) :
    (∑ p ∈ g.primeFactors with 7 ≤ p, 1 / (p : ℝ)) ≤ 1/5 := by
  unfold Eligible.mass at h
  have hc := Rat.cast_le (K := ℝ) |>.mpr h
  push_cast at hc
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => by positivity)) ?_
  linarith

theorem three_free_density (hc : ConditionalDensity) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → ¬ 3 ∣ n →
      ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
        δ * (n : ℝ)^3 ≤ (cubes n A).card := by
  obtain ⟨δ,hδ,G,N,hfirst⟩ := first_profile ε hε
  obtain ⟨h,hh,hlocal⟩ := hc ε hε G
  obtain ⟨ξ,hξ,N₁,hexclude⟩ := exclude_profile h (1/2) hh (by norm_num) G
  obtain ⟨δ',hδ',N₂,hbound⟩ := hlocal ξ hξ
  refine ⟨min δ δ',lt_min hδ hδ',max N (max N₁ N₂),?_⟩
  intro n hn he h3 A hA hd
  by_contra! hsmall
  have hsmall' := hsmall.le.trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))
  obtain ⟨m,ha,hm,ho,g,inst,hg,hgm,hgn,hcop,hmass,Z,hz,hs,f,P,hmean,hw⟩ :=
    hfirst n (by omega) he h3 A hA hd hsmall'
  have hgo := Odd.of_dvd_nat ho hgm
  have hg3 : ¬3 ∣ g := fun h => h3 (h.trans hgn)
  have hg5 : ¬5 ∣ g := Nat.prime_five.coprime_iff_not_dvd.mp
    (hcop.of_dvd_right (by decide : 5 ∣ 30)).symm
  have hhalf : (1/2 : ℝ) * n ≤ m := by
    have h' : (n:ℝ) ≤ 2*m := by exact_mod_cast hm
    linarith
  have hl := hbound n (by omega) he A hA hd (hsmall.le.trans
    (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))) g hg hgo hg3
  have hbig := hexclude n (by omega) he A hA g hg hgo hg3 hl m hhalf
    (hA _ ha).2.1.le ho hgm Z hz hs f (projected_of_dvd hgn P) hmean hw
  rw [ite_eq_right hg5] at hbig
  exact hbig.not_ge (small_reciprocal hmass)

end EvenCubes
