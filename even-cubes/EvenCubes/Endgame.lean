module

public import EvenCubes.EndgameCount
public import EvenCubes.EndgameRho
public import EvenCubes.Midpoint

/-! # Multiples of six, §6

Combine the uniform local exclusion of odd totals with the cost of the
missing entries needed to obstruct repeated-step cubes.
-/

@[expose] public section
namespace EvenCubes
open Finset Reciprocal

namespace Midpoint

variable {M n L : ℕ} [NeZero M] {A B E F : Finset ℕ} {ξ h C : ℝ}

private lemma residue_multiples (hM : ∀ p ∈ primes L, p^5 ∣ M)
    (D : ℕ → Bool) (y : ℕ) :
    ∀ p ∈ (n.gcd y).primeFactors, p ≤ L → 5 ≤ p →
      p ∣ (oriented D n M y : ZMod M).val := by
  intro p hp hl h5
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hpm := prime_dvd hM (mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,hl⟩,hpr⟩)
  have hmod : (oriented D n M y : ZMod M).val ≡ oriented D n M y [MOD M] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _)
  rw [hmod.dvd_iff hpm]
  obtain ⟨hn,hy⟩ := Nat.dvd_gcd_iff.mp hd
  unfold oriented
  split
  · exact hy
  · exact Nat.dvd_sub hn hy

private lemma count_remaining (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M)
    (hc : Nat.Coprime 6 M) (hξ : 0 < ξ) (h3 : 3 ∣ n) (hA : Symmetric n A)
    (hex : Excludes n L A B h) (hsize : (6:ℝ)*M ≤ h*n)
    (hmid : ∀ y ∈ candidates n A \ E, (y : ℝ) * rho n y ≤ C)
    (htail : ∀ y ∈ Icc 1 n, y ∉ F → tailLoss n L y ≤ ξ) (hC : 0 ≤ C) :
    (#(candidates n A \ (B ∪ E ∪ F)) : ℝ) ≤ (C + ξ*n) / 12 + 2*M := by
  obtain ⟨D,hD⟩ := select_direction hex h3 (NeZero.pos M) hsize
  refine count_by_rows (n := n) hL hM hc D ?_ (by positivity) ?_ ?_
  · intro y hy
    obtain ⟨ha,ho,h3,_⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    exact ⟨(hA _ ha).2.1.le,ho,h3⟩
  · intro y hy
    obtain ⟨hy,hne⟩ := mem_sdiff.mp hy
    obtain ⟨ha,ho,h3,_⟩ := mem_filter.mp hy
    have hb : y ∉ B := fun h => hne (mem_union_left _ (mem_union_left _ h))
    have hmod : (oriented D n M y : ZMod M).val ≡ oriented D n M y [MOD M] :=
      (ZMod.natCast_eq_natCast_iff ..).mp (ZMod.natCast_zmod_val _)
    rw [good_congr hM hL hmod]
    exact hD y (mem_sdiff.mpr ⟨ha,hb⟩) (hA _ ha).2.1 ho h3
  · intro y hy
    obtain ⟨hy,hne⟩ := mem_sdiff.mp hy
    obtain ⟨ha,ho,h3,_⟩ := mem_filter.mp hy
    obtain ⟨hy0,hyn,_⟩ := hA _ ha
    have he : y ∉ E := fun h => hne (mem_union_left _ (mem_union_right _ h))
    have hf : y ∉ F := fun h => hne (mem_union_right _ h)
    refine midpoint_cut hyn.le ho h3 ?_ hξ (htail y (mem_Icc.mpr ⟨hy0,hyn.le⟩) hf)
      (hmid y (mem_sdiff.mpr ⟨hy,he⟩))
    intro p hp hl
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hd' := hd.trans (Nat.gcd_dvd_right _ _)
    apply residue_multiples hM D y p hp hl
    have h2 := hpr.two_le
    have hodd := hpr.eq_two_or_odd'
    rw [Nat.odd_iff] at hodd
    by_contra! hlt
    interval_cases p <;> omega

omit [NeZero M] in
private lemma lost_count (S B E F : Finset ℕ) :
    (#S : ℝ) ≤ #(S \ (B ∪ E ∪ F)) + (#B : ℝ) + #E + #F := by
  have h := card_le_card (show S ⊆ (S \ (B ∪ E ∪ F)) ∪ (B ∪ E ∪ F) by grind)
  have h' := h.trans (card_union_le ..)
  have k := (card_union_le (B ∪ E) F).trans (Nat.add_le_add_right (card_union_le ..) _)
  exact_mod_cast (show #S ≤ #(S \ (B ∪ E ∪ F)) + #B + #E + #F by omega)

lemma contradiction (hL : 23 ≤ L) (hM : ∀ p ∈ primes L, p^5 ∣ M)
    (hc : Nat.Coprime 6 M) (hξ : 0 < ξ) (hcut : 1/ξ^2 ≤ L)
    (hsize : (6:ℝ)*M ≤ h*n) (habsorb : 2*(M:ℝ) < ξ*n)
    (hn6 : 6 ∣ n) (hA : Symmetric n A) {ε : ℝ} (he : ξ = ε/16)
    (hd : (2/3+ε) * (n : ℝ) ≤ #A)
    (hB : (#B : ℝ) ≤ ξ*n) (hex : Excludes n L A B h)
    (hE : (#E : ℝ) ≤ ξ*n) (hmid : ∀ y ∈ candidates n A \ E,
      (y : ℝ) * rho n y ≤ 6 * (2 * (#(candidates n A) : ℝ) - ε*n + ξ*n)) : False := by
  obtain ⟨F,hF,hf⟩ := tail_exception n (by omega) hξ hcut
  have hbudget := (Nat.cast_nonneg _).trans (budget hn6 hA hd)
  have hC := mul_nonneg (by norm_num : (0:ℝ) ≤ 6)
    (add_nonneg hbudget (mul_nonneg hξ.le (Nat.cast_nonneg n)))
  have h := count_remaining hL hM hc hξ (by omega) hA hex hsize hmid hf hC
  have h₀ := lost_count (candidates n A) B E F
  linarith only [h,h₀,hB,hE,hF,habsorb,congrArg (· * (n : ℝ)) he,
    mul_nonneg hξ.le (Nat.cast_nonneg n)]

end Midpoint

/-- Density theorem for degrees divisible by six, from local exclusion. -/
theorem six_density (hex : Exclusion) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 6 ∣ n →
      ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
        δ * (n : ℝ)^3 ≤ (cubes n A).card := by
  let ξ := ε/16
  have hξ : 0 < ξ := by unfold ξ; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ξ^2)
  obtain ⟨L,hL,h,hh,δ₁,hδ₁,N₁,h₁⟩ := hex ε ξ hε hξ (max 23 K)
  obtain ⟨h23,hKL⟩ := max_le_iff.mp hL
  have hcut : 1 / ξ^2 ≤ L := hK.le.trans (Nat.cast_le.mpr hKL)
  let M := ∏ p ∈ primes L, p^5
  have hM : ∀ p ∈ primes L, p^5 ∣ M := fun _ hp => dvd_prod_of_mem (· ^ 5) hp
  let : NeZero M := ⟨(prod_pos fun p hp => pow_pos (prime_spec hp).1.pos 5).ne'⟩
  have hc : Nat.Coprime 6 M := by
    apply Nat.Coprime.prod_right
    intro p hp
    obtain ⟨hpr,h5,_⟩ := prime_spec hp
    apply Nat.Coprime.pow_right
    apply Nat.Coprime.symm
    rw [hpr.coprime_iff_not_dvd, show 6 = 2*3 by rfl, hpr.dvd_mul]
    intro he
    rcases he with he | he <;> have := Nat.le_of_dvd (by decide) he <;> omega
  obtain ⟨δ₂,hδ₂,N₂,h₂⟩ := Midpoint.midpoint_bound ε ξ hξ
  obtain ⟨N,hN⟩ := exists_nat_gt (max (6*(M:ℝ)/h) (2*M/ξ))
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,max N (max N₁ N₂),?_⟩
  intro n hn hn6 A hA hd
  by_contra! hsmall
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn'
  obtain ⟨hn₃,hn₄⟩ := max_lt_iff.mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hsize : 6*(M:ℝ) ≤ h*n := by rw [mul_comm h]; exact ((div_lt_iff₀ hh).mp hn₃).le
  have habsorb : 2*(M:ℝ) < ξ*n := by rw [mul_comm ξ]; exact (div_lt_iff₀ hξ).mp hn₄
  have he : Even n := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 6) hn6)
  obtain ⟨B,hB,hb⟩ := h₁ n hn₁ he A hA hd
    (hsmall.le.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))
  obtain ⟨E,hE,he'⟩ := h₂ n hn₂ hn6 A hA hd
    (hsmall.le.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)))
  exact Midpoint.contradiction h23 hM hc hξ hcut hsize habsorb hn6 hA rfl hd hB hb hE he'

end EvenCubes
