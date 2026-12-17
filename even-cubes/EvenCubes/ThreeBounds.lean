module

public import EvenCubes.NonunitSum

/-! # The three bounds after (9)

For the first two cases it suffices to replace each `1 / (p - 1)` by
`1 / p` before applying the upper bound for the lower half. The resulting
coefficient is nonnegative because the total reciprocal mass is at most
`6 / 25`. If five is tested, we can drop the lower half altogether. -/

@[expose] public section

namespace EvenCubes

open Finset

namespace Nonunit

variable {G M C Q R A B s F₀ F₁ : ℝ}

/-- Substituting (7) into (9) when the reciprocal mass of the tested
primes is at most `1 / 4`. Here `C` stands for `1 + 1 / c`. -/
private theorem small_mass (hQ : Q ≤ 1 / 4) (hR : Q ≤ R)
    (h0 : 0 ≤ F₀) (hF₀ : F₀ ≤ s * G / 2)
    (hF₁ : F₁ ≤ ((B - 1 / 2) * s + (1 - B) * A + 1 / 10000) * G)
    (hM : M ≤ C * Q * G + (1 - 4 * R) * F₀ + F₁) :
    M ≤ (B * s + (C - 2 * s) * Q + (1 - B) * A + 1 / 10000) * G := by
  have := mul_le_mul (show 1 - 4 * R ≤ 1 - 4 * Q by linarith) hF₀ h0
    (by linarith : 0 ≤ 1 - 4 * Q)
  linarith

/-- First case, five does not divide the order. -/
theorem no_five (hg : 0 < G) (ha : 0 ≤ A) (hr : A + Q ≤ 1 / 5) (hR : Q ≤ R)
    (h0 : 0 ≤ F₀) (hF₀ : F₀ ≤ (4 / 11) * G / 2)
    (hF₁ : F₁ ≤ ((65 / 100 - 1 / 2) * (4 / 11) + (1 - 65 / 100) * A + 1 / 10000) * G)
    (hM : M ≤ (1 + 1 / 7) * Q * G + (1 - 4 * R) * F₀ + F₁) :
    M < G / 3 := by
  have h := small_mass (by linarith : Q ≤ 1 / 4) hR h0 hF₀ hF₁ hM
  rw [show G / 3 = 1 / 3 * G by ring]
  exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (by linarith) hg)

/-- Second case, five divides the order but is not tested. -/
theorem untested_five (hg : 0 < G) (ha : 0 ≤ A) (hq : 0 ≤ Q)
    (hr : A + Q ≤ 1 / 5 + 1 / 25) (hR : Q ≤ R)
    (h0 : 0 ≤ F₀) (hF₀ : F₀ ≤ (2 / 5) * G / 2)
    (hF₁ : F₁ ≤ ((56 / 100 - 1 / 2) * (2 / 5) + (1 - 56 / 100) * A + 1 / 10000) * G)
    (hM : M ≤ (1 + 1 / 5) * Q * G + (1 - 4 * R) * F₀ + F₁) :
    M < G / 3 := by
  have h := small_mass (by linarith : Q ≤ 1 / 4) hR h0 hF₀ hF₁ hM
  rw [show G / 3 = 1 / 3 * G by ring]
  exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (by linarith) hg)

/-- Third case, the tested prime five makes the coefficient of `F₀`
in (9) nonpositive. -/
theorem tested_five (hg : 0 < G) (ha : 0 ≤ A)
    (hr : A + Q ≤ 1 / 5 + 1 / 25) (hR : 1 / 4 ≤ R) (h0 : 0 ≤ F₀)
    (hF₁ : F₁ ≤ ((56 / 100 - 1 / 2) * (2 / 5) + (1 - 56 / 100) * A + 1 / 10000) * G)
    (hM : M ≤ (1 + 1 / 5) * Q * G + (1 - 4 * R) * F₀ + F₁) :
    M < G / 3 := by
  have h := mul_nonpos_of_nonpos_of_nonneg (by linarith : 1 - 4 * R ≤ 0) h0
  calc
    M ≤ ((1 + 1 / 5) * Q + (56 / 100 - 1 / 2) * (2 / 5) +
        (1 - 56 / 100) * A + 1 / 10000) * G := by linarith
    _ < 1 / 3 * G := mul_lt_mul_of_pos_right (by linarith) hg
    _ = G / 3 := by ring

variable {g : ℕ} [NeZero g] {U : Finset (ZMod g)} {f : ZMod g → ℝ}

omit [NeZero g] in
/-- First part of (7), with both sides multiplied by the order. -/
theorem lower_half
    (hs : (#(U.filter fun i => 0 < f i) : ℝ) ≤ s * g) :
    (∑ i ∈ U, min (f i) (1 / 2)) ≤ s * g / 2 := by
  calc
    _ ≤ ∑ i ∈ U, if 0 < f i then (1 / 2 : ℝ) else 0 := by
      refine sum_le_sum fun i _ => ?_
      split
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (le_of_not_gt ‹¬ 0 < f i›)
    _ = (#(U.filter fun i => 0 < f i) : ℝ) / 2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      ring
    _ ≤ _ := by linarith

omit [NeZero g] in
private theorem prime_size (hg : Odd g) (h3 : ¬ 3 ∣ g) (p : ℕ) (hp : p ∈ g.primeFactors) :
    p = 5 ∨ 7 ≤ p := by
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨k,hk⟩ := Odd.of_dvd_nat hg hd
  have hne : p ≠ 3 := by rintro rfl; exact h3 hd
  have := hpr.two_le
  omega

private theorem mass_with_five (hg : Odd g) (h3 : ¬ 3 ∣ g) (h5 : 5 ∣ g)
    (hr : (∑ p ∈ g.primeFactors with 7 ≤ p, 1 / (p : ℝ)) ≤ 1 / 25) :
    (∑ p ∈ g.primeFactors, 1 / (p : ℝ)) ≤ 1 / 5 + 1 / 25 := by
  have hmem : 5 ∈ g.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, NeZero.ne g⟩
  have he : (g.primeFactors.filter fun p => 7 ≤ p) = g.primeFactors.erase 5 := by
    ext p
    rw [mem_filter, mem_erase]
    exact ⟨fun ⟨hp,h⟩ => ⟨by omega,hp⟩, fun ⟨hne,hp⟩ =>
      ⟨hp, (prime_size hg h3 p hp).resolve_left hne⟩⟩
  rw [he] at hr
  rw [← add_sum_erase _ _ hmem]
  exact add_le_add (by norm_num) hr

omit [NeZero g] in
private theorem reciprocal_bounds {T : Finset ℕ} (hT : T ⊆ g.primeFactors)
    (h5 : ∀ p ∈ g.primeFactors, 5 ≤ p) :
    (∑ p ∈ T, 1 / (p : ℝ)) ≤ (∑ p ∈ T, 1 / ((p : ℝ) - 1)) ∧
    (5 ∈ T → (1 : ℝ) / 4 ≤ ∑ p ∈ T, 1 / ((p : ℝ) - 1)) := by
  have hpos (p : ℕ) (hp : p ∈ T) : 0 < (p : ℝ) - 1 := by
    have : (5 : ℝ) ≤ p := by exact_mod_cast h5 p (hT hp)
    linarith
  constructor
  · exact sum_le_sum fun p hp => one_div_le_one_div_of_le (hpos p hp) (by linarith)
  · intro h
    refine le_trans ?_ (single_le_sum (f := fun p : ℕ => 1 / ((p : ℝ) - 1))
      (fun p hp => (one_div_pos.mpr (hpos p hp)).le) h)
    norm_num

end Nonunit

open Nonunit

variable {g : ℕ} [NeZero g] {T : Finset ℕ} {U : Finset (ZMod g)} {f : ZMod g → ℝ}

/-- Equation (6) of §3, assuming the upper half estimate of (7) to within
`1 / 10000` in the normalized mean. All finite sums here count each
residue or prime once. -/
theorem three_bounds (hg : Odd g) (h3 : ¬ 3 ∣ g)
    (hT : T ⊆ g.primeFactors) (hu : ∀ i, i ∈ U ↔ ∀ p ∈ T, ¬ p ∣ i.val)
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) (hsym : ∀ i, f (-i) = f i)
    (htriple : ∀ i ∈ U, ∀ j, 0 < f i → 0 < f j → 0 < f (i+j) →
      f i + f j + f (i+j) ≤ 1)
    (hmean : (g : ℝ) / 3 < ∑ i, f i)
    (hs : (#(U.filter fun i => 0 < f i) : ℝ) ≤
      (if 5 ∣ g then (2 : ℝ) / 5 else 4 / 11) * g)
    (hF : (∑ i ∈ U, max (f i - 1 / 2) 0) ≤
      (((if 5 ∣ g then (56 : ℝ) / 100 else 65 / 100) - 1 / 2) *
        (if 5 ∣ g then (2 : ℝ) / 5 else 4 / 11) +
        (1 - (if 5 ∣ g then (56 : ℝ) / 100 else 65 / 100)) *
          (∑ p ∈ g.primeFactors \ T, 1 / (p : ℝ)) + 1 / 10000) * g) :
    (if 5 ∣ g then 1 / 25 else 1 / 5) < ∑ p ∈ g.primeFactors with 7 ≤ p, 1 / (p : ℝ) := by
  by_contra! hr
  have hg0 : (0 : ℝ) < g := by exact_mod_cast NeZero.pos g
  have ha : 0 ≤ ∑ p ∈ g.primeFactors \ T, 1 / (p : ℝ) := by positivity
  have hq : 0 ≤ ∑ p ∈ T, 1 / (p : ℝ) := by positivity
  have h0 : 0 ≤ ∑ i ∈ U, min (f i) (1 / 2) :=
    sum_nonneg fun i _ => le_min (hf0 i) (by norm_num)
  have hF₀ := lower_half hs
  have hge (p : ℕ) (hp : p ∈ g.primeFactors) : 5 ≤ p := by
    have := prime_size hg h3 p hp
    omega
  obtain ⟨hR,hR'⟩ := reciprocal_bounds hT hge
  apply not_lt_of_ge hmean.le
  by_cases h5 : 5 ∣ g
  · simp only [ite_eq_left h5] at hr hs hF hF₀
    have hm := mass_with_five hg h3 h5 hr
    rw [← sum_sdiff hT] at hm
    have he := profile_bound hT le_rfl hge hu hf0 hf1 hsym htriple hs
    simp only [Nat.cast_ofNat] at he
    by_cases ht : 5 ∈ T
    · exact tested_five hg0 ha hm (hR' ht) h0 hF he
    · exact untested_five hg0 ha hq hm hR h0 hF₀ hF he
  · simp only [ite_eq_right h5] at hr hs hF hF₀
    have hge' (p : ℕ) (hp : p ∈ g.primeFactors) : 7 ≤ p := by
      refine (prime_size hg h3 p hp).resolve_left ?_
      rintro rfl
      exact h5 (Nat.mem_primeFactors.mp hp).2.1
    rw [filter_eq_self.mpr hge', ← sum_sdiff hT] at hr
    have hs' := hs.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (4 : ℝ) / 11 ≤ 2 / 5) hg0.le)
    have he := profile_bound hT (by decide : 5 ≤ 7) hge' hu hf0 hf1 hsym htriple hs'
    simp only [Nat.cast_ofNat] at he
    exact no_five hg0 ha hr hR h0 hF₀ hF he

end EvenCubes
