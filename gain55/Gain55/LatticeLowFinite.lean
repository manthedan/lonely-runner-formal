module

public import Gain55.LatticeLowBasic

@[expose] public section

/-!
The sizes 9 ≤ m ≤ 2215 of (20a). The matrix of *finite(m)* bounds the kernel at every pair of
integers up to 4N/3. If the greatest common divisor is at least three then no index contributes.
The two row optimizations then bound the double sum.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- `lowPair` bounds K⁺ at a sorted pair. -/
theorem lowPair_le {x y q : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hq : 0 < q) :
    100000*kernelKPlus auxF ((x:ℝ)/q) ((y:ℝ)/q) ≤ lowPair q x y := by
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have hy' : (0:ℝ) < y := by exact_mod_cast hx.trans_le hxy
  have hxy' : (x:ℝ) ≤ y := by exact_mod_cast hxy
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hle : (x:ℝ)/q ≤ (y:ℝ)/q := by gcongr
  unfold lowPair
  split_ifs with h
  · have h' : (3:ℝ)*y+x ≤ 2*q := by exact_mod_cast h
    rw [low_kernel_zero (div_pos hx' hq') (div_pos hy' hq'), mul_zero, Nat.cast_zero]
    rw [max_eq_right hle, min_eq_left hle, ← mul_div_assoc, ← add_div, div_le_iff₀ hq']
    exact h'
  · refine le_trans (le_of_eq ?_) (low_le_upDiv _
      (Nat.mul_pos (Nat.mul_pos two_pos hx) (hx.trans_le hxy)))
    rw [kernelKPlus, ite_eq_left hle, lowRow_eq hx (hx.trans_le hxy) hq,
      lowRowPlus_eq (hx.trans_le hxy) hx hq]
    push_cast
    field_simp

/-- A pair below the cutoff with a common divisor g ≥ 3 has K⁺ = 0. Otherwise g is the divisor
g' of the computation, and 3, 4 and 5 do not divide both numbers. -/
theorem low_pair_cases {N : ℝ} (hN : 0 < N) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (ha' : (a:ℝ) ≤ 4*N/3) (hb' : (b:ℝ) ≤ 4*N/3) :
    kernelKPlus auxF (pairingX N a b) (pairingY N a b) = 0 ∨
      a.gcd b = lowDivisor a b ∧ ¬(a % 3 = 0 ∧ b % 3 = 0) ∧ ¬(a % 4 = 0 ∧ b % 4 = 0) ∧
        ¬(a % 5 = 0 ∧ b % 5 = 0) := by
  have hg := Nat.gcd_pos_of_pos_left b ha
  rcases le_or_gt 3 (a.gcd b) with h|h
  · left
    have h' : (3:ℝ) ≤ a.gcd b := by exact_mod_cast h
    have key (c : ℕ) (hc : (c:ℝ) ≤ 4*N/3) : (c:ℝ)/(N*a.gcd b) ≤ 4/9 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    obtain ⟨h₁, h₂⟩ := pairing_xy_pos hN ha hb
    refine low_kernel_zero h₁ h₂ ?_
    have := max_le (key b hb') (key a ha')
    have := (min_le_max (a := pairingX N a b) (b := pairingY N a b))
    unfold pairingX pairingY at *
    linarith
  · right
    have key (p : ℕ) (hp : 3 ≤ p) : ¬(a % p = 0 ∧ b % p = 0) := fun ⟨h₁, h₂⟩ => by
      have := Nat.le_of_dvd hg
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h₁) (Nat.dvd_of_mod_eq_zero h₂))
      omega
    refine ⟨?_, key 3 le_rfl, key 4 (by norm_num), key 5 (by norm_num)⟩
    unfold lowDivisor
    split_ifs with h₂
    · have := Nat.le_of_dvd hg
        (Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h₂.1) (Nat.dvd_of_mod_eq_zero h₂.2))
      omega
    · by_contra h₃
      have h₄ : a.gcd b = 2 := by omega
      have h₅ := Nat.gcd_dvd_left a b
      have h₆ := Nat.gcd_dvd_right a b
      rw [h₄] at h₅ h₆
      exact h₂ ⟨Nat.mod_eq_zero_of_dvd h₅, Nat.mod_eq_zero_of_dvd h₆⟩

/-- The matrix of *finite(m)* bounds the kernel. -/
theorem lowEntry_le {m a b : ℕ} (hm : 0 < m) {N : ℝ} (hN : N = m/1.055) (ha : 0 < a) (hb : 0 < b)
    (ha' : (a:ℝ) ≤ 4*N/3) (hb' : (b:ℝ) ≤ 4*N/3) :
    100000*kernelKPlus auxF (pairingX N a b) (pairingY N a b) ≤ lowEntry m a b := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hN' : 0 < N := by rw [hN]; positivity
  rcases low_pair_cases hN' ha hb ha' hb' with h|⟨hg, h₃, h₄, h₅⟩
  · rw [h, mul_zero]; exact Nat.cast_nonneg _
  rw [lowEntry, ite_eq_right (by tauto)]
  have hd : 0 < lowDivisor a b := hg ▸ Nat.gcd_pos_of_pos_left b ha
  have hd' : (0:ℝ) < lowDivisor a b := by exact_mod_cast hd
  have e (c : ℕ) : (c:ℝ)/(N*a.gcd b) = ((211*c : ℕ):ℝ)/((200*m*lowDivisor a b : ℕ):ℝ) := by
    rw [hg, hN]; push_cast; field_simp; ring
  rw [pairingX, pairingY, e, e, low_kernel_sort, min_div_div_right (Nat.cast_nonneg _),
    max_div_div_right (Nat.cast_nonneg _), ← Nat.cast_min, ← Nat.cast_max, Nat.mul_min_mul_left,
    Nat.mul_max_mul_left, min_comm b a, max_comm b a]
  exact lowPair_le (by positivity) (by gcongr; exact min_le_max) (by positivity)

/-- The double sum of (20a) is at most the value of *finite(m)*. -/
theorem low_finite_le {m : ℕ} (hm : 0 < m) {N : ℝ} (hN : N = m/1.055) {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    100000*(211*25)^2 *
      (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w)) ≤
        lowFiniteValue m := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hN' : 0 < N := by rw [hN]; positivity
  have ht : ((211*25 : ℕ):ℝ)*∑ u ∈ L, a u = (200*m*18 : ℕ) := by
    rw [div_eq_iff hN'.ne'] at hs
    rw [hs, hN]; push_cast; ring
  have hi : Set.InjOn (fun u : ℕ => u-1) (L : Set ℕ) := fun u hu w hw h => by
    have h₁ := (hL u hu).1
    have h₂ := (hL w hw).1
    simp only at h
    omega
  have hc : ∀ u ∈ L, u-1 < lowCut m := fun u hu => by
    obtain ⟨h₁, h₂, -⟩ := hL u hu
    have h₃ : u*(3*211) ≤ 4*(200*m) := by
      rw [show N = 200*m/211 by rw [hN]; ring] at h₂
      have : (u:ℝ)*(3*211) ≤ 4*(200*m) := by linarith
      exact_mod_cast this
    have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 3*211)).mpr h₃
    rw [lowCut]
    omega
  have e {u : ℕ} (hu : u ∈ L) : u-1+1 = u := Nat.sub_add_cancel (hL u hu).1
  have row (u : ℕ) (hu : u ∈ L) : ((211*25 : ℕ):ℝ)*∑ w ∈ L,
      a w*(100000*kernelKPlus auxF (pairingX N u w) (pairingY N u w)) ≤ lowRowBest m u :=
    lowBest_select (fun b => lowEntry m u (b+1)) (· - 1) hi hc (fun w hw => by
      rw [e hw]
      exact lowEntry_le hm hN (hL u hu).1 (hL w hw).1 (hL u hu).2.1 (hL w hw).2.1)
      (fun w hw => (hL w hw).2.2) ht
  refine le_trans (le_of_eq ?_) (lowBest_select (f := fun u => ((211*25 : ℕ):ℝ)*∑ w ∈ L,
    a w*(100000*kernelKPlus auxF (pairingX N u w) (pairingY N u w)))
    (fun u => lowRowBest m (u+1)) (· - 1) hi hc
    (fun u hu => by rw [e hu]; exact row u hu) (fun u hu => (hL u hu).2.2) ht)
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  push_cast; ring

/-- The estimate (20a) at one size from the integer inequality of the program. -/
theorem low_finite {m : ℕ} (hm : 0 < m) (h : LowFiniteAt m) {N : ℝ} (hN : N = m/1.055)
    {L : Finset ℕ} {a : ℕ → ℝ} (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hN' : 0 < N := by rw [hN]; positivity
  have h₁ := low_finite_le hm hN hL hs
  have h₂ : (lowFiniteValue m:ℝ) ≤ 40300*(200*m)^2*25^2 := by exact_mod_cast h
  have e : (200*(m:ℝ))^2 = (211*N)^2 := by rw [hN]; ring
  rw [div_le_iff₀ (by positivity)]
  rw [e] at h₂
  linarith

end LonelyRunner.Gain55
