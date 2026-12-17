module

public import EvenCubes.Support

/-! # Quotient orders in the profile lemma

The full stabilizer of V + V divides both the group order and the size of the
union of cosets meeting V. The cardinal inequalities can thus be checked at
each divisor of the group order.
-/

@[expose] public section

namespace EvenCubes

open Finset Kneser
open scoped Pointwise

variable {g : ℕ} [NeZero g] {V S : Finset (ZMod g)} {f : ZMod g → ℝ}

/-- A numerical bound for the sum-free density at each possible quotient order
gives the same bound for every sum-free subset of the cyclic group. -/
theorem sum_free_of_quotient_bound (hd : Disjoint (V + V) V) (a b : ℕ)
    (hdiv : ∀ d : ℕ, d ∣ g → ∀ k : ℕ, 3 * k ≤ d + 1 → a * k ≤ b * d) :
    a * #V ≤ b * g := by
  rcases V.eq_empty_or_nonempty with rfl | hv
  · simp
  let H := period (V + V)
  have hsep : Disjoint (V + V) (V + H) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨v, hv, u, hu, rfl⟩ := mem_add.mp hy
    apply disjoint_left.mp hd _ hv
    simpa using mem_period.mp (period_neg hu) _ hx
  have hcard : #(V + V) + #(V + H) ≤ g := by
    rw [← card_union_of_disjoint hsep]
    simpa [ZMod.card] using card_le_univ ((V + V) ∪ (V + H))
  have hk : #(V + H) + #(V + H) ≤ #(V + V) + #H := kneser hv hv
  have hsize : 3 * #(V + H) ≤ g + #H := by omega
  have hpos : 0 < #H := card_pos.mpr ⟨0, zero_period _⟩
  have hg : #H ∣ g := by
    have hu : #H ∣ #(univ : Finset (ZMod g)) := by
      exact period_dvd (fun _ _ => mem_period.mpr fun _ _ => mem_univ _)
    simpa [ZMod.card] using hu
  obtain ⟨d, hdg⟩ := hg
  obtain ⟨k, hkv⟩ := dvd_thickening V (V + V)
  change #(V + H) = #H * k at hkv
  have hsmall : 3 * k ≤ d + 1 := by
    apply Nat.le_of_mul_le_mul_left _ hpos
    rw [Nat.mul_left_comm, ← hkv, Nat.mul_add, ← hdg, Nat.mul_one]
    exact hsize
  have h := hdiv d ⟨#H, hdg.trans (Nat.mul_comm ..)⟩ k hsmall
  calc
    a * #V ≤ a * #(V + H) := Nat.mul_le_mul_left _ (card_le_card (extend V (zero_period _)))
    _ = #H * (a * k) := by rw [hkv, Nat.mul_left_comm]
    _ ≤ #H * (b * d) := Nat.mul_le_mul_left _ h
    _ = b * g := by rw [Nat.mul_left_comm, ← hdg]

/-- The ordinary sum-free bound used in Section 1. -/
theorem sum_free_two_fifths (hg : Odd g) (hd : Disjoint (V + V) V) :
    5 * #V ≤ 2 * g := by
  apply sum_free_of_quotient_bound hd
  intro d hdg k hk
  have hodd : Odd d := Odd.of_dvd_nat hg hdg
  obtain ⟨r, hr⟩ := hodd
  by_cases hr' : r < 2
  · interval_cases r <;> omega
  · omega

/-- Quotient estimate. Only orders 2, 5 and 8 could violate the desired inequality
under the integral quotient bound. Coprimality with 30 rules them out. -/
theorem sum_free_four_elevenths (hg : Nat.Coprime g 30) (hd : Disjoint (V + V) V) :
    11 * #V ≤ 4 * g := by
  apply sum_free_of_quotient_bound hd
  intro d hdg k hk
  have hcop : Nat.Coprime d 30 := hg.of_dvd_left hdg
  have hne : d ≠ 2 ∧ d ≠ 5 ∧ d ≠ 8 := by
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> revert hcop <;> decide
  omega

/-- A profile of mean strictly above one third excludes the one-element group. -/
theorem Profile.order_ne_one (P : Profile S f) (hmean : (g : ℝ) / 3 < ∑ i, f i) :
    g ≠ 1 := by
  rintro rfl
  have hs : (1 : ℝ) / 3 < f 0 := by
    simp only [Nat.cast_one, Fintype.sum_unique] at hmean
    convert hmean using 2
  have h0 := P.support 0 (by linarith)
  have hc : IsCoprime (0 : ZMod 1) 0 := ⟨0, 0, Subsingleton.elim _ _⟩
  have ht := P.triple 0 h0 0 h0 (by simpa using h0) hc
  rw [add_zero] at ht
  linarith

/-- Odd-order profile estimate, applied to the admissible shifts of the current profile. -/
theorem Profile.shifts_card {κ : ℝ} (P : Profile S f) (hg : Nat.Coprime g 30)
    (hmean : (1 / 3 + κ) * (g : ℝ) < ∑ i, f i) :
    11 * #(shifts f κ) ≤ 4 * g := by
  have hodd : Odd g := Nat.coprime_two_right.mp (hg.of_dvd_right (by decide))
  apply sum_free_four_elevenths hg
  refine disjoint_left.mpr fun _ h => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp h
  exact P.shifts_sum_free hodd hmean ha hb

end EvenCubes
