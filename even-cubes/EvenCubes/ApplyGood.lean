module

public import EvenCubes.Direction
public import EvenCubes.UpperHalfResidues

/-! # Arithmetic and row tests for the second use of the profile lemma

The row modulus records all small prime powers in the chosen total.
Projection to the gcd with n tests only shared prime divisors.
-/

@[expose] public section
namespace EvenCubes.Screen
open Finset Counts UpperHalf

variable {n m g L t : ℕ} {κ : ℝ} {A Z : Finset ℕ}

theorem complete_good (ho : Odd m) (h3 : ¬ 3 ∣ m) (he : Reciprocal.good L m) :
    Complete m (period L 1) L := by
  intro p hp hl hd
  have h5 : 5 ≤ p := by
    have := hp.two_le
    have h2 : p ≠ 2 := fun h => ho.not_two_dvd_nat (h ▸ hd)
    have h3' : p ≠ 3 := fun h => h3 (h ▸ hd)
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  have hmem : p ∈ primes L 1 :=
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hl⟩,hp,hp.not_dvd_one⟩
  exact ⟨dvd_prod_of_mem (fun r => r^5) hmem,
    he.1 _ (mem_filter.mpr ⟨mem_Icc.mpr ⟨h5,hl⟩,hp⟩)⟩

theorem good_reciprocals (he : Reciprocal.good L m)
    (hg : g ∣ period L 1) (hm : g ∣ m) :
    (∑ p ∈ g.primeFactors with 7 ≤ p, 1 / (p : ℝ)) ≤
      (if 5 ∣ g then 1 / 25 else 1 / 5) := by
  have hs : g.primeFactors.filter (7 ≤ ·) ⊆
      Eligible.hits ((Reciprocal.primes L).erase 5) m := by
    intro p hp
    obtain ⟨hp,h7⟩ := mem_filter.mp hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have hL := (mem_Icc.mp (mem_filter.mp (supported hp (hd.trans hg))).1).2
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hL⟩,hp⟩⟩,hd.trans hm⟩
  have h := (Rat.cast_le (K := ℝ)).mpr he.2
  unfold Eligible.mass at h
  push_cast at h
  refine le_trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity) ?_
  refine h.trans ?_
  split_ifs <;> norm_num
  exact (show ¬5 ∣ m from by assumption) (dvd_trans (by assumption : 5 ∣ g) hm)

/-- Convert the overlap bound with denominator t to row density with
denominator m/g. -/
theorem window_rows [NeZero g] (hw : Window t m A Z κ)
    (hd : g ∣ m) (hb : (3:ℝ)*g ≤ κ*t) (i : ZMod g) :
    localF t m A Z κ i * (↑(m/g : ℕ) : ℝ) ≤ count Z i := by
  by_cases hi : 0 < localF t m A Z κ i
  · apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (NeZero.pos g) : (0:ℝ) < g)
    rw [mul_left_comm, ← Nat.cast_mul, Nat.mul_div_cancel' hd]
    exact (mul_le_mul (le_add_of_nonneg_right hw.pos.le) (Nat.cast_le.mpr hw.le)
      (Nat.cast_nonneg _) (add_pos hi hw.pos).le).trans (hw.overlap hd hb i hi)
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)

theorem window_profile (w : Window t m A Z κ) (hz : Clean n m L Z)
    (hL : 1 ≤ κ*L) (ho : Odd m) (h3 : ¬ 3 ∣ m) (he : Reciprocal.good L m)
    (hg : g = m.gcd (period L 1)) [NeZero g] (hb : (3:ℝ)*g ≤ κ*t) :
    Projected (project g n) (Z.image (Nat.cast : ℕ → ZMod g)) (localF t m A Z κ) := by
  subst g
  have hh := complete_good ho h3 he
  exact w.profile _ (Nat.gcd_dvd_left ..) hb (hh.tests hz).2 (hh.small w.total w.pos hL)

end EvenCubes.Screen
