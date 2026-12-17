module

public import EvenCubes.GroupReduction

/-! # Bounds for exceptional cycle partitions in §7 of the odd-order paper -/

@[expose] public section

open Equiv Filter Asymptotics Finset

namespace EvenCubes

/-- In each divisor pair at least one entry is at most the square root. -/
theorem card_divisors_le_two_sqrt (n : ℕ) : n.divisors.card ≤ 2 * n.sqrt := by
  let S := Ioc 0 n.sqrt
  have hsub : n.divisors ⊆ S ∪ S.image (n / ·) := by
    intro d hd
    have hd0 := Nat.pos_of_mem_divisors hd
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hd
    by_cases hs : d ≤ n.sqrt
    · exact mem_union_left _ (mem_Ioc.mpr ⟨hd0, hs⟩)
    · have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hd0
      have hle : n / d ≤ n.sqrt := by
        by_contra! h
        have hlarge := Nat.mul_le_mul (Nat.lt_of_not_ge hs) h
        rw [Nat.mul_div_cancel' hd] at hlarge
        exact (Nat.sqrt_lt.mp (Nat.lt_succ_self n.sqrt)).not_ge hlarge
      exact mem_union_right _ (mem_image.mpr
        ⟨n / d, mem_Ioc.mpr ⟨hq, hle⟩, Nat.div_div_self hd hn⟩)
  have hcard : S.card = n.sqrt := by simp [S]
  calc
    _ ≤ (S ∪ S.image (n / ·)).card := card_le_card hsub
    _ ≤ S.card + S.card := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    _ = _ := by rw [hcard, two_mul]

/-- A quadratic count times the divisor function is subcubic. -/
theorem small_of_quadratic_divisor_bound (f : ℕ → ℕ)
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (f n : ℝ) ≤ C * (n : ℝ)^2 * n.divisors.card) :
    (fun n => (f n : ℝ)) =o[atTop] (fun n => (n : ℝ)^3) := by
  obtain ⟨C, hC⟩ := h
  apply isLittleO_iff.mpr
  intro ε hε
  filter_upwards [hC, (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (2 * |C| / ε)] with n hn hs
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hdiv : (n.divisors.card : ℝ) ≤ 2 * Real.sqrt n := by
    calc
      _ ≤ 2 * (n.sqrt : ℝ) := by exact_mod_cast card_divisors_le_two_sqrt n
      _ ≤ _ := mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)
  have hεn : 2 * |C| ≤ Real.sqrt n * ε := (div_le_iff₀ hε).mp hs
  calc
    _ ≤ C * (n : ℝ)^2 * n.divisors.card := hn
    _ ≤ |C| * (n : ℝ)^2 * n.divisors.card := by gcongr; exact le_abs_self C
    _ ≤ |C| * (n : ℝ)^2 * (2 * Real.sqrt n) := by gcongr
    _ = 2 * |C| * ((n : ℝ)^2 * Real.sqrt n) := by ring
    _ ≤ Real.sqrt n * ε * ((n : ℝ)^2 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_right hεn (by positivity)
    _ = ε * (n : ℝ)^2 * (Real.sqrt n)^2 := by ring
    _ = ε * (n : ℝ)^3 := by rw [Real.sq_sqrt (by positivity)]; ring

/-- The quantitative subgroup estimate suffices for the lower limit argument. -/
theorem exceptional_small
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ((exceptional n).card : ℝ) ≤ C * (n : ℝ)^2 * n.divisors.card) :
    (fun n : ℕ => ((exceptional n).card : ℝ)) =o[atTop] (fun n => (n : ℝ)^3) :=
  small_of_quadratic_divisor_bound (fun n => (exceptional n).card) h

/-- Ordered compositions with a part equal to one or with a repeated part.
These include all the types from cases 6–8 and 10 in §7 of the odd-order paper. -/
def oneOrRepeated (n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (range n ×ˢ range n ×ˢ range n).filter fun (x, y, z) =>
    let w := n - x - y - z
    0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z < n ∧
      (x = 1 ∨ y = 1 ∨ z = 1 ∨ w = 1 ∨
        x = y ∨ x = z ∨ y = z ∨ x = w ∨ y = w ∨ z = w)

/-- Fix two free coordinates. For each choice of a singleton position or
a pair of equal positions there is at most one completion. -/
private def completions (n : ℕ) (v : ℕ × ℕ) : List (ℕ × ℕ × ℕ) :=
  let (a, b) := v
  let c := n - a - b
  [(1, a, b), (a, 1, b), (a, b, 1), (a, b, c - 1),
   (a, a, b), (a, b, a), (a, b, b),
   (c / 2, a, b), (a, c / 2, b), (a, b, c / 2)]

theorem card_oneOrRepeated (n : ℕ) : (oneOrRepeated n).card ≤ 10 * n^2 := by
  let S := range n ×ˢ range n
  let T := fun v => (completions n v).toFinset
  have hsub : oneOrRepeated n ⊆ S.biUnion T := by
    rintro ⟨x, y, z⟩ h
    simp only [oneOrRepeated, mem_filter, mem_product] at h
    obtain ⟨⟨hx, hy, hz⟩, _, _, _, hlt, h⟩ := h
    have hxy : (x, y) ∈ S := mem_product.mpr ⟨hx, hy⟩
    have hxz : (x, z) ∈ S := mem_product.mpr ⟨hx, hz⟩
    have hyz : (y, z) ∈ S := mem_product.mpr ⟨hy, hz⟩
    rw [mem_biUnion]
    rcases h with h | h | h | h | h | h | h | h | h | h
    · refine ⟨_, hyz, ?_⟩
      simp [T, completions, h]
    · refine ⟨_, hxz, ?_⟩
      simp [T, completions, h]
    · refine ⟨_, hxy, ?_⟩
      simp [T, completions, h]
    · refine ⟨_, hxy, ?_⟩
      simp [T, completions, show z = n - x - y - 1 by omega]
    · refine ⟨_, hxz, ?_⟩
      simp [T, completions, h]
    · refine ⟨_, hxy, ?_⟩
      simp [T, completions, h]
    · refine ⟨_, hxy, ?_⟩
      simp [T, completions, h]
    · refine ⟨_, hyz, ?_⟩
      simp [T, completions, show x = (n - y - z) / 2 by omega]
    · refine ⟨_, hxz, ?_⟩
      simp [T, completions, show y = (n - x - z) / 2 by omega]
    · refine ⟨_, hxy, ?_⟩
      simp [T, completions, show z = (n - x - y) / 2 by omega]
  calc
    _ ≤ ∑ v ∈ S, (T v).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ S.card • (10 : ℕ) := by
      apply sum_le_card_nsmul
      intro v _
      exact (List.toFinset_card_le _).trans (by simp [completions])
    _ = 10 * n^2 := by simp [S, pow_two, mul_comm]

theorem oneOrRepeated_small :
    (fun n : ℕ => ((oneOrRepeated n).card : ℝ)) =o[atTop] (fun n => (n : ℝ)^3) := by
  apply small_of_quadratic_divisor_bound (fun n => (oneOrRepeated n).card)
  refine ⟨10, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hd : 0 < n.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  exact_mod_cast (card_oneOrRepeated n).trans (Nat.le_mul_of_pos_right _ hd)

/-- It suffices to count the remaining types, whose four parts are distinct
and greater than one. -/
theorem exceptional_small_of_sdiff_bound
    (h : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ((exceptional n \ oneOrRepeated n).card : ℝ) ≤ C * (n : ℝ)^2 * n.divisors.card) :
    (fun n : ℕ => ((exceptional n).card : ℝ)) =o[atTop] (fun n => (n : ℝ)^3) := by
  obtain ⟨C, hC⟩ := h
  apply exceptional_small
  refine ⟨C + 10, ?_⟩
  filter_upwards [hC, eventually_ge_atTop (1 : ℕ)] with n hn hpos
  have hd : 0 < n.divisors.card := card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hpart : ((exceptional n ∩ oneOrRepeated n).card : ℝ) ≤
      10 * (n : ℝ)^2 * n.divisors.card := by
    exact_mod_cast ((card_le_card inter_subset_right).trans (card_oneOrRepeated n)).trans
      (Nat.le_mul_of_pos_right _ hd)
  rw [← card_sdiff_add_card_inter (exceptional n) (oneOrRepeated n), Nat.cast_add,
    add_mul, add_mul]
  exact add_le_add hn hpart

end EvenCubes
