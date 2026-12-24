module

public import Paper2UniformShift.GatherSmall
import Mathlib.Tactic

/-! # Five runners, and two groups at the same time

Five runners with different integer speeds meet inside a semicircle. The same method puts a triple
and a pair, or two triples, on short arcs at the same time. -/

@[expose] public section
noncomputable section

namespace Paper2

/-- The time shift `1 / 2 ^ (n + 1)`. -/
theorem exists_half_step (n : ℕ) : ∃ h : Circ,
    (∀ X Y : ℤ, (2 ^ (n + 1) : ℤ) ∣ X - Y → X • h = Y • h) ∧
    (∀ X Y m : ℤ, X - Y = 2 ^ n * m → m % 2 = 1 → X • h = Y • h + half) := by
  obtain ⟨h, hh⟩ := exists_zsmul_eq (n := 2 ^ n) (by positivity) half
  have h2 : ((2 : ℤ) ^ (n + 1)) • h = 0 := by
    rw [pow_succ, mul_comm, mul_smul, hh, two_smul, half_add_half]
  refine ⟨h, fun X Y ⟨m, hm⟩ => ?_, fun X Y m hm hm' => ?_⟩
  · have : X = Y + m * 2 ^ (n + 1) := by linarith
    rw [this, add_smul, mul_smul, h2, smul_zero, add_zero]
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have : X = Y + (k * 2 ^ (n + 1) + 2 ^ n) := by rw [pow_succ]; linarith
    rw [this, add_smul, add_smul, mul_smul, h2, smul_zero, zero_add, hh]

theorem norm_shift {x z t h : Circ} {X A : ℤ} (hX : X • h = A • h) :
    ‖x + X • (t + h) - (z + A • h)‖ = ‖x + X • t - z‖ := by
  congr 1; rw [smul_add, hX]; abel

theorem norm_shift_half {x z t h : Circ} {X A : ℤ} (hX : X • h = A • h + half) :
    ‖x + X • (t + h) - (z + A • h)‖ = 1 / 2 - ‖x + X • t - z‖ := by
  rw [← norm_add_half_eq]; congr 1; rw [smul_add, hX]; abel

theorem exists_mid_quarter (x y : Circ) : ∃ m, ‖x - m‖ ≤ 1 / 4 ∧ ‖y - m‖ ≤ 1 / 4 := by
  obtain ⟨m, h1, h2⟩ := exists_mid x y
  have := norm_circ_le_half (x - y)
  exact ⟨m, by linarith, by linarith⟩

theorem Level.dvd {n : ℕ} {A B C : ℤ} (h : Level n A B C) : (2 ^ n : ℤ) ∣ A - C :=
  let ⟨m, hm, _⟩ := h.2; ⟨m, hm⟩

theorem Level.dvd_of_lt {n m : ℕ} {A B C : ℤ} (h : Level n A B C) (hmn : m < n) :
    (2 ^ (m + 1) : ℤ) ∣ B - A ∧ (2 ^ (m + 1) : ℤ) ∣ C - A := by
  constructor <;> rw [← dvd_neg, neg_sub]
  · exact (pow_dvd_pow 2 (by omega)).trans h.1
  · exact (pow_dvd_pow 2 (by omega)).trans h.dvd

theorem Level.odd {n : ℕ} {A B C : ℤ} (h : Level n A B C) :
    ∃ m, C - A = 2 ^ n * m ∧ m % 2 = 1 :=
  let ⟨m, hm, hm'⟩ := h.2; ⟨-m, by linarith, by omega⟩

theorem exists_meet {A B : ℤ} (hAB : A ≠ B) (a b : Circ) : ∃ t : Circ, a + A • t = b + B • t := by
  obtain ⟨t, ht⟩ := exists_zsmul_eq (sub_ne_zero.2 hAB) (b - a)
  refine ⟨t, ?_⟩
  rw [← sub_eq_zero]
  have : a + A • t - (b + B • t) = (A - B) • t - (b - a) := by rw [sub_smul]; abel
  rw [this, ht, sub_self]

/-- A triple and a pair on arcs of total length at most `1 / 2`, at the same time. -/
theorem Level.triple_pair {n : ℕ} {A B C D E : ℤ} (h : Level n A B C) (hAB : A ≠ B) (hDE : D ≠ E)
    (a b c d e : Circ) : ∃ (t z w : Circ) (ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ ≤ 1 / 4 ∧
      (‖a + A • t - z‖ ≤ ρ₁ ∧ ‖b + B • t - z‖ ≤ ρ₁ ∧ ‖c + C • t - z‖ ≤ ρ₁) ∧
      ‖d + D • t - w‖ ≤ ρ₂ ∧ ‖e + E • t - w‖ ≤ ρ₂ := by
  obtain ⟨m, r, hr, hr'⟩ := exists_two_adic (sub_ne_zero.2 hDE)
  obtain ⟨q, hq, hq'⟩ := h.odd
  rcases lt_trichotomy n m with hnm | rfl | hmn
  · -- the pair meets, and the triple is put into a semicircle
    obtain ⟨t, ht⟩ := exists_meet hDE d e
    obtain ⟨z, h1, h2⟩ := exists_mid_quarter (a + A • t) (b + B • t)
    by_cases h3 : ‖c + C • t - z‖ ≤ 1 / 4
    · exact ⟨t, z, d + D • t, 1 / 4, 0, by norm_num, le_rfl, by norm_num, ⟨h1, h2, h3⟩, by simp,
        by rw [ht]; simp⟩
    · obtain ⟨x, h4, h5⟩ := exists_half_step n
      have hx : D • x = E • x := h4 _ _ (by rw [hr]; exact (pow_dvd_pow 2 hnm).mul_right r)
      refine ⟨t + x, z + A • x, d + D • (t + x), 1 / 4, 0, by norm_num, le_rfl, by norm_num,
        ⟨?_, ?_, ?_⟩, by simp, ?_⟩
      · rwa [norm_shift rfl]
      · rwa [norm_shift (h4 _ _ h.1).symm]
      · rw [norm_shift_half (h5 _ _ q hq hq')]; linarith
      · rw [smul_add, smul_add, ← add_assoc, ← add_assoc, ht, hx]; simp
  · -- both differences change by a half
    obtain ⟨t, ht⟩ := exists_meet hAB a b
    obtain ⟨x, h4, h5⟩ := exists_half_step n
    have key : ∀ t : Circ, a + A • t = b + B • t →
        ‖c + C • t - (a + A • t)‖ + ‖d + D • t - (e + E • t)‖ ≤ 1 / 2 →
        ∃ (t z w : Circ) (ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ ≤ 1 / 4 ∧
        (‖a + A • t - z‖ ≤ ρ₁ ∧ ‖b + B • t - z‖ ≤ ρ₁ ∧ ‖c + C • t - z‖ ≤ ρ₁) ∧
        ‖d + D • t - w‖ ≤ ρ₂ ∧ ‖e + E • t - w‖ ≤ ρ₂ := by
      intro t ht hs
      obtain ⟨z, h1, h2⟩ := exists_mid (c + C • t) (a + A • t)
      obtain ⟨w, h6, h7⟩ := exists_mid (d + D • t) (e + E • t)
      exact ⟨t, z, w, _, _, by positivity, by positivity, by linarith, ⟨h2, by rwa [← ht], h1⟩,
        h6, h7⟩
    by_cases hs : ‖c + C • t - (a + A • t)‖ + ‖d + D • t - (e + E • t)‖ ≤ 1 / 2
    · exact key t ht hs
    · refine key (t + x) ?_ ?_
      · rw [smul_add, smul_add, ← add_assoc, ← add_assoc, ht, h4 _ _ h.1]
      · have h1 : ‖c + C • (t + x) - (a + A • (t + x))‖ = 1 / 2 - ‖c + C • t - (a + A • t)‖ := by
          rw [← norm_shift_half (h5 _ _ q hq hq'), smul_add A, add_assoc]
        have h2 : ‖d + D • (t + x) - (e + E • (t + x))‖ = 1 / 2 - ‖d + D • t - (e + E • t)‖ := by
          rw [← norm_shift_half (h5 _ _ r hr hr'), smul_add E, add_assoc]
        rw [h1, h2]; linarith
  · -- the two differences are adjusted one after the other
    obtain ⟨t, ht, h1⟩ := h.meet hAB a b c
    obtain ⟨x, h4, h5⟩ := exists_half_step m
    obtain ⟨hB, hC⟩ := h.dvd_of_lt hmn
    obtain ⟨z, h2, h3⟩ := exists_mid (c + C • t) (a + A • t)
    by_cases h6 : ‖d + D • t - (e + E • t)‖ ≤ 1 / 4
    · obtain ⟨w, h7, h8⟩ := exists_mid (d + D • t) (e + E • t)
      exact ⟨t, z, w, 1 / 8, 1 / 8, by norm_num, by norm_num, by norm_num,
        ⟨by linarith, by rw [← ht]; linarith, by linarith⟩, by linarith, by linarith⟩
    · have h9 : ‖d + D • (t + x) - (e + E • (t + x))‖ = 1 / 2 - ‖d + D • t - (e + E • t)‖ := by
        rw [← norm_shift_half (h5 _ _ r hr hr'), smul_add E, add_assoc]
      obtain ⟨w, h7, h8⟩ := exists_mid (d + D • (t + x)) (e + E • (t + x))
      refine ⟨t + x, z + A • x, w, 1 / 8, 1 / 8, by norm_num, by norm_num, by norm_num,
        ⟨?_, ?_, ?_⟩, by linarith, by linarith⟩
      · rw [norm_shift rfl]; linarith
      · rw [norm_shift (h4 _ _ hB), ← ht]; linarith
      · rw [norm_shift (h4 _ _ hC)]; linarith

/-- Two triples, each inside a semicircle, at the same time. -/
theorem Level.triple_triple {n m : ℕ} {A B C D E F : ℤ} (h : Level n A B C) (h' : Level m D E F)
    (hnm : m ≤ n) (hAB : A ≠ B) (a b c d e f : Circ) : ∃ t z w : Circ,
      (‖a + A • t - z‖ ≤ 1 / 4 ∧ ‖b + B • t - z‖ ≤ 1 / 4 ∧ ‖c + C • t - z‖ ≤ 1 / 4) ∧
      (‖d + D • t - w‖ ≤ 1 / 4 ∧ ‖e + E • t - w‖ ≤ 1 / 4 ∧ ‖f + F • t - w‖ ≤ 1 / 4) := by
  obtain ⟨t, ht, h1⟩ := h.meet hAB a b c
  obtain ⟨x, h4, h5⟩ := exists_half_step m
  obtain ⟨q, hq, hq'⟩ := h'.odd
  obtain ⟨w, h2, h3⟩ := exists_mid_quarter (d + D • t) (e + E • t)
  have hx : a + A • (t + x) = b + B • (t + x) := by
    rw [smul_add, smul_add, ← add_assoc, ← add_assoc, ht,
      h4 A B ((pow_dvd_pow 2 (by omega)).trans h.1)]
  by_cases h6 : ‖f + F • t - w‖ ≤ 1 / 4
  · exact ⟨t, a + A • t, w, ⟨by simp, by rw [ht]; simp, h1⟩, h2, h3, h6⟩
  · obtain ⟨z, h7, h8⟩ := exists_mid_quarter (a + A • (t + x)) (c + C • (t + x))
    refine ⟨t + x, z, w + D • x, ⟨h7, by rwa [← hx], h8⟩, ?_, ?_, ?_⟩
    · rwa [norm_shift rfl]
    · rwa [norm_shift (h4 _ _ h'.1).symm]
    · rw [norm_shift_half (h5 _ _ q hq hq')]; linarith

section
variable {ι : Type*} {v : ι → ℤ} (α : ι → Circ)

theorem triple_pair {i j k l m : ι} (hij : v i ≠ v j) (hik : v i ≠ v k) (hjk : v j ≠ v k)
    (hlm : v l ≠ v m) : ∃ (t z w : Circ) (ρ₁ ρ₂ : ℝ), 0 ≤ ρ₁ ∧ 0 ≤ ρ₂ ∧ ρ₁ + ρ₂ ≤ 1 / 4 ∧
      (‖α i + v i • t - z‖ ≤ ρ₁ ∧ ‖α j + v j • t - z‖ ≤ ρ₁ ∧ ‖α k + v k • t - z‖ ≤ ρ₁) ∧
      ‖α l + v l • t - w‖ ≤ ρ₂ ∧ ‖α m + v m • t - w‖ ≤ ρ₂ := by
  obtain ⟨n, h | h | h⟩ := exists_level hij hik
  · exact h.triple_pair hij hlm _ _ _ _ _
  · obtain ⟨t, z, w, ρ₁, ρ₂, h1, h2, h3, ⟨h4, h5, h6⟩, h7⟩ :=
      h.triple_pair hik hlm (α i) (α k) (α j) (α l) (α m)
    exact ⟨t, z, w, ρ₁, ρ₂, h1, h2, h3, ⟨h4, h6, h5⟩, h7⟩
  · obtain ⟨t, z, w, ρ₁, ρ₂, h1, h2, h3, ⟨h4, h5, h6⟩, h7⟩ :=
      h.triple_pair hjk hlm (α j) (α k) (α i) (α l) (α m)
    exact ⟨t, z, w, ρ₁, ρ₂, h1, h2, h3, ⟨h6, h4, h5⟩, h7⟩

theorem triple_triple {i j k l m n : ι} (hij : v i ≠ v j) (hik : v i ≠ v k) (hjk : v j ≠ v k)
    (hlm : v l ≠ v m) (hln : v l ≠ v n) (hmn : v m ≠ v n) : ∃ t z w : Circ,
      (‖α i + v i • t - z‖ ≤ 1 / 4 ∧ ‖α j + v j • t - z‖ ≤ 1 / 4 ∧ ‖α k + v k • t - z‖ ≤ 1 / 4) ∧
      (‖α l + v l • t - w‖ ≤ 1 / 4 ∧ ‖α m + v m • t - w‖ ≤ 1 / 4 ∧
        ‖α n + v n • t - w‖ ≤ 1 / 4) := by
  have key : ∀ {p q : ℕ} {i j k l m n : ι}, Level p (v i) (v j) (v k) → Level q (v l) (v m) (v n) →
      v i ≠ v j → v l ≠ v m → ∃ t z w : Circ,
      (‖α i + v i • t - z‖ ≤ 1 / 4 ∧ ‖α j + v j • t - z‖ ≤ 1 / 4 ∧ ‖α k + v k • t - z‖ ≤ 1 / 4) ∧
      (‖α l + v l • t - w‖ ≤ 1 / 4 ∧ ‖α m + v m • t - w‖ ≤ 1 / 4 ∧
        ‖α n + v n • t - w‖ ≤ 1 / 4) := by
    intro p q i j k l m n h h' hij hlm
    rcases le_total q p with hpq | hpq
    · exact h.triple_triple h' hpq hij _ _ _ _ _ _
    · obtain ⟨t, z, w, h1, h2⟩ := h'.triple_triple h hpq hlm (α l) (α m) (α n) (α i) (α j) (α k)
      exact ⟨t, w, z, h2, h1⟩
  obtain ⟨p, h | h | h⟩ := exists_level hij hik <;> obtain ⟨q, h' | h' | h'⟩ := exists_level hlm hln
  · exact key h h' hij hlm
  · obtain ⟨t, z, w, h1, h2, h3, h4⟩ := key h h' hij hln; exact ⟨t, z, w, h1, h2, h4, h3⟩
  · obtain ⟨t, z, w, h1, h2, h3, h4⟩ := key h h' hij hmn; exact ⟨t, z, w, h1, h4, h2, h3⟩
  · obtain ⟨t, z, w, ⟨g1, g2, g3⟩, h2⟩ := key h h' hik hlm; exact ⟨t, z, w, ⟨g1, g3, g2⟩, h2⟩
  · obtain ⟨t, z, w, ⟨g1, g2, g3⟩, h2, h3, h4⟩ := key h h' hik hln
    exact ⟨t, z, w, ⟨g1, g3, g2⟩, h2, h4, h3⟩
  · obtain ⟨t, z, w, ⟨g1, g2, g3⟩, h2, h3, h4⟩ := key h h' hik hmn
    exact ⟨t, z, w, ⟨g1, g3, g2⟩, h4, h2, h3⟩
  · obtain ⟨t, z, w, ⟨g1, g2, g3⟩, h2⟩ := key h h' hjk hlm; exact ⟨t, z, w, ⟨g3, g1, g2⟩, h2⟩
  · obtain ⟨t, z, w, ⟨g1, g2, g3⟩, h2, h3, h4⟩ := key h h' hjk hln
    exact ⟨t, z, w, ⟨g3, g1, g2⟩, h2, h4, h3⟩
  · obtain ⟨t, z, w, ⟨g1, g2, g3⟩, h2, h3, h4⟩ := key h h' hjk hmn
    exact ⟨t, z, w, ⟨g3, g1, g2⟩, h4, h2, h3⟩

/-- The indices `i, j, k, l, m` within `ρ` of one point at some time. -/
def Five (v : ι → ℤ) (α : ι → Circ) (ρ : ℝ) (i j k l m : ι) : Prop := ∃ t c : Circ,
  ‖α i + v i • t - c‖ ≤ ρ ∧ ‖α j + v j • t - c‖ ≤ ρ ∧ ‖α k + v k • t - c‖ ≤ ρ ∧
  ‖α l + v l • t - c‖ ≤ ρ ∧ ‖α m + v m • t - c‖ ≤ ρ

theorem five_four_one {i j k l m : ι} (h : [v i, v j, v k, v l].Nodup) (h1 : v i % 2 = v j % 2)
    (h2 : v i % 2 = v k % 2) (h3 : v i % 2 = v l % 2) (h4 : v i % 2 ≠ v m % 2) :
    Five v α (1 / 4) i j k l m := by
  obtain ⟨t, z, h⟩ := gathers_four (inj4 h) ![α i, α j, α k, α l]
  obtain ⟨t', c, h5, h6⟩ := exists_join Nat.prime_two (A := v i) (D := v m) (by push_cast; omega)
    t z (α m + v m • t) (ρ₁ := 3 / 16) (ρ₂ := 0) (R := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨t', c, h5 _ _ (by simp) (h 0), h5 _ _ (by push_cast; omega) (h 1),
    h5 _ _ (by push_cast; omega) (h 2), h5 _ _ (by push_cast; omega) (h 3),
    h6 _ _ (by simp) (by simp)⟩

theorem five_three_two {i j k l m : ι} (h : [v i, v j, v k].Nodup) (hlm : v l ≠ v m)
    (h1 : v i % 2 = v j % 2) (h2 : v i % 2 = v k % 2) (h3 : v l % 2 = v m % 2)
    (h4 : v i % 2 ≠ v l % 2) : Five v α (1 / 4) i j k l m := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨t, z, w, ρ₁, ρ₂, hρ₁, hρ₂, hρ, ⟨g1, g2, g3⟩, g4, g5⟩ :=
    triple_pair α h.1.1 h.1.2 h.2.1 hlm
  obtain ⟨t', c, h5, h6⟩ := exists_join Nat.prime_two (A := v i) (D := v l) (by push_cast; omega)
    t z w (ρ₁ := ρ₁) (ρ₂ := ρ₂) (R := 1 / 4) (by linarith) (by linarith)
    (by norm_num; linarith)
  exact ⟨t', c, h5 _ _ (by simp) g1, h5 _ _ (by push_cast; omega) g2,
    h5 _ _ (by push_cast; omega) g3, h6 _ _ (by simp) g4, h6 _ _ (by push_cast; omega) g5⟩

end

/-- Five runners with different speeds meet inside a semicircle. -/
theorem gathers_five {v : Fin 5 → ℤ} (hv : Function.Injective v) : Gathers v (1 / 4) := by
  obtain ⟨s, m, u, hs, hu, hp⟩ := exists_primitive ⟨1, hv.ne (by decide)⟩
  refine Gathers.scale hs hu fun α => ?_
  have hu' : Function.Injective u := fun i j h => hv (by rw [hu, hu, h])
  have hp2 : ¬∀ i j, (2 : ℤ) ∣ u i - u j := fun h => by
    have := hp 2 h; rw [Int.isUnit_iff] at this; omega
  have fin : ∀ i j k l m : Fin 5, (∀ x, x ∈ [i, j, k, l, m]) → Five u α (1 / 4) i j k l m →
      ∃ t c : Circ, ∀ i, ‖α i + u i • t - c‖ ≤ 1 / 4 := by
    rintro i j k l m hx ⟨t, c, h1, h2, h3, h4, h5⟩
    refine ⟨t, c, fun x => ?_⟩
    have := hx x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> assumption
  have k41 : ∀ i j k l m : Fin 5, [i, j, k, l, m].Nodup → (∀ x, x ∈ [i, j, k, l, m]) →
      (u i % 2 = u j % 2 ∧ u i % 2 = u k % 2 ∧ u i % 2 = u l % 2 ∧ u i % 2 ≠ u m % 2) →
      ∃ t c : Circ, ∀ i, ‖α i + u i • t - c‖ ≤ 1 / 4 := by
    intro i j k l m hn hx ⟨h1, h2, h3, h4⟩
    refine fin i j k l m hx (five_four_one α ?_ h1 h2 h3 h4)
    exact List.Nodup.map hu' (l := [i, j, k, l]) (hn.sublist (by simp))
  have k32 : ∀ i j k l m : Fin 5, [i, j, k, l, m].Nodup → (∀ x, x ∈ [i, j, k, l, m]) →
      (u i % 2 = u j % 2 ∧ u i % 2 = u k % 2 ∧ u l % 2 = u m % 2 ∧ u i % 2 ≠ u l % 2) →
      ∃ t c : Circ, ∀ i, ‖α i + u i • t - c‖ ≤ 1 / 4 := by
    intro i j k l m hn hx ⟨h1, h2, h3, h4⟩
    refine fin i j k l m hx (five_three_two α ?_ (hu'.ne ?_) h1 h2 h3 h4)
    · exact List.Nodup.map hu' (l := [i, j, k]) (hn.sublist (by simp))
    · rintro rfl; simp at hn
  have par : ∀ i, u i % 2 = 0 ∨ u i % 2 = 1 := fun i => by omega
  have hp3 : ¬(u 0 % 2 = u 1 % 2 ∧ u 0 % 2 = u 2 % 2 ∧ u 0 % 2 = u 3 % 2 ∧
      u 0 % 2 = u 4 % 2) := by
    rintro ⟨h1, h2, h3, h4⟩
    have h5 : ∀ i, u 0 % 2 = u i % 2 := by
      intro i; fin_cases i <;> first | rfl | assumption
    exact hp2 fun i j => by have := h5 i; have := h5 j; omega
  rcases par 0 with h0 | h0 <;> rcases par 1 with h1 | h1 <;> rcases par 2 with h2 | h2 <;>
    rcases par 3 with h3 | h3 <;> rcases par 4 with h4 | h4 <;> first
    | (exfalso; omega)
    | exact k41 0 1 2 3 4 (by decide) (by decide) (by omega)
    | exact k41 0 1 2 4 3 (by decide) (by decide) (by omega)
    | exact k41 0 1 3 4 2 (by decide) (by decide) (by omega)
    | exact k41 0 2 3 4 1 (by decide) (by decide) (by omega)
    | exact k41 1 2 3 4 0 (by decide) (by decide) (by omega)
    | exact k32 0 1 2 3 4 (by decide) (by decide) (by omega)
    | exact k32 0 1 3 2 4 (by decide) (by decide) (by omega)
    | exact k32 0 1 4 2 3 (by decide) (by decide) (by omega)
    | exact k32 0 2 3 1 4 (by decide) (by decide) (by omega)
    | exact k32 0 2 4 1 3 (by decide) (by decide) (by omega)
    | exact k32 0 3 4 1 2 (by decide) (by decide) (by omega)
    | exact k32 1 2 3 0 4 (by decide) (by decide) (by omega)
    | exact k32 1 2 4 0 3 (by decide) (by decide) (by omega)
    | exact k32 1 3 4 0 2 (by decide) (by decide) (by omega)
    | exact k32 2 3 4 0 1 (by decide) (by decide) (by omega)

end Paper2
