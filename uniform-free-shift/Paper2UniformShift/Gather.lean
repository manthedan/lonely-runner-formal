module

public import Paper2UniformShift.Defs
public import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Tactic

/-! # Gathering a few runners on a short arc

`Gathers v ρ` says that runners with integer speeds `v i` and arbitrary starting points are, at some
common time, all within `ρ` of one point of the circle. The antipode of that point is then at
distance at least `1 / 2 - ρ` from every runner, which bounds the free-shift separation from below.

The tools are elementary: a merge of two arcs, and a time shift by a multiple of `1 / q` that moves
one residue class of speeds modulo `q` against another. -/

@[expose] public section
noncomputable section

namespace Paper2

/-- Runners with speeds `v` and arbitrary phases are all within `ρ` of one point at some time. -/
def Gathers {ι : Type*} (v : ι → ℤ) (ρ : ℝ) : Prop :=
  ∀ α : ι → Circ, ∃ t c : Circ, ∀ i, ‖α i + v i • t - c‖ ≤ ρ

/-! ### The circle -/

/-- The point `1 / 2` of the circle. -/
def half : Circ := ((1 / 2 : ℝ) : Circ)

theorem half_add_half : half + half = 0 := by
  rw [half, ← AddCircle.coe_add]; norm_num

theorem coe_int_eq_zero (n : ℤ) : (((n : ℤ) : ℝ) : Circ) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨n, by simp⟩

theorem norm_coe_le_abs (r : ℝ) : ‖(r : Circ)‖ ≤ |r| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le r 0

theorem norm_circ_le_half (x : Circ) : ‖x‖ ≤ 1 / 2 := by
  simpa using AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := x)

/-- The shortest real representative. -/
theorem exists_short (x : Circ) : ∃ r : ℝ, (r : Circ) = x ∧ |r| = ‖x‖ ∧ |r| ≤ 1 / 2 := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  refine ⟨y - round y, ?_, ?_, abs_sub_round y⟩
  · rw [AddCircle.coe_sub, coe_int_eq_zero, sub_zero]
  · exact (UnitAddCircle.norm_eq (x := y)).symm

theorem norm_add_half_eq (x : Circ) : ‖x + half‖ = 1 / 2 - ‖x‖ := by
  obtain ⟨r, rfl, h, h1⟩ := exists_short x
  rw [← h]
  rcases le_total 0 r with h0 | h0
  · have : (r : Circ) + half = ((r - 1 / 2 : ℝ) : Circ) := by
      rw [half, ← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub]; norm_num
    rw [abs_of_nonneg h0] at h1 ⊢
    rw [this, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2, abs_of_nonpos] <;>
      first | linarith | (rw [abs_of_nonpos] <;> norm_num <;> linarith)
  · rw [abs_of_nonpos h0] at h1 ⊢
    rw [half, ← AddCircle.coe_add, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2,
      abs_of_nonneg] <;> first | linarith | (rw [abs_of_nonneg] <;> norm_num <;> linarith)

theorem exists_zsmul_eq {n : ℤ} (hn : n ≠ 0) (y : Circ) : ∃ t : Circ, n • t = y := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  refine ⟨((y / n : ℝ) : Circ), ?_⟩
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ this]

/-- Two arcs with radii `ρ₁, ρ₂` lie in one arc of radius `R`. -/
theorem exists_merge (c₁ c₂ : Circ) {ρ₁ ρ₂ R : ℝ} (h₁ : ρ₁ ≤ R) (h₂ : ρ₂ ≤ R)
    (h : ρ₁ + ρ₂ + ‖c₁ - c₂‖ ≤ 2 * R) :
    ∃ c, ‖c₁ - c‖ ≤ R - ρ₁ ∧ ‖c₂ - c‖ ≤ R - ρ₂ := by
  obtain ⟨r, hr, h3, -⟩ := exists_short (c₁ - c₂)
  rw [← h3] at h
  -- move from `c₁` towards `c₂` by `min |r| (R - ρ₁)`
  obtain ⟨s, hs1, hs2⟩ : ∃ s : ℝ, |s| ≤ R - ρ₁ ∧ |r - s| ≤ R - ρ₂ := by
    rcases le_total 0 r with h0 | h0
    · rw [abs_of_nonneg h0] at h
      rcases le_total r (R - ρ₁) with h4 | h4
      · exact ⟨r, by rwa [abs_of_nonneg h0], by simpa using h₂⟩
      · exact ⟨R - ρ₁, by rw [abs_of_nonneg (by linarith)],
          by rw [abs_of_nonneg (by linarith)]; linarith⟩
    · rw [abs_of_nonpos h0] at h
      rcases le_total (-r) (R - ρ₁) with h4 | h4
      · exact ⟨r, by rwa [abs_of_nonpos h0], by simpa using h₂⟩
      · exact ⟨-(R - ρ₁), by rw [abs_neg, abs_of_nonneg (by linarith)],
          by rw [abs_of_nonpos (by linarith)]; linarith⟩
  refine ⟨c₁ - (s : Circ), ?_, ?_⟩
  · rw [sub_sub_cancel]; exact (norm_coe_le_abs s).trans hs1
  · have : c₂ - (c₁ - (s : Circ)) = -((r - s : ℝ) : Circ) := by
      rw [AddCircle.coe_sub, hr]; abel
    rw [this, norm_neg]; exact (norm_coe_le_abs _).trans hs2

theorem exists_mid (x y : Circ) : ∃ m, ‖x - m‖ ≤ ‖x - y‖ / 2 ∧ ‖y - m‖ ≤ ‖x - y‖ / 2 := by
  have h := norm_nonneg (x - y)
  obtain ⟨m, h1, h2⟩ := exists_merge x y (ρ₁ := 0) (ρ₂ := 0) (R := ‖x - y‖ / 2)
    (by linarith) (by linarith) (by linarith)
  exact ⟨m, by simpa using h1, by simpa using h2⟩

/-- Members of two arcs lie in the merged arc. -/
theorem exists_common (c₁ c₂ : Circ) {ρ₁ ρ₂ R : ℝ} (h₁ : ρ₁ ≤ R) (h₂ : ρ₂ ≤ R)
    (h : ρ₁ + ρ₂ + ‖c₁ - c₂‖ ≤ 2 * R) :
    ∃ c, (∀ x, ‖x - c₁‖ ≤ ρ₁ → ‖x - c‖ ≤ R) ∧ (∀ x, ‖x - c₂‖ ≤ ρ₂ → ‖x - c‖ ≤ R) := by
  obtain ⟨c, h3, h4⟩ := exists_merge c₁ c₂ h₁ h₂ h
  refine ⟨c, fun x hx => ?_, fun x hx => ?_⟩
  · linarith [norm_sub_le_norm_sub_add_norm_sub x c₁ c]
  · linarith [norm_sub_le_norm_sub_add_norm_sub x c₂ c]

/-! ### Equispaced times -/

/-- Among the times `h` with `p h = 0`, the multiples `q h` are equispaced with step
`gcd p q / |p|`. -/
theorem exists_equi {p : ℤ} (hp : p ≠ 0) (q : ℤ) (y : Circ) :
    ∃ h : Circ, p • h = 0 ∧ ‖y + q • h‖ ≤ (Int.gcd p q : ℝ) / (2 * |(p : ℝ)|) := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  set d : ℝ := (Int.gcd p q : ℝ) with hd
  have hd0 : 0 < d := by
    rw [hd]; exact_mod_cast Int.gcd_pos_of_ne_zero_left q hp
  have hb : d = p * Int.gcdA p q + q * Int.gcdB p q := by
    rw [hd]; exact_mod_cast Int.gcd_eq_gcd_ab p q
  set m : ℤ := round (-(y * p / d)) with hm
  refine ⟨((m * Int.gcdB p q / p : ℝ) : Circ), ?_, ?_⟩
  · rw [← AddCircle.coe_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hp']
    have : (m * Int.gcdB p q : ℝ) = ((m * Int.gcdB p q : ℤ) : ℝ) := by push_cast; ring
    rw [this, coe_int_eq_zero]
  · have h1 : ((y : ℝ) : Circ) + q • ((m * Int.gcdB p q / p : ℝ) : Circ)
        = ((y + m * d / p : ℝ) : Circ) := by
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_add, ← sub_eq_zero, ← AddCircle.coe_sub]
      have : y + q • (m * Int.gcdB p q / p : ℝ) - (y + m * d / p)
          = ((-(m * Int.gcdA p q) : ℤ) : ℝ) := by
        rw [hb, zsmul_eq_mul]; push_cast; field_simp; ring
      rw [this, coe_int_eq_zero]
    change ‖((y : ℝ) : Circ) + _‖ ≤ _
    rw [h1]
    refine (norm_coe_le_abs _).trans ?_
    have h2 : y + m * d / p = -(d / p) * (-(y * p / d) - m) := by
      field_simp; ring
    rw [h2, abs_mul, abs_neg, abs_div, abs_of_pos hd0]
    have h3 := abs_sub_round (-(y * p / d))
    rw [← hm] at h3
    have h4 : 0 < d / |(p : ℝ)| := by positivity
    calc d / |(p : ℝ)| * |-(y * p / d) - m| ≤ d / |(p : ℝ)| * (1 / 2) := by gcongr
      _ = d / (2 * |(p : ℝ)|) := by field_simp

/-- If `p ∤ q`, some time with `p h = 0` brings `y + q h` within `1 / 4` of zero. -/
theorem exists_equi_quarter {p q : ℤ} (hp : p ≠ 0) (hpq : ¬p ∣ q) (y : Circ) :
    ∃ h : Circ, p • h = 0 ∧ ‖y + q • h‖ ≤ 1 / 4 := by
  obtain ⟨h, h1, h2⟩ := exists_equi hp q y
  refine ⟨h, h1, h2.trans ?_⟩
  obtain ⟨m, hm⟩ : (Int.gcd p q : ℤ) ∣ p := Int.gcd_dvd_left ..
  have hg : (0 : ℝ) < Int.gcd p q := by exact_mod_cast Int.gcd_pos_of_ne_zero_left q hp
  have h3 : 2 ≤ |m| := by
    by_contra h4
    have h5 : m = 0 ∨ m = 1 ∨ m = -1 := by
      have := abs_lt.1 (not_le.1 h4); omega
    have h6 : (Int.gcd p q : ℤ) ∣ q := Int.gcd_dvd_right ..
    rcases h5 with rfl | rfl | rfl
    · exact hp (by simpa using hm)
    · exact hpq (by rw [hm]; simpa using h6)
    · exact hpq (by rw [hm]; simpa using h6)
  have h4 : |(p : ℝ)| = Int.gcd p q * |(m : ℝ)| := by
    have : (p : ℝ) = Int.gcd p q * m := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos hg]
  have h5 : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast h3
  rw [h4, div_le_iff₀ (by positivity)]
  nlinarith

/-! ### Moving one residue class against another -/

/-- Let `q` be prime and `q ∤ A - D`. A shift of the time by a multiple of `1 / q` moves the runners
with speeds congruent to `A` rigidly, those with speeds congruent to `D` rigidly, and brings the
two reference points `z`, `w` within `1 / (2 q)` of each other. -/
theorem exists_align {q : ℕ} (hq : q.Prime) {A D : ℤ} (hAD : ¬(q : ℤ) ∣ A - D) (t z w : Circ) :
    ∃ t' z' w' : Circ, ‖z' - w'‖ ≤ 1 / (2 * q) ∧
      (∀ (X : ℤ) (x : Circ), (q : ℤ) ∣ A - X → x + X • t' - z' = x + X • t - z) ∧
      (∀ (X : ℤ) (x : Circ), (q : ℤ) ∣ D - X → x + X • t' - w' = x + X • t - w) := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  obtain ⟨h, h1, h2⟩ := exists_equi hq0 (A - D) (z - w)
  have hg : Int.gcd (q : ℤ) (A - D) = 1 := by
    rw [← Int.isCoprime_iff_gcd_eq_one]
    exact (Prime.coprime_iff_not_dvd (Nat.prime_iff_prime_int.1 hq)).2 hAD
  have key : ∀ {B X : ℤ}, (q : ℤ) ∣ B - X → X • h = B • h := by
    rintro B X ⟨m, hm⟩
    have : X = B - m * q := by linarith
    rw [this, sub_smul, mul_smul, h1, smul_zero, sub_zero]
  refine ⟨t + h, z + A • h, w + D • h, ?_, fun X x hX => ?_, fun X x hX => ?_⟩
  · have : z + A • h - (w + D • h) = z - w + (A - D) • h := by rw [sub_smul]; abel
    rw [this]
    refine h2.trans_eq ?_
    rw [hg]; simp
  · rw [smul_add, key hX]; abel
  · rw [smul_add, key hX]; abel

/-- The two residue classes modulo a prime `q`, gathered separately with radii `ρ₁`, `ρ₂` at time
`t`, are gathered together at another time. -/
theorem exists_join {q : ℕ} (hq : q.Prime) {A D : ℤ} (hAD : ¬(q : ℤ) ∣ A - D) (t z w : Circ)
    {ρ₁ ρ₂ R : ℝ} (h₁ : ρ₁ ≤ R) (h₂ : ρ₂ ≤ R) (h : ρ₁ + ρ₂ + 1 / (2 * q) ≤ 2 * R) :
    ∃ t' c : Circ,
      (∀ (X : ℤ) (x : Circ), (q : ℤ) ∣ A - X → ‖x + X • t - z‖ ≤ ρ₁ → ‖x + X • t' - c‖ ≤ R) ∧
      (∀ (X : ℤ) (x : Circ), (q : ℤ) ∣ D - X → ‖x + X • t - w‖ ≤ ρ₂ → ‖x + X • t' - c‖ ≤ R) := by
  obtain ⟨t', z', w', h3, h4, h5⟩ := exists_align hq hAD t z w
  obtain ⟨c, h6, h7⟩ := exists_common z' w' h₁ h₂ (by linarith)
  exact ⟨t', c, fun X x hX hx => h6 _ (by rwa [h4 X x hX]),
    fun X x hX hx => h7 _ (by rwa [h5 X x hX])⟩

/-- The time shift `1 / 2 ^ (n + 1)`: speeds that differ from `A` by an odd multiple of `2 ^ n` move
by a half relative to `A`, and speeds that differ by a multiple of `2 ^ (n + 1)` do not move. -/
theorem exists_flip (n : ℕ) (A : ℤ) (t z : Circ) : ∃ t' z' : Circ,
    (∀ (X : ℤ) (x : Circ), (2 ^ (n + 1) : ℤ) ∣ A - X → x + X • t' - z' = x + X • t - z) ∧
    (∀ (X : ℤ) (x : Circ) (m : ℤ), A - X = 2 ^ n * m → m % 2 = 1 →
      x + X • t' - z' = x + X • t - z + half) := by
  obtain ⟨h, hh⟩ := exists_zsmul_eq (n := 2 ^ n) (by positivity) half
  have h2 : ((2 : ℤ) ^ (n + 1)) • h = 0 := by
    rw [pow_succ, mul_comm, mul_smul, hh, two_smul, half_add_half]
  refine ⟨t + h, z + A • h, fun X x hX => ?_, fun X x m hX hm => ?_⟩
  · obtain ⟨m, hm⟩ := hX
    have : X = A - m * 2 ^ (n + 1) := by linarith
    have h3 : X • h = A • h := by rw [this, sub_smul, mul_smul, h2, smul_zero, sub_zero]
    rw [smul_add, h3]; abel
  · obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
    have : X = A - (k * 2 ^ (n + 1) + 2 ^ n) := by rw [pow_succ]; linarith
    have h3 : X • h = A • h - half := by
      rw [this, sub_smul, add_smul, mul_smul, h2, smul_zero, zero_add, hh]
    have h4 : -half = half := neg_eq_of_add_eq_zero_left half_add_half
    rw [smul_add, h3, sub_eq_add_neg (A • h), h4]; abel

/-! ### Two-adic levels -/

theorem exists_two_adic {d : ℤ} (hd : d ≠ 0) : ∃ (n : ℕ) (m : ℤ), d = 2 ^ n * m ∧ m % 2 = 1 := by
  obtain ⟨n, m, hm, h⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.2 hd)
  have hm' : m % 2 = 1 := Nat.odd_iff.1 hm
  rcases Int.natAbs_eq d with h1 | h1
  · exact ⟨n, m, by rw [h1, h]; push_cast; ring, by omega⟩
  · exact ⟨n, -m, by rw [h1, h]; push_cast; ring, by omega⟩

/-- `A - B` has a higher power of two than `A - C`. -/
def Level (n : ℕ) (A B C : ℤ) : Prop :=
  (2 ^ (n + 1) : ℤ) ∣ A - B ∧ ∃ m, A - C = 2 ^ n * m ∧ m % 2 = 1

/-- Among three different integers there is a pair whose difference has the highest power of two. -/
theorem exists_level {A B C : ℤ} (hAB : A ≠ B) (hAC : A ≠ C) :
    ∃ n, Level n A B C ∨ Level n A C B ∨ Level n B C A := by
  obtain ⟨n, p, hp, hp'⟩ := exists_two_adic (sub_ne_zero.2 hAB)
  obtain ⟨m, q, hq, hq'⟩ := exists_two_adic (sub_ne_zero.2 hAC)
  rcases lt_trichotomy n m with h | h | h
  · refine ⟨n, Or.inr (Or.inl ⟨?_, p, hp, hp'⟩)⟩
    rw [hq]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 h) q
  · subst h
    refine ⟨n, Or.inr (Or.inr ⟨⟨(q - p) / 2, ?_⟩, -p, by linarith, by omega⟩)⟩
    have h1 : B - C = 2 ^ n * (q - p) := by linarith
    have h2 : q - p = 2 * ((q - p) / 2) := by omega
    rw [h1, pow_succ, mul_assoc, ← h2]
  · refine ⟨m, Or.inl ⟨?_, q, hq, hq'⟩⟩
    rw [hp]; exact Dvd.dvd.mul_right (pow_dvd_pow 2 h) p

/-- A meeting of the pair with the highest power of two, with the third runner within `1 / 4`. -/
theorem Level.meet {n : ℕ} {A B C : ℤ} (h : Level n A B C) (hAB : A ≠ B) (a b c : Circ) :
    ∃ t : Circ, a + A • t = b + B • t ∧ ‖c + C • t - (a + A • t)‖ ≤ 1 / 4 := by
  obtain ⟨t, ht⟩ := exists_zsmul_eq (sub_ne_zero.2 hAB) (b - a)
  have h1 : a + A • t - (b + B • t) = 0 := by
    have : a + A • t - (b + B • t) = (A - B) • t - (b - a) := by rw [sub_smul]; abel
    rw [this, ht, sub_self]
  obtain ⟨t', z', h2, h3⟩ := exists_flip n A t (a + A • t)
  obtain ⟨hB, m, hC, hm⟩ := h
  have e1 : a + A • t' = z' := by
    have := h2 A a (by simp); rwa [sub_self, sub_eq_zero] at this
  have e2 : b + B • t' = z' := by
    have := h2 B b hB
    rwa [sub_eq_zero.1 h1, sub_self, sub_eq_zero] at this
  by_cases h4 : ‖c + C • t - (a + A • t)‖ ≤ 1 / 4
  · exact ⟨t, sub_eq_zero.1 h1, h4⟩
  · refine ⟨t', by rw [e1, e2], ?_⟩
    rw [e1, h3 C c m hC hm, norm_add_half_eq]
    linarith

end Paper2
