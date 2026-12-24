module

public import Paper1WeightedSigns.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic

/-!
# Fejér type kernels and their dyadic increments (Section 4.1, Lemma 4.1)

`fejer n` is the Fejér kernel, `dyK n = -2 F_n + 5 F_{2n} - 2 F_{4n}` is the kernel `K_n` of the
manuscript, and `gker j` is the increment `g_{2^j}`.

Integrals over the circle are replaced by averages over the grid `{0, 1/N, …, (N-1)/N}`, translated
by an arbitrary real number. For the trigonometric polynomials used here both agree as soon as `N`
exceeds the sum of the degrees.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real Finset
open scoped BigOperators

/-- `e(x) = exp(2πix)`. -/
def ec (x : ℝ) : ℂ := Complex.exp (2 * π * x * Complex.I)

theorem ec_add (x y : ℝ) : ec (x + y) = ec x * ec y := by
  rw [ec, ec, ec, ← Complex.exp_add]; congr 1; push_cast; ring

@[simp] theorem ec_zero : ec 0 = 1 := by simp [ec]

theorem ec_nat_mul (n : ℕ) (x : ℝ) : ec (n * x) = ec x ^ n := by
  rw [ec, ec, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring

theorem ec_neg (x : ℝ) : ec (-x) = (starRingEnd ℂ) (ec x) := by
  rw [ec, ec, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

theorem ec_re (x : ℝ) : (ec x).re = cos (2 * π * x) := by
  rw [ec, show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

theorem norm_ec (x : ℝ) : ‖ec x‖ = 1 := by
  rw [ec, show (2 * π * x * Complex.I : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem ec_int (k : ℤ) : ec k = 1 := by
  rw [ec, Complex.exp_eq_one_iff]
  exact ⟨k, by push_cast; ring⟩

theorem ec_eq_one_iff (x : ℝ) : ec x = 1 ↔ ∃ k : ℤ, x = k := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => hk ▸ ec_int k⟩
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨k, ?_⟩
  have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have : ((x : ℂ) - k) * (2 * π * Complex.I) = 0 := by linear_combination hk
  have := (mul_eq_zero.mp this).resolve_right h2
  exact_mod_cast sub_eq_zero.mp this

theorem norm_ec_sub_one (x : ℝ) : ‖ec x - 1‖ = 2 * |sin (π * x)| := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * π * x)
  rw [ec, show (2 * π * x * Complex.I : ℂ) = Complex.I * ((2 * π * x : ℝ) : ℂ) by push_cast; ring,
    h, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
  congr 3; ring

/-! ### The Fejér kernel -/

/-- The Fejér kernel `F_n(x) = |∑_{a < n} e(ax)|² / n`. -/
def fejer (n : ℕ) (x : ℝ) : ℝ := ‖∑ a ∈ range n, ec (a * x)‖ ^ 2 / n

theorem fejer_nonneg (n : ℕ) (x : ℝ) : 0 ≤ fejer n x := by unfold fejer; positivity

theorem fejer_le (n : ℕ) (x : ℝ) : fejer n x ≤ n := by
  have h : ‖∑ a ∈ range n, ec (a * x)‖ ≤ n := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ec]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [fejer]
  rw [fejer, div_le_iff₀ (by exact_mod_cast hn), ← sq]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

@[simp] theorem fejer_at_zero (n : ℕ) : fejer n 0 = n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [fejer]
  have : (n : ℝ) ≠ 0 := by positivity
  simp only [fejer, mul_zero, ec_zero, sum_const, card_range, nsmul_eq_mul, mul_one,
    Complex.norm_natCast]
  field_simp

/-- The Fourier expansion of the Fejér kernel, before collecting equal frequencies. -/
theorem fejer_expand (n : ℕ) (x : ℝ) :
    ((n * fejer n x : ℝ) : ℂ) = ∑ a ∈ range n, ∑ b ∈ range n, ec (((a : ℝ) - b) * x) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [fejer, mul_div_cancel₀ _ hn', ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum,
    sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [← ec_neg, ← ec_add]; congr 1; ring

theorem fejer_eq_cos (n : ℕ) (x : ℝ) :
    n * fejer n x = ∑ a ∈ range n, ∑ b ∈ range n, cos (2 * π * (((a : ℝ) - b) * x)) := by
  have h := congrArg Complex.re (fejer_expand n x)
  simpa [Complex.re_sum, ec_re] using h

theorem sum_sq_sub (n : ℕ) :
    ∑ a ∈ range n, ∑ b ∈ range n, ((a : ℝ) - b) ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) / 6 := by
  have h1 (n : ℕ) : ∑ a ∈ range n, (a : ℝ) = n * (n - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 (n : ℕ) : ∑ a ∈ range n, (a : ℝ) ^ 2 = n * (n - 1) * (2 * n - 1) / 6 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have (a : ℕ) : ∑ b ∈ range n, ((a : ℝ) - b) ^ 2 =
      n * (a : ℝ) ^ 2 - 2 * (n * (n - 1) / 2) * a + n * (n - 1) * (2 * n - 1) / 6 := by
    rw [← h1, ← h2, mul_sum, sum_mul]
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    congr 2
    exact sum_congr rfl fun b _ => by ring
  simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sum_const, card_range,
    nsmul_eq_mul]
  ring

theorem abs_sin_int_mul_le (k : ℤ) (x : ℝ) : |sin (k * x)| ≤ |(k : ℝ)| * |sin x| := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using abs_sin_nat_mul_le n x
  · simpa [neg_mul, sin_neg] using abs_sin_nat_mul_le n x

/-- Near `0` the Fejér kernel is close to its maximum: `n - F_n(x) ≤ n³ sin²(πx) / 3`. -/
theorem sub_fejer_le (n : ℕ) (x : ℝ) : n - fejer n x ≤ (n : ℝ) ^ 3 * sin (π * x) ^ 2 / 3 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [fejer]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (n : ℝ) * (n - fejer n x) ≤
      ∑ a ∈ range n, ∑ b ∈ range n, 2 * sin (π * x) ^ 2 * ((a : ℝ) - b) ^ 2 := by
    have hc : (n : ℝ) * (n - fejer n x) = ∑ a ∈ range n, ∑ b ∈ range n,
        (1 - cos (2 * π * (((a : ℝ) - b) * x))) := by
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, mul_sub,
        fejer_eq_cos]
    rw [hc]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    have h1 := abs_sin_int_mul_le ((a : ℤ) - b) (π * x)
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow, sq_abs, sq_abs, sq_abs] at h2
    have h3 : cos (2 * π * (((a : ℝ) - b) * x)) =
        1 - 2 * sin ((((a : ℤ) - b : ℤ) : ℝ) * (π * x)) ^ 2 := by
      rw [show 2 * π * (((a : ℝ) - b) * x) = 2 * ((((a : ℤ) - b : ℤ) : ℝ) * (π * x)) by
        push_cast; ring, cos_two_mul, sin_sq]; ring
    push_cast at h2 h3
    rw [h3]; linarith
  simp only [← mul_sum, sum_sq_sub] at h
  have h4 : (n : ℝ) * (n - fejer n x) ≤ n * ((n : ℝ) ^ 3 * sin (π * x) ^ 2 / 3) := by
    refine h.trans ?_
    nlinarith [mul_nonneg (sq_nonneg (sin (π * x))) (sq_nonneg (n : ℝ))]
  exact le_of_mul_le_mul_left h4 hn'

/-- (2.1): `F_n(x) ≤ 1 / (n sin²(πx))`. -/
theorem fejer_mul_sin_le (n : ℕ) (x : ℝ) : n * sin (π * x) ^ 2 * fejer n x ≤ 1 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hg : (∑ a ∈ range n, ec (a * x)) * (ec x - 1) = ec (n * x) - 1 := by
    simp only [ec_nat_mul]
    exact geom_sum_mul _ _
  have h := congrArg norm hg
  rw [norm_mul, norm_ec_sub_one, norm_ec_sub_one] at h
  have h1 : ‖∑ a ∈ range n, ec (a * x)‖ * |sin (π * x)| ≤ 1 := by
    have := abs_sin_le_one (π * (n * x))
    linarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, sq_abs, one_pow] at h2
  calc _ = ‖∑ a ∈ range n, ec (a * x)‖ ^ 2 * sin (π * x) ^ 2 := by rw [fejer]; field_simp
    _ ≤ 1 := h2

/-! ### The kernels `K_n` -/

/-- (4.2): `K_n = -2 F_n + 5 F_{2n} - 2 F_{4n}`. -/
def dyK (n : ℕ) (x : ℝ) : ℝ := -2 * fejer n x + 5 * fejer (2 * n) x - 2 * fejer (4 * n) x

/-- Lemma 4.1 (i): `K_n(0) = 0`. -/
@[simp] theorem dyK_zero (n : ℕ) : dyK n 0 = 0 := by simp [dyK]; ring

/-- The first bound in (4.3). -/
theorem abs_dyK_le_near (n : ℕ) (x : ℝ) :
    |dyK n x| ≤ 130 / 3 * ((n : ℝ) ^ 3 * sin (π * x) ^ 2) := by
  have h1 := sub_fejer_le n x
  have h2 := sub_fejer_le (2 * n) x
  have h3 := sub_fejer_le (4 * n) x
  have h1' := fejer_le n x
  have h2' := fejer_le (2 * n) x
  have h3' := fejer_le (4 * n) x
  have h0 : 0 ≤ (n : ℝ) ^ 3 * sin (π * x) ^ 2 := by positivity
  push_cast at *
  simp only [mul_pow] at h2 h3
  rw [dyK, abs_le]
  constructor <;> nlinarith

/-- The second bound in (4.3). -/
theorem abs_dyK_le_far (n : ℕ) (x : ℝ) : n * sin (π * x) ^ 2 * |dyK n x| ≤ 5 / 2 := by
  have h1 := fejer_mul_sin_le n x
  have h2 := fejer_mul_sin_le (2 * n) x
  have h3 := fejer_mul_sin_le (4 * n) x
  have hc : 0 ≤ (n : ℝ) * sin (π * x) ^ 2 := by positivity
  have h1' := mul_nonneg hc (fejer_nonneg n x)
  have h2' := mul_nonneg hc (fejer_nonneg (2 * n) x)
  have h3' := mul_nonneg hc (fejer_nonneg (4 * n) x)
  push_cast at *
  rw [← abs_of_nonneg hc, ← abs_mul, dyK, abs_le]
  constructor <;> nlinarith

/-- The potential whose increments dominate the two bounds in (4.3) over dyadic scales. -/
theorem min_le_telescope {q y : ℝ} (hy : 0 ≤ y) (h1 : q ≤ 130 / 3 * y)
    (h2 : y * q ≤ 5 / 2) :
    q ≤ 32 * (4 * y / (4 * y + 1 / 2)) - 32 * (y / (y + 1 / 2)) := by
  have e : 32 * (4 * y / (4 * y + 1 / 2)) - 32 * (y / (y + 1 / 2)) =
      48 * y / ((4 * y + 1 / 2) * (y + 1 / 2)) := by
    field_simp
    ring
  rw [e, le_div_iff₀ (by positivity)]
  rcases le_total y 0.24 with h | h
  · have h3 : (4 * y + 1 / 2) * (y + 1 / 2) ≤ 1.0804 := by nlinarith
    calc q * ((4 * y + 1 / 2) * (y + 1 / 2)) ≤ 130 / 3 * y * ((4 * y + 1 / 2) * (y + 1 / 2)) := by
          gcongr
      _ ≤ 130 / 3 * y * 1.0804 := by gcongr
      _ ≤ 48 * y := by nlinarith
  · have hy0 : 0 < y := by linarith
    refine le_of_mul_le_mul_left ?_ hy0
    calc y * (q * ((4 * y + 1 / 2) * (y + 1 / 2))) =
          y * q * ((4 * y + 1 / 2) * (y + 1 / 2)) := by ring
      _ ≤ 5 / 2 * ((4 * y + 1 / 2) * (y + 1 / 2)) := by gcongr
      _ ≤ y * (48 * y) := by nlinarith

/-- `∑_j |K_{2^j}(x)| / 2^j ≤ 32`, uniformly in `x` and the number of scales. -/
theorem sum_abs_dyK_le (a : ℕ) (x : ℝ) : ∑ j ∈ range a, |dyK (2 ^ j) x| / 2 ^ j ≤ 32 := by
  set s : ℝ := sin (π * x) ^ 2 with hs
  have hs0 : 0 ≤ s := sq_nonneg _
  let φ : ℕ → ℝ := fun j => 32 * ((4 : ℝ) ^ j * s / ((4 : ℝ) ^ j * s + 1 / 2))
  have hstep (j : ℕ) : |dyK (2 ^ j) x| / 2 ^ j ≤ φ (j + 1) - φ j := by
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
    have h1 := abs_dyK_le_near (2 ^ j) x
    have h2 := abs_dyK_le_far (2 ^ j) x
    push_cast at h1 h2
    have h := min_le_telescope (q := |dyK (2 ^ j) x| / 2 ^ j) (y := (4 : ℝ) ^ j * s)
      (by positivity) (by
        rw [div_le_iff₀ hp, h4]
        exact h1.trans_eq (by rw [hs]; ring)) (by
        refine le_of_eq_of_le ?_ h2
        rw [h4, hs]; field_simp)
    simp only [φ, pow_succ]
    refine h.trans_eq ?_
    rw [show (4 : ℝ) ^ j * 4 * s = 4 * ((4 : ℝ) ^ j * s) by ring]
  calc _ ≤ ∑ j ∈ range a, (φ (j + 1) - φ j) := sum_le_sum fun j _ => hstep j
    _ = φ a - φ 0 := sum_range_sub φ a
    _ ≤ 32 := by
        have h1 : 0 ≤ φ 0 := by positivity
        have h2 : φ a ≤ 32 := by
          have : (4 : ℝ) ^ a * s / ((4 : ℝ) ^ a * s + 1 / 2) ≤ 1 := by
            rw [div_le_one (by positivity)]; linarith
          simp only [φ]; linarith
        linarith

/-! ### The dyadic increments `g_j` -/

/-- (4.2): `gker j` is `g_{2^j}`, that is `K_1 - 1` for `j = 0` and
`(K_{2^j} - K_{2^{j-1}}) / 2^j` for `j ≥ 1`. -/
def gker : ℕ → ℝ → ℝ
  | 0, x => dyK 1 x - 1
  | j + 1, x => (dyK (2 ^ (j + 1)) x - dyK (2 ^ j) x) / 2 ^ (j + 1)

/-- Lemma 4.1 (ii): `∑_j j g_j = K_J - 1`. -/
theorem sum_mul_gker (a : ℕ) (x : ℝ) :
    ∑ j ∈ range (a + 1), 2 ^ j * gker j x = dyK (2 ^ a) x - 1 := by
  induction a with
  | zero => simp [gker]
  | succ a ih =>
    rw [sum_range_succ, ih, gker, mul_div_cancel₀ _ (by positivity)]
    ring

/-- Lemma 4.1 (iv) with `C₁ = 49`: `∑_j |g_j(x)| ≤ 49`. -/
theorem sum_abs_gker_le (a : ℕ) (x : ℝ) : ∑ j ∈ range (a + 1), |gker j x| ≤ 49 := by
  have h1 := sum_abs_dyK_le (a + 1) x
  have h2 := sum_abs_dyK_le a x
  rw [sum_range_succ'] at h1 ⊢
  have h0 : |gker 0 x| ≤ |dyK (2 ^ 0) x| / 2 ^ 0 + 1 := by
    simp only [gker, pow_zero, div_one]
    exact (abs_sub _ _).trans (by rw [abs_one])
  have h3 : ∑ j ∈ range a, |gker (j + 1) x| ≤
      ∑ j ∈ range a, |dyK (2 ^ (j + 1)) x| / 2 ^ (j + 1) +
        1 / 2 * ∑ j ∈ range a, |dyK (2 ^ j) x| / 2 ^ j := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [gker, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ (j + 1) by positivity)]
    have : |dyK (2 ^ (j + 1)) x - dyK (2 ^ j) x| ≤ |dyK (2 ^ (j + 1)) x| + |dyK (2 ^ j) x| :=
      abs_sub _ _
    calc _ ≤ (|dyK (2 ^ (j + 1)) x| + |dyK (2 ^ j) x|) / 2 ^ (j + 1) := by gcongr
      _ = _ := by rw [pow_succ (2 : ℝ)]; field_simp
  linarith

/-! ### Fourier coefficients on a grid -/

variable {N : ℕ}

theorem sum_ec_grid (hN : 0 < N) (k : ℤ) :
    ∑ u : Fin N, ec (k * ((u : ℕ) / N : ℝ)) = if (N : ℤ) ∣ k then (N : ℂ) else 0 := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h (u : ℕ) : ec (k * ((u : ℕ) / N : ℝ)) = ec (k / N) ^ u := by
    rw [← ec_nat_mul]; congr 1; ring
  simp only [h]
  rw [Fin.sum_univ_eq_sum_range (fun u => ec (k / N) ^ u) N]
  split_ifs with hd
  · obtain ⟨l, rfl⟩ := hd
    have : ec (((N : ℤ) * l : ℤ) / N) = 1 := by
      rw [← ec_int l]; congr 1; push_cast; field_simp
    simp only [this, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
  · have h1 : ec (k / N) ≠ 1 := fun h1 => hd <| by
      obtain ⟨l, hl⟩ := (ec_eq_one_iff _).mp h1
      rw [div_eq_iff hN'] at hl
      exact ⟨l, by rw [mul_comm]; exact_mod_cast hl⟩
    have h2 : ec (k / N) ^ N = 1 := by
      rw [← ec_nat_mul, ← ec_int k]; congr 1; field_simp
    have h3 := geom_sum_mul (ec (k / N)) N
    rw [h2, sub_self] at h3
    exact (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr h1)

theorem card_diff_eq (n : ℕ) (k : ℤ) (hk : |k| ≤ n) :
    ∑ a ∈ range n, ∑ b ∈ range n, (if (b : ℤ) - a = k then (1 : ℂ) else 0) = n - |k| := by
  have key (l : ℕ) (hl : l ≤ n) :
      ∑ a ∈ range n, ∑ b ∈ range n, (if b = a + l then (1 : ℂ) else 0) = n - l := by
    simp only [sum_ite_eq', mem_range]
    rw [sum_boole]
    have : {a ∈ range n | a + l < n} = range (n - l) := by ext a; simp; omega
    rw [this, card_range, Nat.cast_sub hl]
  obtain ⟨l, rfl | rfl⟩ := k.eq_nat_or_neg
  · have hl : l ≤ n := by simpa using hk
    have h := key l hl
    simp only [Nat.abs_cast, Int.cast_natCast]
    rw [← h]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩
  · have hl : l ≤ n := by simpa using hk
    have h := key l hl
    simp only [abs_neg, Nat.abs_cast, Int.cast_natCast]
    rw [← h, sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      congr 1; exact propext ⟨fun h => by omega, fun h => by omega⟩

/-- The Fourier coefficients `1 - |k|/n` of the Fejér kernel, computed on a translated grid. -/
theorem sum_ec_mul_fejer {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : |k| ≤ n) (hN : 2 * n ≤ N) (y : ℝ) :
    ∑ u : Fin N, ec (k * ((u : ℕ) / N : ℝ)) * (fejer n ((u : ℕ) / N - y) : ℂ) =
      N * ((1 - |(k : ℝ)| / n : ℝ) : ℂ) * ec (k * y) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 (u : Fin N) : ec (k * ((u : ℕ) / N : ℝ)) * (fejer n ((u : ℕ) / N - y) : ℂ) =
      (n : ℂ)⁻¹ * ∑ a ∈ range n, ∑ b ∈ range n,
        ec (((b : ℝ) - a) * y) * ec (((k + (a - b) : ℤ) : ℝ) * ((u : ℕ) / N : ℝ)) := by
    have h := fejer_expand n ((u : ℕ) / N - y)
    push_cast at h
    rw [eq_inv_mul_iff_mul_eq₀ hn', mul_left_comm, h, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [← ec_add, ← ec_add]; congr 1; push_cast; ring
  simp only [h1]
  rw [← mul_sum, sum_comm]
  have h2 (a) (ha : a ∈ range n) : ∑ u : Fin N, ∑ b ∈ range n,
        ec (((b : ℝ) - a) * y) * ec (((k + (a - b) : ℤ) : ℝ) * ((u : ℕ) / N : ℝ)) =
      ∑ b ∈ range n, N * ec (k * y) * (if (b : ℤ) - a = k then (1 : ℂ) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at ha hb
    rw [← mul_sum, sum_ec_grid (by omega)]
    have hiff : (N : ℤ) ∣ k + (a - b) ↔ (b : ℤ) - a = k := by
      constructor
      · intro hd
        have := Int.eq_zero_of_abs_lt_dvd hd (by
          rw [abs_le] at hk; rw [abs_lt]; constructor <;> omega)
        omega
      · intro h; rw [show k + ((a : ℤ) - b) = 0 by omega]; exact dvd_zero _
    by_cases h : (b : ℤ) - a = k
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, ← h]; push_cast; ring
    · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]; ring
  rw [sum_congr rfl h2]
  simp only [← mul_sum]
  have h3 : ((|k| : ℤ) : ℂ) = ((|(k : ℝ)| : ℝ) : ℂ) := by
    rw [← Int.cast_abs, Complex.ofReal_intCast]
  rw [card_diff_eq n k hk, h3]
  push_cast
  field_simp

/-- Lemma 4.1 (i): `K_n` reproduces the frequencies `|k| ≤ n`. -/
theorem sum_ec_mul_dyK {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : |k| ≤ n) (hN : 8 * n ≤ N) (y : ℝ) :
    ∑ u : Fin N, ec (k * ((u : ℕ) / N : ℝ)) * (dyK n ((u : ℕ) / N - y) : ℂ) = N * ec (k * y) := by
  have h1 := sum_ec_mul_fejer hn hk (by omega : 2 * n ≤ N) y
  have h2 := sum_ec_mul_fejer (n := 2 * n) (by omega) (hk.trans (by push_cast; omega))
    (by omega : 2 * (2 * n) ≤ N) y
  have h3 := sum_ec_mul_fejer (n := 4 * n) (by omega) (hk.trans (by push_cast; omega))
    (by omega : 2 * (4 * n) ≤ N) y
  have (u : Fin N) : ec (k * ((u : ℕ) / N : ℝ)) * (dyK n ((u : ℕ) / N - y) : ℂ) =
      -2 * (ec (k * ((u : ℕ) / N : ℝ)) * (fejer n ((u : ℕ) / N - y) : ℂ)) +
      5 * (ec (k * ((u : ℕ) / N : ℝ)) * (fejer (2 * n) ((u : ℕ) / N - y) : ℂ)) -
      2 * (ec (k * ((u : ℕ) / N : ℝ)) * (fejer (4 * n) ((u : ℕ) / N - y) : ℂ)) := by
    rw [dyK]; push_cast; ring
  simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, h1, h2, h3]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp
  ring

/-- Lemma 4.1 (iii): the frequencies `|k| < 2^j / 2` are absent from `g_{2^j}`. -/
theorem sum_ec_mul_gker {j : ℕ} {k : ℤ} (hk : 2 * |k| < 2 ^ j) (hN : 8 * 2 ^ j ≤ N) (y : ℝ) :
    ∑ u : Fin N, ec (k * ((u : ℕ) / N : ℝ)) * (gker j ((u : ℕ) / N - y) : ℂ) = 0 := by
  cases j with
  | zero =>
    have hk0 : k = 0 := by
      have : |k| = 0 := by have := abs_nonneg k; omega
      exact abs_eq_zero.mp this
    subst hk0
    have h := sum_ec_mul_dyK one_pos (k := 0) (by simp) (by simpa using hN) y
    simp only [Int.cast_zero, zero_mul, ec_zero, one_mul, mul_one] at h ⊢
    simp only [gker, Complex.ofReal_sub, sum_sub_distrib, h]
    simp
  | succ j =>
    have h2 : (2 : ℤ) ^ (j + 1) = 2 * 2 ^ j := by ring
    have h2' : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
    have h1 := sum_ec_mul_dyK (n := 2 ^ (j + 1)) (by positivity) (k := k)
      (by push_cast; have := abs_nonneg k; omega) hN y
    have h3 := sum_ec_mul_dyK (N := N) (n := 2 ^ j) (by positivity) (k := k)
      (by push_cast; omega) (by omega) y
    have (u : Fin N) : ec (k * ((u : ℕ) / N : ℝ)) * (gker (j + 1) ((u : ℕ) / N - y) : ℂ) =
        (ec (k * ((u : ℕ) / N : ℝ)) * (dyK (2 ^ (j + 1)) ((u : ℕ) / N - y) : ℂ) -
        ec (k * ((u : ℕ) / N : ℝ)) * (dyK (2 ^ j) ((u : ℕ) / N - y) : ℂ)) / 2 ^ (j + 1) := by
      rw [gker]; push_cast; ring
    simp only [this, ← sum_div, sum_sub_distrib, h1, h3, sub_self, zero_div]

theorem sum_fejer {n : ℕ} (hn : 0 < n) (hN : 2 * n ≤ N) (y : ℝ) :
    ∑ u : Fin N, fejer n ((u : ℕ) / N - y) = N := by
  have h := sum_ec_mul_fejer hn (k := 0) (by simp) hN y
  simp only [Int.cast_zero, zero_mul, ec_zero, one_mul, mul_one, abs_zero, zero_div, sub_zero,
    Complex.ofReal_one] at h
  exact_mod_cast h

theorem sum_abs_dyK_grid {n : ℕ} (hn : 0 < n) (hN : 8 * n ≤ N) (y : ℝ) :
    ∑ u : Fin N, |dyK n ((u : ℕ) / N - y)| ≤ 9 * N := by
  have h1 := sum_fejer hn (by omega : 2 * n ≤ N) y
  have h2 := sum_fejer (n := 2 * n) (by omega) (by omega : 2 * (2 * n) ≤ N) y
  have h3 := sum_fejer (n := 4 * n) (by omega) (by omega : 2 * (4 * n) ≤ N) y
  have h (u : Fin N) : |dyK n ((u : ℕ) / N - y)| ≤ 2 * fejer n ((u : ℕ) / N - y) +
      5 * fejer (2 * n) ((u : ℕ) / N - y) + 2 * fejer (4 * n) ((u : ℕ) / N - y) := by
    have h1 := fejer_nonneg n ((u : ℕ) / N - y)
    have h2 := fejer_nonneg (2 * n) ((u : ℕ) / N - y)
    have h3 := fejer_nonneg (4 * n) ((u : ℕ) / N - y)
    rw [dyK, abs_le]; constructor <;> linarith
  refine (sum_le_sum fun u _ => h u).trans_eq ?_
  simp only [sum_add_distrib, ← mul_sum, h1, h2, h3]
  ring

/-- Lemma 4.1 (iii): the mean of `|g_{2^j}|` is at most `18 / 2^j`. -/
theorem sum_abs_gker_grid {j : ℕ} (hN : 8 * 2 ^ j ≤ N) (y : ℝ) :
    2 ^ j * ∑ u : Fin N, |gker j ((u : ℕ) / N - y)| ≤ 18 * N := by
  cases j with
  | zero =>
    have h := sum_abs_dyK_grid (n := 1) one_pos (by simpa using hN) y
    have h1 (u : Fin N) : |gker 0 ((u : ℕ) / N - y)| ≤ |dyK 1 ((u : ℕ) / N - y)| + 1 :=
      (abs_sub _ _).trans (by rw [abs_one])
    have h2 := sum_le_sum fun u (_ : u ∈ univ) => h1 u
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] at h2
    have : (0 : ℝ) ≤ N := by positivity
    simp only [pow_zero, one_mul]
    linarith
  | succ j =>
    have h2' : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by ring
    have h1 := sum_abs_dyK_grid (n := 2 ^ (j + 1)) (by positivity) hN y
    have h3 := sum_abs_dyK_grid (N := N) (n := 2 ^ j) (by positivity) (by omega) y
    rw [mul_sum]
    have h (u : Fin N) : 2 ^ (j + 1) * |gker (j + 1) ((u : ℕ) / N - y)| ≤
        |dyK (2 ^ (j + 1)) ((u : ℕ) / N - y)| + |dyK (2 ^ j) ((u : ℕ) / N - y)| := by
      have hp : (0 : ℝ) < 2 ^ (j + 1) := by positivity
      rw [gker, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne']
      exact abs_sub _ _
    refine (sum_le_sum fun u _ => h u).trans ?_
    rw [sum_add_distrib]
    linarith

end Paper1Signs
