module

public import Paper1WeightedSigns.TestDegree
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-!
# An elementary cubature formula: Proposition 2.3

For `d ≥ 1`, `m ≥ d + 1` and `m (m - 1) ≥ d³ (d + 1)` the numbers

  `w_j = (d + 1)⁻ᵐ (binom(m, j) d^(m-j) - (-1)^j binom(d+1, j) dᵐ)`,  `0 ≤ j ≤ m`,

are nonnegative, `w_0 = 0` and `∑ⱼ w_j = 1`. `gridLaw d m` is the law of the random point `x ∈ 𝕋ᵐ` of
the manuscript: `j` has probability `w_j`, the set of zero coordinates is uniform among the
`j`-element sets, and the other coordinates are independent and uniform on
`{1/(d+1), …, d/(d+1)}`. `gridLaw_cubature` says that it has property (b) of Proposition 2.2.

The manuscript compares the joint laws of any `d` coordinates of `x` and of a uniform point of the
grid. Here the same moments are used: `sum_gridWeight_mul_choose` says that a given set of `u ≤ d`
coordinates vanishes with probability `(d + 1)⁻ᵘ`, and `∫ e(n · x)` is a linear combination of these
probabilities by inclusion-exclusion over the support of `n`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory UnitAddTorus Finset
open scoped ENNReal

variable {d m : ℕ}

/-! ### The weights -/

/-- The weight `w_j` of Proposition 2.3. -/
def gridWeight (d m j : ℕ) : ℝ :=
  1 / (d + 1) ^ m * (m.choose j * d ^ (m - j) - (-1) ^ j * (d + 1).choose j * d ^ m)

/-- `w_0 = 0`. -/
theorem gridWeight_zero (d m : ℕ) : gridWeight d m 0 = 0 := by simp [gridWeight]

theorem sq_lt_of_grid (hd : 1 ≤ d) (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) : d ^ 2 + 1 ≤ m := by
  by_contra h
  have h1 : m ≤ d ^ 2 := by omega
  have h2 : m * (m - 1) ≤ d ^ 2 * d ^ 2 := Nat.mul_le_mul h1 (by omega)
  have h3 : 0 < d ^ 3 := by positivity
  nlinarith

/-- `d^j (d+1)(d)⋯(d+2-j) ≤ m(m-1)⋯(m-j+1)` for `j ≥ 2`. -/
theorem pow_mul_descFactorial_le (hd : 1 ≤ d) (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) {j : ℕ}
    (hj : 2 ≤ j) : d ^ j * (d + 1).descFactorial j ≤ m.descFactorial j := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
      Nat.add_sub_cancel]
    calc d ^ 2 * (d * (d + 1)) = d ^ 3 * (d + 1) := by ring
      _ ≤ m * (m - 1) := hm
      _ = (m - 1) * m := mul_comm _ _
  | succ j hj ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    have h1 : d * (d + 1 - j) ≤ m - j := by
      have h2 := sq_lt_of_grid hd hm
      rcases le_or_gt (d + 1) j with h3 | h3
      · rw [Nat.sub_eq_zero_of_le h3, mul_zero]; exact Nat.zero_le _
      · obtain ⟨e, he⟩ : ∃ e, d + 1 = j + e := ⟨d + 1 - j, by omega⟩
        obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        have h4 : d = i + e := by omega
        have h5 : d + 1 - (i + 1) = e := by omega
        have h6 : i ≤ d * i := Nat.le_mul_of_pos_left i hd
        have h7 : d ^ 2 = d * i + d * e := by rw [sq, ← mul_add, ← h4]
        rw [h5]
        omega
    calc d ^ (j + 1) * ((d + 1 - j) * (d + 1).descFactorial j) =
          d * (d + 1 - j) * (d ^ j * (d + 1).descFactorial j) := by ring
      _ ≤ (m - j) * m.descFactorial j := Nat.mul_le_mul h1 ih

/-- `w_j ≥ 0` for `0 ≤ j ≤ m`. -/
theorem gridWeight_nonneg (hd : 1 ≤ d) (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) {j : ℕ} (hj : j ≤ m) :
    0 ≤ gridWeight d m j := by
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  rcases Nat.even_or_odd j with h | h
  · rcases Nat.eq_zero_or_pos j with rfl | h0
    · simp
    · have h2 : 2 ≤ j := by obtain ⟨i, rfl⟩ := h; omega
      have h1 : d ^ j * (d + 1).choose j ≤ m.choose j := by
        have h3 := pow_mul_descFactorial_le hd hm h2
        rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
          mul_left_comm] at h3
        exact Nat.le_of_mul_le_mul_left h3 (Nat.factorial_pos j)
      have h3 : (d : ℝ) ^ j * (d + 1).choose j ≤ m.choose j := by exact_mod_cast h1
      rw [h.neg_one_pow, one_mul]
      calc ((d + 1).choose j : ℝ) * d ^ m = d ^ j * (d + 1).choose j * d ^ (m - j) := by
            conv_lhs => rw [← Nat.add_sub_cancel' hj, pow_add]
            ring
        _ ≤ m.choose j * d ^ (m - j) := by gcongr
  · rw [h.neg_one_pow]
    have h1 : (0 : ℝ) ≤ (d + 1).choose j * d ^ m := by positivity
    have h2 : (0 : ℝ) ≤ m.choose j * d ^ (m - j) := by positivity
    linarith

/-- `∑ⱼ binom(N, j) binom(j, u) xʲ y^(N-j) = binom(N, u) xᵘ (x + y)^(N-u)`. -/
theorem sum_choose_mul_choose (x y : ℝ) {N u : ℕ} (hu : u ≤ N) :
    ∑ j ∈ range (N + 1), (N.choose j : ℝ) * j.choose u * x ^ j * y ^ (N - j) =
      N.choose u * x ^ u * (x + y) ^ (N - u) := by
  obtain ⟨K, rfl⟩ : ∃ K, N = u + K := ⟨N - u, by omega⟩
  rw [add_assoc, sum_range_add, sum_eq_zero fun j hj => ?_, zero_add, add_pow, mul_sum,
    Nat.add_sub_cancel_left]
  · refine sum_congr rfl fun i _ => ?_
    have h1 : ((u + K).choose (u + i) : ℝ) * (u + i).choose u = (u + K).choose u * K.choose i := by
      have := Nat.choose_mul (n := u + K) (k := u + i) (s := u) (Nat.le_add_right _ _)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at this
      exact_mod_cast this
    rw [h1, Nat.add_sub_add_left, pow_add]
    ring
  · rw [Nat.choose_eq_zero_of_lt (mem_range.mp hj)]
    simp

/-- `E binom(j, u) = binom(m, u) (d + 1)⁻ᵘ` for `u ≤ d`, the value for the binomial law of the number
of zero coordinates of a uniform grid point. -/
theorem sum_gridWeight_mul_choose (hm : d + 1 ≤ m) {u : ℕ} (hu : u ≤ d) :
    ∑ j ∈ range (m + 1), gridWeight d m j * j.choose u = m.choose u / (d + 1) ^ u := by
  have h1 := sum_choose_mul_choose 1 d (hu.trans (Nat.le_of_succ_le hm))
  have h2 := sum_choose_mul_choose (-1) 1 (hu.trans (Nat.le_succ d))
  have h3 : ∑ j ∈ range (m + 1), ((d + 1).choose j : ℝ) * j.choose u * (-1) ^ j = 0 := by
    rw [← sum_subset (range_mono (Nat.succ_le_succ hm)) fun j _ hj => ?_]
    · simp only [one_pow, mul_one] at h2
      rw [h2, neg_add_cancel, zero_pow (by omega), mul_zero]
    · rw [Nat.choose_eq_zero_of_lt (by simpa using hj)]
      simp
  have h4 : ∀ j, gridWeight d m j * j.choose u =
      1 / (d + 1) ^ m * ((m.choose j : ℝ) * j.choose u * 1 ^ j * d ^ (m - j)) -
        d ^ m / (d + 1) ^ m * (((d + 1).choose j : ℝ) * j.choose u * (-1) ^ j) := fun j => by
    rw [gridWeight, one_pow]; ring
  simp only [h4]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h3, mul_zero, sub_zero, one_pow, mul_one,
    add_comm (1 : ℝ)]
  have h5 : ((d : ℝ) + 1) ^ m = (d + 1) ^ u * (d + 1) ^ (m - u) := by
    rw [← pow_add, Nat.add_sub_cancel' (hu.trans (Nat.le_of_succ_le hm))]
  have h6 : ((d : ℝ) + 1) ≠ 0 := by positivity
  rw [h5]
  field_simp

/-- `∑ⱼ w_j = 1`. -/
theorem sum_gridWeight (hm : d + 1 ≤ m) : ∑ j ∈ range (m + 1), gridWeight d m j = 1 := by
  simpa using sum_gridWeight_mul_choose hm (Nat.zero_le d)

/-! ### The law of the random point -/

/-- The uniform law on `{1/(d+1), …, d/(d+1)}`. -/
def gridUnif (d : ℕ) : Measure UnitAddCircle :=
  ∑ a ∈ range d, ENNReal.ofReal (1 / d) •
    Measure.dirac ((((a + 1 : ℕ) : ℝ) / (d + 1 : ℕ) : ℝ) : UnitAddCircle)

/-- The law of `x` given its set `S` of zero coordinates: the other coordinates are independent and
uniform on `{1/(d+1), …, d/(d+1)}`. -/
def gridCond (d : ℕ) (S : Finset (Fin m)) : Measure (UnitAddTorus (Fin m)) :=
  Measure.pi fun i => if i ∈ S then Measure.dirac 0 else gridUnif d

/-- The law of `x` given that it has `j` zero coordinates: their set is uniform among the `j`-element
sets. -/
def gridGiven (d m j : ℕ) : Measure (UnitAddTorus (Fin m)) :=
  ∑ S ∈ powersetCard j univ, ENNReal.ofReal (1 / m.choose j) • gridCond d S

/-- **The law of the random point of Proposition 2.3**: `j` has probability `w_j`. -/
def gridLaw (d m : ℕ) : Measure (UnitAddTorus (Fin m)) :=
  ∑ j ∈ range (m + 1), ENNReal.ofReal (gridWeight d m j) • gridGiven d m j

theorem isProbabilityMeasure_sum {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι) (p : ι → ℝ)
    (ν : ι → Measure Ω) (hp : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∑ i ∈ s, p i = 1)
    (hν : ∀ i ∈ s, IsProbabilityMeasure (ν i)) :
    IsProbabilityMeasure (∑ i ∈ s, ENNReal.ofReal (p i) • ν i) := by
  refine ⟨?_⟩
  rw [sum_apply, ← ENNReal.ofReal_one, ← hp1, ENNReal.ofReal_sum_of_nonneg hp]
  refine sum_congr rfl fun i hi => ?_
  have := hν i hi
  rw [smul_apply, measure_univ, smul_eq_mul, mul_one]

theorem isProbabilityMeasure_gridUnif (hd : 1 ≤ d) : IsProbabilityMeasure (gridUnif d) := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
  exact isProbabilityMeasure_sum _ (fun _ => 1 / (d : ℝ)) _ (fun _ _ => by positivity)
    (by rw [sum_const, card_range, nsmul_eq_mul]; field_simp) fun _ _ => inferInstance

theorem isProbabilityMeasure_ite (hd : 1 ≤ d) (S : Finset (Fin m)) (i : Fin m) :
    IsProbabilityMeasure (if i ∈ S then Measure.dirac 0 else gridUnif d) := by
  split_ifs
  · infer_instance
  · exact isProbabilityMeasure_gridUnif hd

theorem isProbabilityMeasure_gridCond (hd : 1 ≤ d) (S : Finset (Fin m)) :
    IsProbabilityMeasure (gridCond d S) := by
  have := isProbabilityMeasure_ite hd S
  exact inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem isProbabilityMeasure_gridGiven (hd : 1 ≤ d) {j : ℕ} (hj : j ≤ m) :
    IsProbabilityMeasure (gridGiven d m j) := by
  have : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  exact isProbabilityMeasure_sum _ (fun _ => 1 / (m.choose j : ℝ)) _ (fun _ _ => by positivity)
    (by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp)
    fun S _ => isProbabilityMeasure_gridCond hd S

/-- `gridLaw d m` is a probability measure. -/
theorem isProbabilityMeasure_gridLaw (hd : 1 ≤ d) (hdm : d + 1 ≤ m)
    (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) : IsProbabilityMeasure (gridLaw d m) :=
  isProbabilityMeasure_sum _ _ _
    (fun _ hj => gridWeight_nonneg hd hm (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    (sum_gridWeight hdm)
    fun _ hj => isProbabilityMeasure_gridGiven hd (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- Given `S`, the coordinates in `S` are zero. -/
theorem ae_gridCond (hd : 1 ≤ d) {S : Finset (Fin m)} {i : Fin m} (hi : i ∈ S) :
    ∀ᵐ x ∂gridCond d S, x i = 0 := by
  have := isProbabilityMeasure_ite hd S
  refine (measurePreserving_eval (fun i => if i ∈ S then Measure.dirac 0 else gridUnif d)
    i).quasiMeasurePreserving.ae (p := fun t => t = 0) ?_
  rw [ite_eq_left hi, ae_dirac_eq]
  exact rfl

/-- `gridLaw d m` is carried by the hyperplanes `xᵢ = 0`, since `w_0 = 0`. -/
theorem gridLaw_support (hd : 1 ≤ d) : ∀ᵐ x ∂gridLaw d m, ∃ i, x i = 0 := by
  unfold gridLaw
  rw [ae_finsetSum_measure_iff]
  intro j _
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [gridWeight_zero]
  · refine Measure.ae_smul_measure ?_ _
    unfold gridGiven
    rw [ae_finsetSum_measure_iff]
    intro S hS
    refine Measure.ae_smul_measure ?_ _
    obtain ⟨i, hi⟩ := card_pos.mp ((mem_powersetCard.mp hS).2 ▸ hj)
    exact (ae_gridCond hd hi).mono fun x hx => ⟨i, hx⟩

/-! ### Its Fourier coefficients -/

/-- The mean of `e(l y)` for `y` uniform on `{1/(d+1), …, d/(d+1)}` is `-1/d` if `0 < |l| ≤ d`. -/
theorem integral_fourier_gridUnif (hd : 1 ≤ d) {l : ℤ} (hl : l.natAbs ≤ d) :
    ∫ y, AddCircle.fourier l y ∂gridUnif d = ((if l = 0 then 1 else -1 / d : ℝ) : ℂ) := by
  have := isProbabilityMeasure_gridUnif hd
  split_ifs with h0
  · subst h0; simp
  have hd0 : ((d + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (l / (d + 1 : ℕ)))
  have hz (a : ℕ) : (AddCircle.fourier l (((a : ℝ) / (d + 1 : ℕ) : ℝ) : UnitAddCircle) : ℂ) =
      z ^ a := by
    rw [AddCircle.fourier_coe_apply, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have hz1 : z ^ (d + 1) = 1 := by
    rw [← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    exact ⟨l, by field_simp⟩
  have hz2 : z ≠ 1 := fun h => by
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp h
    have h1 : (l : ℂ) = q * (d + 1 : ℕ) := by
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
      rw [mul_comm (q : ℂ)] at hq
      have h3 := mul_left_cancel₀ h2 hq
      rwa [div_eq_iff hd0] at h3
    have h2 : l = q * (d + 1 : ℕ) := by exact_mod_cast h1
    have h3 : (d + 1 : ℕ) ∣ l.natAbs := Int.natCast_dvd.mp ⟨q, by rw [h2, mul_comm]⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h3
    omega
  have h1 : ∑ a ∈ range d, z ^ (a + 1) = -1 := by
    have h2 := geom_sum_eq hz2 (d + 1)
    rw [hz1, sub_self, zero_div, sum_range_succ', pow_zero] at h2
    exact eq_neg_of_add_eq_zero_left h2
  rw [gridUnif, integral_finsetSum_measure fun a _ =>
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
  simp only [integral_smul_measure, integral_dirac, hz]
  rw [← smul_sum, h1, ENNReal.toReal_ofReal (by positivity), Complex.real_smul]
  push_cast; ring

/-- `E [e(n · x) | S] = (-1/d)^|supp n ∖ S|`, written as a product over the coordinates. -/
theorem integral_char_gridCond (hd : 1 ≤ d) (S : Finset (Fin m)) {n : Fin m → ℤ} (hl : l1 n ≤ d) :
    ∫ x, mFourier n x ∂gridCond d S =
      ((∏ i ∈ univ.filter fun i => n i ≠ 0,
        ((if i ∈ S then (1 + 1 / d : ℝ) else 0) + -1 / d) : ℝ) : ℂ) := by
  have := isProbabilityMeasure_ite hd S
  have h1 : ∫ x, mFourier n x ∂gridCond d S = ∏ i, ∫ y, AddCircle.fourier (n i) y
      ∂(if i ∈ S then Measure.dirac 0 else gridUnif d) :=
    integral_fintype_prod_eq_prod (𝕜 := ℂ) fun i y => AddCircle.fourier (n i) y
  rw [h1, prod_filter, Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  have hi : (n i).natAbs ≤ d :=
    (single_le_sum (f := fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hl
  split_ifs with h2 h3 h3
  · rw [integral_dirac, AddCircle.fourier_eval_zero]
    push_cast; ring
  · rw [integral_dirac, AddCircle.fourier_eval_zero, Complex.ofReal_one]
  · rw [integral_fourier_gridUnif hd hi, ite_eq_right h3, zero_add]
  · rw [integral_fourier_gridUnif hd hi, ite_eq_left (not_not.mp h3)]

/-- A given set `U` is contained in a uniform random `j`-element set with probability
`binom(j, |U|) / binom(m, |U|)`. -/
theorem card_superset_div (U : Finset (Fin m)) {j : ℕ} (hj : j ≤ m) :
    1 / (m.choose j : ℝ) * ((powersetCard j univ).filter (U ⊆ ·)).card =
      j.choose U.card / m.choose U.card := by
  have hU : U.card ≤ m := (card_le_univ U).trans_eq (Fintype.card_fin m)
  have h1 : (m.choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj).ne'
  have h2 : (m.choose U.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hU).ne'
  rcases le_or_gt U.card j with h | h
  · rw [card_filter_powersetCard_subset U univ j (subset_univ U) h, card_univ, Fintype.card_fin]
    have h3 : (m.choose j : ℝ) * j.choose U.card =
        m.choose U.card * (m - U.card).choose (j - U.card) := by exact_mod_cast Nat.choose_mul h
    field_simp
    linarith
  · rw [Nat.choose_eq_zero_of_lt h, filter_eq_empty_iff.mpr fun S hS hUS => ?_]
    · simp
    · have := card_le_card hUS
      rw [(mem_powersetCard.mp hS).2] at this
      omega

/-- The mean of a product over `T`, `|T| ≤ d`, whose factors depend only on whether the coordinate is
zero. It is the value for independent coordinates that vanish with probability `1/(d+1)`. -/
theorem sum_gridWeight_prod (hm : d + 1 ≤ m) (a b : ℝ) {T : Finset (Fin m)} (hT : T.card ≤ d) :
    ∑ j ∈ range (m + 1), gridWeight d m j * ∑ S ∈ powersetCard j univ, 1 / (m.choose j : ℝ) *
      ∏ i ∈ T, ((if i ∈ S then b else 0) + a) = (b / (d + 1) + a) ^ T.card := by
  have h1 (S : Finset (Fin m)) : ∏ i ∈ T, ((if i ∈ S then b else 0) + a) =
      ∑ U ∈ T.powerset, if U ⊆ S then b ^ U.card * a ^ (T \ U).card else 0 := by
    rw [prod_add]
    refine sum_congr rfl fun U _ => ?_
    rw [prod_const]
    split_ifs with h
    · rw [prod_congr rfl fun i hi => ite_eq_left (h hi), prod_const]
    · obtain ⟨i, hi, hiS⟩ := not_subset.mp h
      rw [prod_eq_zero hi (ite_eq_right hiS), zero_mul]
  have h2 (j : ℕ) (hj : j ∈ range (m + 1)) : ∑ S ∈ powersetCard j univ, 1 / (m.choose j : ℝ) *
      ∏ i ∈ T, ((if i ∈ S then b else 0) + a) =
      ∑ U ∈ T.powerset, j.choose U.card / m.choose U.card * (b ^ U.card * a ^ (T \ U).card) := by
    simp only [h1, ← mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← mul_assoc,
      card_superset_div U (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [sum_congr rfl fun j hj => by rw [h2 j hj, mul_sum], sum_comm, ← prod_const, prod_add]
  refine sum_congr rfl fun U hU => ?_
  have hUd : U.card ≤ d := (card_le_card (mem_powerset.mp hU)).trans hT
  have hUm : (m.choose U.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : U.card ≤ m)).ne'
  have h3 : ∑ j ∈ range (m + 1), gridWeight d m j *
      (j.choose U.card / m.choose U.card * (b ^ U.card * a ^ (T \ U).card)) =
      (∑ j ∈ range (m + 1), gridWeight d m j * j.choose U.card) *
        ((b ^ U.card * a ^ (T \ U).card) / m.choose U.card) := by
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  rw [h3, sum_gridWeight_mul_choose hm hUd, prod_const, prod_const, div_pow]
  field_simp

/-- `∫ e(n · x) = 0` for `0 < |n|₁ ≤ d` under `gridLaw d m`. -/
theorem gridLaw_moment (hd : 1 ≤ d) (hdm : d + 1 ≤ m) (hm : d ^ 3 * (d + 1) ≤ m * (m - 1))
    {n : Fin m → ℤ} (h0 : n ≠ 0) (hl : l1 n ≤ d) : ∫ x, mFourier n x ∂gridLaw d m = 0 := by
  have hint (ν : Measure (UnitAddTorus (Fin m))) (hν : IsProbabilityMeasure ν) (p : ℝ) :
      Integrable (fun x => mFourier n x) (ENNReal.ofReal p • ν) :=
    ((mFourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).smul_measure ENNReal.ofReal_ne_top
  have hj (j : ℕ) (hj : j ∈ range (m + 1)) : j ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [gridLaw, integral_finsetSum_measure fun j h =>
    hint _ (isProbabilityMeasure_gridGiven hd (hj j h)) _]
  have h1 (j : ℕ) (h : j ∈ range (m + 1)) :
      ∫ x, mFourier n x ∂(ENNReal.ofReal (gridWeight d m j) • gridGiven d m j) =
        ((gridWeight d m j * ∑ S ∈ powersetCard j univ, 1 / (m.choose j : ℝ) *
          ∏ i ∈ univ.filter fun i => n i ≠ 0,
            ((if i ∈ S then (1 + 1 / d : ℝ) else 0) + -1 / d) : ℝ) : ℂ) := by
    rw [integral_smul_measure, ENNReal.toReal_ofReal (gridWeight_nonneg hd hm (hj j h)), gridGiven,
      integral_finsetSum_measure fun S _ => hint _ (isProbabilityMeasure_gridCond hd S) _,
      Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    refine sum_congr rfl fun S _ => ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), integral_char_gridCond hd S hl,
      Complex.real_smul, Complex.ofReal_mul]
  rw [sum_congr rfl h1, ← Complex.ofReal_sum,
    sum_gridWeight_prod hdm _ _ ((suppCard_le n).trans hl)]
  have h2 : (univ.filter fun i => n i ≠ 0).card ≠ 0 := suppCard_eq_zero.not.mpr h0
  have h3 : (1 + 1 / (d : ℝ)) / (d + 1) + -1 / d = 0 := by
    have : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp
    ring
  rw [h3, zero_pow h2, Complex.ofReal_zero]

/-! ### Proposition 2.3 -/

/-- **Proposition 2.3**: for `d ≥ 1`, `m ≥ d + 1` and `m (m - 1) ≥ d³ (d + 1)` the weights are
nonnegative, `w_0 = 0`, `∑ⱼ w_j = 1`, and the law of the random point `x` has property (b) of
Proposition 2.2. -/
theorem gridLaw_cubature (hd : 1 ≤ d) (hdm : d + 1 ≤ m) (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) :
    ((∀ j ≤ m, 0 ≤ gridWeight d m j) ∧ gridWeight d m 0 = 0 ∧
      ∑ j ∈ range (m + 1), gridWeight d m j = 1) ∧
    IsProbabilityMeasure (gridLaw d m) ∧ gridLaw d m {x | ∃ i, x i = 0} = 1 ∧
      ∀ n : Fin m → ℤ, n ≠ 0 → l1 n ≤ d → ∫ x, mFourier n x ∂gridLaw d m = 0 := by
  have := isProbabilityMeasure_gridLaw hd hdm hm
  exact ⟨⟨fun _ => gridWeight_nonneg hd hm, gridWeight_zero d m, sum_gridWeight hdm⟩, this,
    ae_hyp_iff.mp (gridLaw_support hd), fun _ h0 hl => gridLaw_moment hd hdm hm h0 hl⟩

/-- **Proposition 2.3**, last assertion: `d*(m, r) ≥ d + 1` for all radii `r ≥ 0`. -/
theorem succ_le_dStar_of_grid (hd : 1 ≤ d) (hdm : d + 1 ≤ m)
    (hm : d ^ 3 * (d + 1) ≤ m * (m - 1)) {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    ((d + 1 : ℕ) : ℕ∞) ≤ dStar m r := by
  have := isProbabilityMeasure_gridLaw hd hdm hm
  exact lt_dStar_of_measure (gridLaw d m) (gridLaw_support hd)
    (fun _ h0 hl => gridLaw_moment hd hdm hm h0 hl) r hr

/-- The order `√m` announced before Proposition 2.3: `d*(m, r) ≥ ⌊√m⌋` for all `m ≥ 1` and `r ≥ 0`. -/
theorem sqrt_le_dStar (hm : 1 ≤ m) {r : Fin m → ℝ} (hr : ∀ i, 0 ≤ r i) :
    (Nat.sqrt m : ℕ∞) ≤ dStar m r := by
  have h1 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le m
  have h2 : 0 < Nat.sqrt m := Nat.sqrt_pos.mpr hm
  obtain ⟨e, he⟩ : ∃ e, Nat.sqrt m = e + 1 := ⟨Nat.sqrt m - 1, by omega⟩
  rw [he] at h1 ⊢
  rcases Nat.eq_zero_or_pos e with rfl | h3
  · exact one_le_dStar hm hr
  · have h4 : e * e + e + 1 ≤ m := by nlinarith
    refine succ_le_dStar_of_grid h3 (by nlinarith) ?_ hr
    calc e ^ 3 * (e + 1) ≤ (e * e + e + 1) * (e * e + e) := by ring_nf; nlinarith
      _ ≤ m * (m - 1) := Nat.mul_le_mul h4 (by omega)

end Paper1Signs
