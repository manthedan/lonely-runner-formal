module

public import Paper1FourierCertificates.Concentration
public import Paper1FourierCertificates.LowerSqm
public import Paper1FourierCertificates.Transfer
import Mathlib.Analysis.Real.Sqrt

/-! # Lemma 5.10: orbit coefficients

Let `u` be an additional speed and `K` the set of coordinates of Lemma 5.8. For a trigonometric
polynomial `Ξ` on the remaining coordinates whose coefficients are dominated by the weights `ω_n`,
the coefficients of `|Ξ|²` along the orbit at the frequencies `qu` with `0 < |q| ≤ Q` are tiny. The
functions live on `𝕋ᵐ` and use only frequencies that vanish on `K`. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

namespace Taper

variable {m : ℕ}

/-! ### Frequencies supported on a set of coordinates -/

/-- The frequencies with `|nᵢ| ≤ D` for `i ∈ A` and `nᵢ = 0` for `i ∉ A`. -/
def boxOn (A : Finset (Fin m)) (D : ℕ) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun i => if i ∈ A then Icc (-(D : ℤ)) D else {0}

theorem mem_boxOn {A : Finset (Fin m)} {D : ℕ} {n : Fin m → ℤ} :
    n ∈ boxOn A D ↔ (∀ i, (n i).natAbs ≤ D) ∧ ∀ i ∉ A, n i = 0 := by
  rw [boxOn, Fintype.mem_piFinset]
  constructor
  · refine fun h => ⟨fun i => ?_, fun i hi => by simpa [hi] using h i⟩
    have := h i
    split_ifs at this
    · rw [Finset.mem_Icc] at this; omega
    · rw [Finset.mem_singleton] at this; simp [this]
  · intro h i
    split_ifs with hi
    · have := h.1 i; rw [Finset.mem_Icc]; omega
    · simpa using h.2 i hi

theorem boxOn_univ (m D : ℕ) : boxOn (univ : Finset (Fin m)) D = box m D := by
  simp [boxOn, box]

theorem boxOn_subset (A : Finset (Fin m)) (D : ℕ) : boxOn A D ⊆ box m D := by
  rw [← boxOn_univ]
  exact fun n hn => mem_boxOn.mpr ⟨(mem_boxOn.mp hn).1, fun i hi => absurd (mem_univ i) hi⟩

theorem prod_boxOn {R : Type*} [CommSemiring R] (A : Finset (Fin m)) (D : ℕ)
    (f : Fin m → ℤ → R) (h : ∀ i, f i 0 = 1) :
    ∑ n ∈ boxOn A D, ∏ i, f i (n i) = ∏ i ∈ A, ∑ l ∈ Icc (-(D : ℤ)) D, f i l := by
  rw [boxOn, ← Finset.prod_univ_sum, ← Finset.prod_subset (Finset.subset_univ A)]
  · exact Finset.prod_congr rfl fun i hi => by rw [ite_eq_left hi]
  · intro i _ hi
    rw [ite_eq_right hi, Finset.sum_singleton, h]

/-- `∑_{n ∈ ℤ^A} ω_n² = Ω^{|A|}`. -/
theorem sum_boxOn (A : Finset (Fin m)) (D : ℕ) :
    ∑ n ∈ boxOn A D, omegaProd D n ^ 2 = (Omega D : ℝ) ^ A.card := by
  simp only [omegaProd, ← Finset.prod_pow]
  rw [prod_boxOn A D (fun _ l => omega D l ^ 2) fun _ => by simp [omega_zero]]
  simp [sum_omega_sq]

theorem Omega_pow_le (A : Finset (Fin m)) (D : ℕ) :
    (Omega D : ℝ) ^ A.card ≤ (Omega D : ℝ) ^ m :=
  pow_le_pow_right₀ (by exact_mod_cast one_le_Omega D)
    ((Finset.card_le_univ A).trans (by simp))

/-! ### The weights at one coordinate -/

theorem abs_omega_nat (D : ℕ) {j : ℕ} (hj : 1 ≤ j) : |omega D j| = (p D j : ℝ) / 2 := by
  have : (0 : ℝ) ≤ p D j := by exact_mod_cast p_nonneg D j
  rw [omega_nat D hj, neg_div, abs_neg, abs_of_nonneg (by positivity)]

/-- `|ω_ℓ| ≤ 1 / (2 H_D)` for `ℓ ≠ 0`. -/
theorem abs_omega_le {D : ℕ} (hD : 1 ≤ D) {l : ℤ} (hl : l ≠ 0) :
    |omega D l| ≤ 1 / (2 * H D) := by
  have hH : (0 : ℝ) < H D := by exact_mod_cast H_pos hD
  have h1 : 1 ≤ l.natAbs := by omega
  have h2 : |omega D l| = (p D l.natAbs : ℝ) / 2 := by
    rw [← abs_omega_nat D h1]
    rcases Int.natAbs_eq l with h | h
    · rw [← h]
    · conv_lhs => rw [h, omega_neg]
  have h3 : (1 : ℝ) ≤ l.natAbs := by exact_mod_cast h1
  rw [h2, p]
  push_cast
  rw [div_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)

/-- `∑_ℓ |ω_ℓ| = 2`. -/
theorem sum_abs_omega {D : ℕ} (hD : 1 ≤ D) : ∑ l ∈ Icc (-(D : ℤ)) D, |omega D l| = 2 := by
  have h1 : ∑ j ∈ Icc 1 D, (p D j : ℝ) = 1 := by exact_mod_cast sum_p hD
  rw [sum_Icc_symm, omega_zero, Finset.sum_congr rfl (g := fun j => (p D j : ℝ)), h1]
  · norm_num
  · intro j hj
    rw [omega_neg, abs_omega_nat D (Finset.mem_Icc.mp hj).1]; ring

/-- `∑_ℓ ℓ² ω_ℓ² = D / (2 H_D²)`, the second moment in (5.3). -/
theorem sum_sq_omega_sq {D : ℕ} (hD : 1 ≤ D) :
    ∑ l ∈ Icc (-(D : ℤ)) D, omega D l ^ 2 * (l : ℝ) ^ 2 = D / (2 * (H D : ℝ) ^ 2) := by
  have hH : (H D : ℝ) ≠ 0 := by exact_mod_cast (H_pos hD).ne'
  rw [sum_Icc_symm (fun l => omega D l ^ 2 * (l : ℝ) ^ 2),
    Finset.sum_congr rfl (g := fun _ => 1 / (2 * (H D : ℝ) ^ 2))]
  · rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast; ring
  · intro j hj
    have h := (Finset.mem_Icc.mp hj).1
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    rw [omega_neg, omega_nat D h, p]
    push_cast
    field_simp
    ring

/-- `|ω_ℓ|` for `|ℓ| ≤ D` and `0` otherwise. -/
def omegaT (D : ℕ) (l : ℤ) : ℝ := if l.natAbs ≤ D then |omega D l| else 0

theorem omegaT_nonneg (D : ℕ) (l : ℤ) : 0 ≤ omegaT D l := by
  rw [omegaT]; split_ifs <;> positivity

theorem omegaT_le (D : ℕ) (l : ℤ) : omegaT D l ≤ |omega D l| := by
  rw [omegaT]; split_ifs
  · exact le_rfl
  · positivity

/-- `∑_ℓ |ω_ℓ ω_{ℓ - w}| ≤ 2 / H_D` for `w ≠ 0`. -/
theorem sum_shift_le {D : ℕ} (hD : 1 ≤ D) {w : ℤ} (hw : w ≠ 0) :
    ∑ l ∈ Icc (-(D : ℤ)) D, |omega D l| * omegaT D (l - w) ≤ 2 / H D := by
  have hH : (0 : ℝ) < H D := by exact_mod_cast H_pos hD
  have key (l : ℤ) : |omega D l| * omegaT D (l - w) ≤ 1 / (2 * H D) *
      ((if l = 0 then 1 else 0) + (if l = w then 1 else 0) + |omega D l|) := by
    have hp : (0 : ℝ) ≤ 1 / (2 * H D) := by positivity
    have h1 := omegaT_nonneg D (l - w)
    by_cases h0 : l = 0
    · subst h0
      have h2 := (omegaT_le D (0 - w)).trans (abs_omega_le hD (by omega : (0 : ℤ) - w ≠ 0))
      rw [omega_zero, abs_one, one_mul, ite_eq_left rfl]
      split_ifs <;> nlinarith
    by_cases h2 : l = w
    · subst h2
      have h3 := abs_omega_le hD h0
      have h4 := (omegaT_le D (l - l)).trans (le_of_eq (by rw [sub_self, omega_zero, abs_one]))
      rw [ite_eq_right h0, ite_eq_left rfl]
      have := mul_le_mul h3 h4 h1 hp
      nlinarith [abs_nonneg (omega D l)]
    · have h3 := (omegaT_le D (l - w)).trans (abs_omega_le hD (by omega))
      rw [ite_eq_right h0, ite_eq_right h2, add_zero, zero_add, mul_comm]
      exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  refine (Finset.sum_le_sum fun l _ => key l).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, sum_abs_omega hD,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  calc 1 / (2 * (H D : ℝ)) * ((if (0 : ℤ) ∈ Icc (-(D : ℤ)) D then 1 else 0) +
        (if w ∈ Icc (-(D : ℤ)) D then 1 else 0) + 2)
      ≤ 1 / (2 * (H D : ℝ)) * (1 + 1 + 2) := by gcongr <;> split_ifs <;> norm_num
    _ = 2 / H D := by field_simp; norm_num

/-! ### Pairs of frequencies whose difference completes `qu` -/

/-- The bound `e^{-θρ/2 + mθ²V}` of Lemma 5.9 with `V = D / (2 H_D²)`. -/
def sepBound (m D : ℕ) (θ ρ : ℝ) : ℝ :=
  Real.exp (-(θ * ρ / 2) + m * (θ ^ 2 * (D / (2 * (H D : ℝ) ^ 2))))

/-- The combinatorial part of **Lemma 5.10**. Suppose that every nonzero relation of `v` is longer
than `2B + ρ`, and that every `w` that vanishes on `K` and satisfies `|wᵢ| ≤ 2D`, `w · v = k` has
`|supp w| ≥ s₀`. Then `∑ |ω_n ω_{n'}|` over the pairs of frequencies of length at most `B` that vanish on
`K` and satisfy `(n - n') · v = k` is at most `(√(3 η) + (2 / H_D)^{s₀}) Ωᵐ`. -/
theorem pair_sum_le {v : Fin m → ℤ} {D B s₀ : ℕ} (hD : 1 ≤ D) (hH : 2 ≤ H D) {ρ θ : ℝ}
    (hρ : 0 < ρ) (hθ0 : 0 ≤ θ) (hθ : θ * (2 * D) ≤ 1) {K : Finset (Fin m)} {k : ℤ}
    (hrel : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 → 2 * B + ρ ≤ l1 w)
    (hcomp : ∀ w : Fin m → ℤ, (∀ i ∈ K, w i = 0) → (∀ i, (w i).natAbs ≤ 2 * D) →
      ∑ i, w i * v i = k → s₀ ≤ suppCard w)
    {N : Finset (Fin m → ℤ)} (hN : N ⊆ boxOn Kᶜ D) (hNB : ∀ n ∈ N, l1 n ≤ B) :
    ∑ q ∈ (N ×ˢ N).filter (fun q => ∑ i, (q.1 - q.2) i * v i = k),
        |omegaProd D q.1| * |omegaProd D q.2| ≤
      (√(3 * sepBound m D θ ρ) + (2 / H D) ^ s₀) * (Omega D : ℝ) ^ m := by
  set Y := (N ×ˢ N).filter fun q => ∑ i, (q.1 - q.2) i * v i = k with hY
  set Z : ℝ := (Omega D : ℝ) ^ (Kᶜ).card with hZ
  have hO1 : (1 : ℝ) ≤ Omega D := by exact_mod_cast one_le_Omega D
  have hO : (0 : ℝ) < Omega D := by linarith
  have hZ0 : 0 < Z := by positivity
  have hHr : (2 : ℝ) ≤ H D := by exact_mod_cast hH
  have hmemY {q} (hq : q ∈ Y) : q.1 ∈ N ∧ q.2 ∈ N ∧ ∑ i, (q.1 - q.2) i * v i = k := by
    rw [hY, Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨hq.1.1, hq.1.2, hq.2⟩
  have hl1sub (a b : Fin m → ℤ) : l1 (a - b) ≤ l1 a + l1 b := by
    rw [l1, l1, l1, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Int.natAbs_sub_le _ _
  have hsumsub (a b : Fin m → ℤ) : ∑ i, (a - b) i * v i = ∑ i, a i * v i - ∑ i, b i * v i := by
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  -- A difference of length at most `2B` is not a nonzero relation.
  have hshort (a b : Fin m → ℤ) (ha : l1 a ≤ B) (hb : l1 b ≤ B)
      (h : ∑ i, (a - b) i * v i = 0) : a = b := by
    by_contra hne
    have h1 := hrel _ (sub_ne_zero.mpr hne) h
    have h2 : (l1 (a - b) : ℝ) ≤ B + B := by
      exact_mod_cast (hl1sub a b).trans (add_le_add ha hb)
    linarith
  -- Each entry of a pair determines the other one.
  have hinj1 : Set.InjOn (fun q : (Fin m → ℤ) × (Fin m → ℤ) => q.1) Y := by
    intro q hq q' hq' h
    obtain ⟨-, h2, h3⟩ := hmemY hq
    obtain ⟨-, h2', h3'⟩ := hmemY hq'
    have h : q.1 = q'.1 := h
    refine Prod.ext h (hshort _ _ (hNB _ h2) (hNB _ h2') ?_)
    rw [hsumsub] at h3 h3' ⊢
    rw [h] at h3; linarith
  have hinj2 : Set.InjOn (fun q : (Fin m → ℤ) × (Fin m → ℤ) => q.2) Y := by
    intro q hq q' hq' h
    obtain ⟨h1, -, h3⟩ := hmemY hq
    obtain ⟨h1', -, h3'⟩ := hmemY hq'
    have h : q.2 = q'.2 := h
    refine Prod.ext (hshort _ _ (hNB _ h1) (hNB _ h1') ?_) h
    rw [hsumsub] at h3 h3' ⊢
    rw [h] at h3; linarith
  -- The law of `X_S`, where `S` is the complement of `K`.
  set s : Fin m → Finset ℤ := fun i => if i ∈ Kᶜ then Icc (-(D : ℤ)) D else {0}
  set μ : Fin m → ℤ → ℝ := fun i l => omega D l ^ 2 / if i ∈ Kᶜ then (Omega D : ℝ) else 1 with hμ
  have hpw (n : Fin m → ℤ) : pw μ n = omegaProd D n ^ 2 / Z := by
    rw [pw, omegaProd, ← Finset.prod_pow, hZ]
    simp only [hμ, Finset.prod_div_distrib]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hμ0 (i : Fin m) (l : ℤ) (_ : l ∈ s i) : 0 ≤ μ i l :=
    div_nonneg (sq_nonneg _) (by split_ifs <;> positivity)
  have hμ1 (i : Fin m) : ∑ l ∈ s i, μ i l = 1 := by
    simp only [hμ, s]
    rw [← Finset.sum_div]
    split_ifs
    · rw [sum_omega_sq, div_self hO.ne']
    · simp [omega_zero]
  have hμD (i : Fin m) (l : ℤ) (hl : l ∈ s i) : |(l : ℝ)| ≤ D := by
    have h : l ∈ Icc (-(D : ℤ)) D := by
      simp only [s] at hl
      split_ifs at hl
      · exact hl
      · rw [Finset.mem_singleton] at hl; subst hl; simp
    rw [Finset.mem_Icc] at h
    exact abs_le.mpr ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hμV (i : Fin m) : ∑ l ∈ s i, μ i l * (l : ℝ) ^ 2 ≤ D / (2 * (H D : ℝ) ^ 2) := by
    simp only [hμ, s]
    split_ifs
    · simp only [div_mul_eq_mul_div]
      rw [← Finset.sum_div, sum_sq_omega_sq hD]
      exact div_le_self (by positivity) hO1
    · simp only [Finset.sum_singleton, Int.cast_zero]
      rw [zero_pow two_ne_zero, mul_zero]; positivity
  set η := sepBound m D θ ρ with hη
  have hη0 : 0 < η := Real.exp_pos _
  -- Group the pairs by their difference; all but one group have small probability.
  set d : (Fin m → ℤ) × (Fin m → ℤ) → Fin m → ℤ := fun q => q.1 - q.2 with hd
  obtain ⟨w₀, hw₀⟩ := exists_erase_sum_le (Y.image d)
    (fun w => ∑ q ∈ Y.filter fun q => d q = w, pw μ q.1)
    (fun w _ => Finset.sum_nonneg fun q _ => by rw [hpw]; positivity) hη0.le fun A hA => by
    have hgroup (A : Finset (Fin m → ℤ)) :
        ∑ w ∈ A, ∑ q ∈ Y.filter (fun q => d q = w), pw μ q.1 =
          ∑ n ∈ (Y.filter fun q => d q ∈ A).image (fun q => q.1), pw μ n := by
      rw [Finset.sum_image (hinj1.mono fun q hq => (Finset.mem_filter.mp hq).1),
        ← Finset.sum_fiberwise_of_maps_to (s := Y.filter fun q => d q ∈ A) (t := A) (g := d)
          fun q hq => (Finset.mem_filter.mp hq).2]
      refine Finset.sum_congr rfl fun w hw => Finset.sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hw⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [hgroup, hgroup]
    have hsub (A : Finset (Fin m → ℤ)) :
        (Y.filter fun q => d q ∈ A).image (fun q => q.1) ⊆ Fintype.piFinset s := by
      intro n hn
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      exact hN (hmemY (Finset.mem_filter.mp hq).1).1
    refine separated_le (ρ := ρ) hθ0 hθ hμ0 hμ1 hμD hμV (hsub _) (hsub _) ?_
    intro n hn n' hn'
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp hn'
    rw [Finset.mem_filter] at hq hq'
    obtain ⟨h1, h2, h3⟩ := hmemY hq.1
    obtain ⟨h1', h2', h3'⟩ := hmemY hq'.1
    have hne : d q - d q' ≠ 0 := sub_ne_zero.mpr fun h =>
      (Finset.mem_sdiff.mp hq'.2).2 (h ▸ hq.2)
    have h4 := hrel _ hne (by rw [hsumsub, h3, h3', sub_self])
    have e : d q - d q' = (q.1 - q'.1) - (q.2 - q'.2) := by simp only [hd]; abel
    have h5 : l1 (d q - d q') ≤ l1 (q.1 - q'.1) + (B + B) := by
      rw [e]
      exact (hl1sub _ _).trans (Nat.add_le_add_left
        ((hl1sub _ _).trans (add_le_add (hNB _ h2) (hNB _ h2'))) _)
    have h6 : (l1 (d q - d q') : ℝ) ≤ l1 (q.1 - q'.1) + (B + B) := by exact_mod_cast h5
    linarith
  -- Squares of the weights over first and over second entries.
  have hfst : ∑ q ∈ Y.filter (fun q => d q ≠ w₀), omegaProd D q.1 ^ 2 ≤ 3 * η * Z := by
    have e : ∑ q ∈ Y.filter (fun q => d q ≠ w₀), pw μ q.1 =
        ∑ w ∈ (Y.image d).erase w₀, ∑ q ∈ Y.filter (fun q => d q = w), pw μ q.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Y.filter fun q => d q ≠ w₀)
        (t := (Y.image d).erase w₀) (g := d) fun q hq => ?_]
      · refine Finset.sum_congr rfl fun w hw => Finset.sum_congr ?_ fun _ _ => rfl
        ext q
        simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
          ⟨⟨h.1, h.2 ▸ Finset.ne_of_mem_erase hw⟩, h.2⟩⟩
      · rw [Finset.mem_filter] at hq
        exact Finset.mem_erase.mpr ⟨hq.2, Finset.mem_image_of_mem d hq.1⟩
    rw [← e] at hw₀
    simp only [hpw] at hw₀
    rwa [← Finset.sum_div, div_le_iff₀ hZ0] at hw₀
  have hsnd : ∑ q ∈ Y.filter (fun q => d q ≠ w₀), omegaProd D q.2 ^ 2 ≤ Z := by
    rw [hZ, ← sum_boxOn, ← Finset.sum_image (f := fun n => omegaProd D n ^ 2)
      (hinj2.mono fun q hq => (Finset.mem_filter.mp hq).1)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
    exact hN (hmemY (Finset.mem_filter.mp hq).1).2.1
  have hrest : ∑ q ∈ Y.filter (fun q => d q ≠ w₀), |omegaProd D q.1| * |omegaProd D q.2| ≤
      √(3 * η) * Z := by
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
    simp only [sq_abs]
    calc √(∑ q ∈ Y.filter (fun q => d q ≠ w₀), omegaProd D q.1 ^ 2) *
          √(∑ q ∈ Y.filter (fun q => d q ≠ w₀), omegaProd D q.2 ^ 2)
        ≤ √(3 * η * Z) * √Z :=
          mul_le_mul (Real.sqrt_le_sqrt hfst) (Real.sqrt_le_sqrt hsnd) (Real.sqrt_nonneg _)
            (Real.sqrt_nonneg _)
      _ = √(3 * η) * Z := by
          rw [Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt hZ0.le]
  -- The remaining group: its difference has large support.
  have hbig : ∑ q ∈ Y.filter (fun q => d q = w₀), |omegaProd D q.1| * |omegaProd D q.2| ≤
      (2 / H D) ^ s₀ * Z := by
    rcases (Y.filter fun q => d q = w₀).eq_empty_or_nonempty with he | ⟨q₀, hq₀⟩
    · rw [he, Finset.sum_empty]; positivity
    rw [Finset.mem_filter] at hq₀
    obtain ⟨h1, h2, h3⟩ := hmemY hq₀.1
    have hb1 := mem_boxOn.mp (hN h1)
    have hb2 := mem_boxOn.mp (hN h2)
    have hwK (i : Fin m) (hi : i ∈ K) : w₀ i = 0 := by
      rw [← hq₀.2]
      have h4 := hb1.2 i (by simpa using hi)
      have h5 := hb2.2 i (by simpa using hi)
      simp [hd, h4, h5]
    have hs : s₀ ≤ suppCard w₀ := by
      refine hcomp w₀ hwK (fun i => ?_) (by rw [← hq₀.2]; exact h3)
      rw [← hq₀.2]
      have h4 := hb1.1 i
      have h5 := hb2.1 i
      simp only [hd, Pi.sub_apply]; omega
    have hstep : ∑ q ∈ Y.filter (fun q => d q = w₀), |omegaProd D q.1| * |omegaProd D q.2| ≤
        ∑ n ∈ boxOn Kᶜ D, ∏ i, |omega D (n i)| * omegaT D (n i - w₀ i) := by
      have h4 (q) (hq : q ∈ Y.filter fun q => d q = w₀) :
          |omegaProd D q.1| * |omegaProd D q.2| =
            ∏ i, |omega D (q.1 i)| * omegaT D (q.1 i - w₀ i) := by
        rw [Finset.mem_filter] at hq
        have h5 := mem_boxOn.mp (hN (hmemY hq.1).2.1)
        rw [omegaProd, omegaProd, Finset.abs_prod, Finset.abs_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have h6 : q.1 i - w₀ i = q.2 i := by rw [← hq.2]; simp [hd]
        rw [h6, omegaT, ite_eq_left (h5.1 i)]
      rw [Finset.sum_congr rfl h4, ← Finset.sum_image
        (f := fun n : Fin m → ℤ => ∏ i, |omega D (n i)| * omegaT D (n i - w₀ i))
        (hinj1.mono fun q hq => (Finset.mem_filter.mp hq).1)]
      refine Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun _ _ _ =>
        Finset.prod_nonneg fun i _ => mul_nonneg (abs_nonneg _) (omegaT_nonneg _ _)
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
      exact hN (hmemY (Finset.mem_filter.mp hq).1).1
    refine hstep.trans ?_
    rw [boxOn, ← Finset.prod_univ_sum (fun i => if i ∈ Kᶜ then Icc (-(D : ℤ)) D else {0})
      fun i l => |omega D l| * omegaT D (l - w₀ i)]
    have hfac (i : Fin m) : ∑ l ∈ (if i ∈ Kᶜ then Icc (-(D : ℤ)) D else {0}),
        |omega D l| * omegaT D (l - w₀ i) ≤
          (if i ∈ Kᶜ then (Omega D : ℝ) else 1) * if w₀ i ≠ 0 then 2 / (H D : ℝ) else 1 := by
      by_cases hi : i ∈ K
      · have h0 := hwK i hi
        have hi' : i ∉ Kᶜ := by simpa using hi
        simp [hi', h0, omega_zero, omegaT]
      · have hi' : i ∈ Kᶜ := by simpa using hi
        rw [ite_eq_left hi', ite_eq_left hi']
        by_cases h0 : w₀ i = 0
        · rw [ite_eq_right (by simpa using h0), mul_one, h0, ← sum_omega_sq]
          refine Finset.sum_le_sum fun l _ => ?_
          rw [sub_zero, ← sq_abs, _root_.sq]
          exact mul_le_mul_of_nonneg_left (omegaT_le D l) (abs_nonneg _)
        · rw [ite_eq_left h0]
          exact (sum_shift_le hD h0).trans (le_mul_of_one_le_left (by positivity) hO1)
    refine (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (abs_nonneg _) (omegaT_nonneg _ _)) fun i _ => hfac i).trans ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, ← hZ, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hZ0.le
    exact pow_le_pow_of_le_one (by positivity) ((div_le_one (by linarith)).mpr hHr) hs
  rw [← Finset.sum_filter_add_sum_filter_not Y (fun q => d q = w₀)]
  have h1 := add_le_add hbig hrest
  refine h1.trans ?_
  rw [← add_mul, add_comm]
  exact mul_le_mul_of_nonneg_left (Omega_pow_le _ _) (by positivity)

/-! ### Fourier coefficients along the orbit -/

/-- The coefficient of `|Ξ|²` along the orbit at the frequency `k` is a sum over the pairs of
frequencies with `(n - n') · v = k`. -/
theorem integral_orb_coef (N : Finset (Fin m → ℤ)) (a : (Fin m → ℤ) → ℂ) (v : Fin m → ℤ)
    (φ : Fin m → ℝ) (k : ℤ) :
    ∫ t in (0 : ℝ)..1, ((‖charSum N a (orb (fun i => v i) φ t)‖ ^ 2 : ℝ) : ℂ) * ee (-(k * t)) =
      ∑ q ∈ (N ×ˢ N).filter (fun q => ∑ i, (q.1 - q.2) i * v i = k),
        a q.1 * (starRingEnd ℂ) (a q.2) * ee (∑ i, ((q.1 - q.2) i : ℝ) * φ i) := by
  have e (t : ℝ) : ((‖charSum N a (orb (fun i => v i) φ t)‖ ^ 2 : ℝ) : ℂ) * ee (-(k * t)) =
      ∑ q ∈ N ×ˢ N, a q.1 * (starRingEnd ℂ) (a q.2) * ee (∑ i, ((q.1 - q.2) i : ℝ) * φ i) *
        ee ((∑ i, (q.1 - q.2) i * v i - k : ℤ) * t) := by
    push_cast
    rw [← Complex.mul_conj']
    conv_lhs => rw [charSum, map_sum, Finset.sum_mul_sum, ← Finset.sum_product', Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : mFourier q.1 (orb (fun i => v i) φ t) *
        (starRingEnd ℂ) (mFourier q.2 (orb (fun i => v i) φ t)) =
          mFourier (q.1 - q.2) (orb (fun i => v i) φ t) := by
      rw [← mFourier_neg, sub_eq_add_neg, mFourier_add]
    have h2 : ee ((∑ i, ((q.1 - q.2) i : ℝ) * (v i : ℝ) - k) * t) =
        ee ((∑ i, ((q.1 - q.2) i : ℝ) * (v i : ℝ)) * t) * ee (-(k * t)) := by
      rw [← ee_add]; congr 1; ring
    rw [map_mul, h2, mul_mul_mul_comm, h1, char_orb]
    ring
  have hc (q : (Fin m → ℤ) × (Fin m → ℤ)) : Continuous fun t : ℝ =>
      a q.1 * (starRingEnd ℂ) (a q.2) * ee (∑ i, ((q.1 - q.2) i : ℝ) * φ i) *
        ee ((∑ i, (q.1 - q.2) i * v i - k : ℤ) * t) :=
    continuous_const.mul (continuous_ee.comp (by fun_prop))
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun q _ => (hc q).intervalIntegrable _ _]
  simp only [intervalIntegral.integral_const_mul, integral_ee_int, sub_eq_zero, mul_ite, mul_one,
    mul_zero]
  rw [Finset.sum_filter]

/-- **Lemma 5.10**, first step. -/
theorem norm_orb_coef_le {N : Finset (Fin m → ℤ)} {a : (Fin m → ℤ) → ℂ} {D : ℕ} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (ha : ∀ n ∈ N, ‖a n‖ ≤ ζ * |omegaProd D n|) (v : Fin m → ℤ) (φ : Fin m → ℝ)
    (k : ℤ) :
    ‖∫ t in (0 : ℝ)..1, ((‖charSum N a (orb (fun i => v i) φ t)‖ ^ 2 : ℝ) : ℂ) * ee (-(k * t))‖ ≤
      ζ ^ 2 * ∑ q ∈ (N ×ˢ N).filter (fun q => ∑ i, (q.1 - q.2) i * v i = k),
        |omegaProd D q.1| * |omegaProd D q.2| := by
  rw [integral_orb_coef, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q hq => ?_)
  rw [Finset.mem_filter, Finset.mem_product] at hq
  rw [norm_mul, norm_mul, norm_ee, mul_one, RCLike.norm_conj]
  refine (mul_le_mul (ha _ hq.1.1) (ha _ hq.1.2) (norm_nonneg _) (by positivity)).trans
    (le_of_eq (by ring))

/-- The mean of `|Ξ|²` along the orbit is at most `∑ |a_n|²` if `v` has no nonzero relation of length
at most `2B`. -/
theorem norm_orb_coef_zero_le {N : Finset (Fin m → ℤ)} {B : ℕ} (hNB : ∀ n ∈ N, l1 n ≤ B)
    {v : Fin m → ℤ} (hrel : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 → 2 * B < l1 w)
    (a : (Fin m → ℤ) → ℂ) (φ : Fin m → ℝ) :
    ‖∫ t in (0 : ℝ)..1, ((‖charSum N a (orb (fun i => v i) φ t)‖ ^ 2 : ℝ) : ℂ) *
      ee (-((0 : ℤ) * t))‖ ≤ ∑ n ∈ N, ‖a n‖ ^ 2 := by
  rw [integral_orb_coef]
  have hd : ∑ n ∈ N, ‖a n‖ ^ 2 = ∑ q ∈ N.diag, ‖a q.1‖ * ‖a q.2‖ := by
    rw [Finset.sum_diag]; exact Finset.sum_congr rfl fun n _ => _root_.sq _
  rw [hd]
  refine (norm_sum_le _ _).trans ?_
  have hterm (q : (Fin m → ℤ) × (Fin m → ℤ)) :
      ‖a q.1 * (starRingEnd ℂ) (a q.2) * ee (∑ i, ((q.1 - q.2) i : ℝ) * φ i)‖ =
        ‖a q.1‖ * ‖a q.2‖ := by
    rw [norm_mul, norm_mul, norm_ee, mul_one, RCLike.norm_conj]
  simp only [hterm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) fun _ _ _ => by positivity
  rw [Finset.mem_filter, Finset.mem_product] at hq
  rw [Finset.mem_diag]
  refine ⟨hq.1.1, by_contra fun hne => ?_⟩
  have h1 := hrel _ (sub_ne_zero.mpr hne) hq.2
  have h2 : l1 (q.1 - q.2) ≤ l1 q.1 + l1 q.2 := by
    rw [l1, l1, l1, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => Int.natAbs_sub_le _ _
  have h3 := hNB _ hq.1.1
  have h4 := hNB _ hq.1.2
  omega

end Taper

end Paper1
