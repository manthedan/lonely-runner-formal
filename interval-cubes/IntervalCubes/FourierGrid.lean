module

public import IntervalCubes.FourierEnergy

/-! The energy cost of an occupied cell of length 1/(3T). -/

@[expose] public section
noncomputable section
open Finset Real intervalIntegral
namespace IntervalCubes.Fourier

private def variation (B : Finset ℕ) (T t : ℝ) :=
  12 * T * G B t ^ 2 + D B t ^ 2 / (12*T)

@[fun_prop] private lemma continuous_variation (B : Finset ℕ) (T : ℝ) :
    Continuous (variation B T) := by
  unfold variation
  fun_prop

private lemma variation_bound (B : Finset ℕ) {T a b x y : ℝ} (hT : 0 < T)
    (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    |G B y ^ 2 - G B x ^ 2| ≤ ∫ t in a..b, variation B T t := by
  have hderiv (z : ℝ) (_ : z ∈ Set.uIcc x y) :
      HasDerivAt (fun t => G B t ^ 2) (2 * G B z * D B z) z := by
    simpa [Pi.pow_def] using (hasDerivAt_G B z).pow 2
  have h := integral_eq_sub_of_hasDerivAt (f' := fun z => 2 * G B z * D B z) hderiv
    (by apply Continuous.intervalIntegrable; fun_prop)
  rw [← h]
  apply (abs_integral_le_integral_abs hxy).trans
  refine le_trans ?_ (integral_mono_interval (f := variation B T) hax hxy hyb
    (Filter.Eventually.of_forall (by intro t; unfold variation; positivity))
    ((continuous_variation B T).intervalIntegrable _ _))
  apply integral_mono_on hxy (by apply Continuous.intervalIntegrable; fun_prop)
    ((continuous_variation B T).intervalIntegrable _ _)
  intro t _
  unfold variation
  apply abs_le.mpr
  constructor
  · field_simp
    linarith only [sq_nonneg (12*T * G B t + D B t)]
  · field_simp
    linarith only [sq_nonneg (12*T * G B t - D B t)]

lemma local_cost (B : Finset ℕ) {T a b x : ℝ} (hT : 0 < T)
    (hlen : b - a = 1 / (3*T)) (hax : a ≤ x) (hxb : x ≤ b) :
    G B x ^ 2 ≤ ∫ t in a..b, energy B T t := by
  let V := ∫ t in a..b, variation B T t
  have hx (t : ℝ) (ht : t ∈ Set.Icc a b) : G B x ^ 2 - V ≤ G B t ^ 2 := by
    rcases le_total x t with h | h
    · linarith only [(abs_le.mp (variation_bound B hT hax h ht.2)).1]
    · linarith only [(abs_le.mp (variation_bound B hT ht.1 h hxb)).2]
  have h := integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => G B x ^ 2 - V)
    (g := fun t => G B t ^ 2) (hax.trans hxb) (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop) hx
  rw [integral_const, smul_eq_mul, hlen, one_div,
    inv_mul_le_iff₀ (by positivity)] at h
  change _ ≤ ∫ t in a..b, 3 * T * G B t ^ 2 + variation B T t
  rw [integral_add (by apply Continuous.intervalIntegrable; fun_prop)
    ((continuous_variation B T).intervalIntegrable _ _), integral_const_mul]
  exact sub_le_iff_le_add.mp h

def grid (T : ℕ) (x : ℝ) := ⌊3 * (T : ℝ) * x⌋₊

def point (T k : ℕ) := (k : ℝ) / (3 * T : ℝ)

lemma grid_cell {T : ℕ} (hT : 0 < (T : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    point T (grid T x) ≤ x ∧ x ≤ point T (grid T x + 1) := by
  unfold point grid
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  push_cast
  constructor
  · simpa [mul_comm x] using Nat.floor_le (show 0 ≤ 3 * (T : ℝ) * x by positivity)
  · simpa [mul_comm x] using (Nat.lt_floor_add_one (3 * (T : ℝ) * x)).le

lemma point_succ (T k : ℕ) : point T (k + 1) = point T k + 1 / (3 * T : ℝ) := by
  simp [point, add_div]

theorem cells_bound {T : ℕ} {B U : Finset ℕ} (hT : 0 < (T : ℝ))
    (hB : B ⊆ Icc 1 T) (hcard : 3 * (B.card : ℝ) ≤ T) (f : ℕ → ℝ)
    (hf : ∀ m ∈ U, 0 ≤ f m ∧ f m < 1 ∧ 0.33 * T ≤ G B (f m)) :
    ((U.image (fun m => grid T (f m))).card : ℝ) ≤ 2100 := by
  let R := U.image (fun m => grid T (f m))
  have hR : R ⊆ range (3*T) := by
    intro k hk
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
    obtain ⟨h₀, h₁, _⟩ := hf m hm
    rw [mem_range, grid, Nat.floor_lt (by positivity)]
    push_cast
    nlinarith
  have hsum : ∑ k ∈ R, (0.33 * T : ℝ)^2 ≤ 203 * (T : ℝ)^2 := by
    calc
      _ ≤ ∑ k ∈ R, ∫ t in point T k..point T (k+1), energy B T t := by
        apply sum_le_sum
        intro k hk
        obtain ⟨m, hm, rfl⟩ := mem_image.mp hk
        obtain ⟨h₀, _, h₁⟩ := hf m hm
        obtain ⟨hx, hy⟩ := grid_cell hT h₀
        refine le_trans ?_ (local_cost B hT (by rw [point_succ]; ring) hx hy)
        gcongr
      _ ≤ ∑ k ∈ range (3*T), ∫ t in point T k..point T (k+1), energy B T t := by
        apply sum_le_sum_of_subset_of_nonneg hR
        intro k _ _
        apply integral_nonneg
        · rw [point_succ]; exact le_add_of_nonneg_right (by positivity)
        · intro t _; unfold energy; positivity
      _ = ∫ t in (0 : ℝ)..1, energy B T t := by
        rw [sum_integral_adjacent_intervals (a := point T)
          (fun _ _ => (continuous_energy B T).intervalIntegrable _ _)]
        simp [point, hT.ne']
      _ ≤ _ := energy_le hT hB hcard
  rw [sum_const, nsmul_eq_mul] at hsum
  change (R.card : ℝ) ≤ 2100
  apply le_of_mul_le_mul_right _ (show 0 < (0.33 * T : ℝ)^2 by positivity)
  linarith only [hsum, sq_nonneg (T : ℝ)]

end IntervalCubes.Fourier
