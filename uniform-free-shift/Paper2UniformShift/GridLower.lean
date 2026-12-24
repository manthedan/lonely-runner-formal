module

public import Paper2UniformShift.Baseline
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Two-row grids and the ordinary shifted problem (Theorem 1.2 (ii), (iii))

At every time one of the two rows of the grid covers the circle. The gaps of that row are at most
`2ℓ` and add up to at least `1`. On the other hand the displacement of two runners is uniformly
distributed, so few gaps can be close to `2ℓ`. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

/-- A free-shift separation below `ℓ` gives phases with a runner closer than `ℓ` at all times. -/
theorem exists_lt_of_freeSep_lt {ι T : Type*} [Finite ι] [Nonempty ι] {φ : ι → T → Circ} {ℓ : ℝ}
    (h : freeSep φ < ℓ) : ∃ α : ι → Circ, ∀ s t, ∃ i, ‖s + α i + φ i t‖ < ℓ := by
  obtain ⟨α, hα⟩ := exists_lt_of_ciInf_lt h
  refine ⟨α, fun s t => ?_⟩
  obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => ‖s + α i + φ i t‖)
  exact ⟨i, hi.trans_lt ((le_ciSup (bddAbove_sep α) (s, t)).trans_lt hα)⟩

/-! ### Consecutive gaps and their distribution -/

section gaps
variable {ι : Type*} [Fintype ι] {v : ι → ℤ} {α : ι → ℝ} {ℓ : ℝ}

omit [Fintype ι] in
/-- The displacement of two runners with different speeds is uniformly distributed. -/
theorem lintegral_disp (hv : Function.Injective v) {i j : ι} (hij : i ≠ j) {Φ : ℝ → ℝ≥0∞} :
    ∫⁻ t in I01, Φ (disp v α i j t) = ∫⁻ x in I01, Φ x := by
  have hd : v j - v i ≠ 0 := sub_ne_zero.2 fun h => hij (hv h).symm
  have hd' : ((v j - v i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hd
  rw [branch_formula hd (α j - α i) (Ψ := fun t => Φ (disp v α i j t))
    fun t => by simp only [disp_add_one]]
  have h : ∀ n ∈ Finset.range (v j - v i).natAbs, ∫⁻ x in I01,
      ENNReal.ofReal |((v j - v i : ℤ) : ℝ)|⁻¹ *
        Φ (disp v α i j ((x + n - (α j - α i)) / ((v j - v i : ℤ) : ℝ)))
      = ENNReal.ofReal |((v j - v i : ℤ) : ℝ)|⁻¹ * ∫⁻ x in I01, Φ x := by
    intro n _
    rw [← lintegral_const_mul' _ _ ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [disp_eq]
    rw [mul_div_cancel₀ _ hd', add_sub_cancel, fract_add_natCast_of_mem hx]
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    ← ofReal_natCast, ← ofReal_mul (Nat.cast_nonneg _), Nat.cast_natAbs, Int.cast_abs,
    mul_inv_cancel₀ (abs_ne_zero.2 hd'), ofReal_one, one_mul]

/-- The gaps to the next runner add up to at least one full turn. -/
theorem exists_succ_map {t : ℝ} (hreg : Regular v α ℓ t) (hcard : 2 ≤ Fintype.card ι) :
    ∃ σ : ι → ι, (∀ i, σ i ≠ i ∧ Succ v α i (σ i) t) ∧ 1 ≤ ∑ i, disp v α i (σ i) t := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  choose q hq using fun i : ι => exists_ne i
  choose σ hσ hs hmin using fun i => exists_succ hreg (hq i)
  refine ⟨σ, fun i => ⟨hσ i, hs i⟩, ?_⟩
  have hpos : ∀ {i j : ι}, i ≠ j → 0 < disp v α i j t := fun h =>
    lt_of_le_of_ne (disp_nonneg _ _ _) (hreg _ _ h).1.symm
  have hinj : Function.Injective σ := by
    intro i i' h
    by_contra hne
    have h1 := hmin i i' (Ne.symm hne)
    have h2 := hmin i' i hne
    have h3 := disp_eq_sub h1
    rw [← h] at h2
    have h4 := disp_comm (v := v) (α := α) (hreg _ _ (show σ i ≠ i' from h ▸ hσ i')).1
    have h5 := disp_comm (v := v) (α := α) (hreg _ _ hne).1
    linarith [hpos (hσ i).symm]
  have hperm : ∑ i, pos v α (σ i) t = ∑ i, pos v α i t :=
    Function.Bijective.sum_comp (Finite.injective_iff_bijective.1 hinj) fun i => pos v α i t
  have hint : ∑ i, disp v α i (σ i) t = ((-∑ i, ⌊pos v α (σ i) t - pos v α i t⌋ : ℤ) : ℝ) := by
    simp only [disp, Int.fract, Finset.sum_sub_distrib, hperm]
    push_cast; ring
  have h0 : 0 < ∑ i, disp v α i (σ i) t :=
    Finset.sum_pos (fun i _ => hpos (hσ i).symm) Finset.univ_nonempty
  rw [hint] at h0 ⊢
  exact_mod_cast Int.add_one_le_iff.2 (Int.cast_pos.1 h0)

/-- The excess of a gap over `2ℓ - δ`, for gaps of length at most `2ℓ`. -/
def excess (ℓ δ x : ℝ) : ℝ≥0∞ :=
  (Ioc (2 * ℓ - δ) (2 * ℓ)).indicator (fun x => ENNReal.ofReal (x - (2 * ℓ - δ))) x

theorem ofReal_le_excess {δ x : ℝ} (hx : x ≤ 2 * ℓ) :
    ENNReal.ofReal (x - (2 * ℓ - δ)) ≤ excess ℓ δ x := by
  unfold excess
  by_cases h : 2 * ℓ - δ < x
  · rw [indicator_of_mem (show x ∈ Ioc (2 * ℓ - δ) (2 * ℓ) from ⟨h, hx⟩)]
  · rw [ofReal_of_nonpos (by linarith)]; exact zero_le

theorem measurable_excess {δ : ℝ} : Measurable (excess ℓ δ) :=
  Measurable.indicator (f := fun x => ENNReal.ofReal (x - (2 * ℓ - δ))) (by fun_prop)
    measurableSet_Ioc

theorem lintegral_excess_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫⁻ x in I01, excess ℓ δ x ≤ ENNReal.ofReal (δ ^ 2 / 2) := by
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  unfold excess
  rw [lintegral_indicator measurableSet_Ioc]
  have hle : 2 * ℓ - δ ≤ 2 * ℓ := by linarith
  rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hle]
  · congr 1
    rw [intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
      intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  · exact (ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => by
      simp only [Pi.zero_apply]; linarith [hx.1])

/-- When the circle is covered, the total excess of the gaps is large. -/
theorem le_sum_excess {t δ : ℝ} (hreg : Regular v α ℓ t) (hcard : 2 ≤ Fintype.card ι)
    (H : ∀ z : ℝ, ∃ i, ‖((z - pos v α i t : ℝ) : UnitAddCircle)‖ ≤ ℓ) :
    ENNReal.ofReal (1 - Fintype.card ι * (2 * ℓ - δ))
      ≤ ∑ e : ι × ι, chi (e.1 ≠ e.2) * excess ℓ δ (disp v α e.1 e.2 t) := by
  classical
  obtain ⟨σ, hσ, h1⟩ := exists_succ_map hreg hcard
  calc ENNReal.ofReal (1 - Fintype.card ι * (2 * ℓ - δ))
      ≤ ENNReal.ofReal (∑ i, (disp v α i (σ i) t - (2 * ℓ - δ))) := by
        refine ofReal_le_ofReal ?_
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        linarith
    _ ≤ ∑ i, ENNReal.ofReal (disp v α i (σ i) t - (2 * ℓ - δ)) :=
        Finset.le_sum_of_subadditive _ ofReal_zero.le (fun _ _ => ofReal_add_le) _ _
    _ ≤ ∑ i, ∑ j, chi (i ≠ j) * excess ℓ δ (disp v α i j t) := by
        refine Finset.sum_le_sum fun i _ => ?_
        refine le_trans ?_ (Finset.single_le_sum (fun j _ => zero_le) (Finset.mem_univ (σ i)))
        rw [chi_true (hσ i).1.symm, one_mul]
        exact ofReal_le_excess (disp_le_of_cover H (hσ i).2)
    _ = _ := (Fintype.sum_prod_type (fun e : ι × ι =>
        chi (e.1 ≠ e.2) * excess ℓ δ (disp v α e.1 e.2 t))).symm

/-- The mean total excess is at most `k (k - 1) δ² / 2`. -/
theorem lintegral_sum_excess_le (hv : Function.Injective v) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫⁻ t in I01, ∑ e : ι × ι, chi (e.1 ≠ e.2) * excess ℓ δ (disp v α e.1 e.2 t)
      ≤ ENNReal.ofReal (Fintype.card ι * (Fintype.card ι - 1) * (δ ^ 2 / 2)) := by
  classical
  have hm : ∀ e : ι × ι, Measurable fun t =>
      chi (e.1 ≠ e.2) * excess ℓ δ (disp v α e.1 e.2 t) := fun e =>
    (measurable_excess.comp (measurable_disp _ _)).const_mul _
  rw [lintegral_finsetSum _ fun e _ => hm e]
  have h : ∀ e : ι × ι, ∫⁻ t in I01, chi (e.1 ≠ e.2) * excess ℓ δ (disp v α e.1 e.2 t)
      ≤ if e.1 ≠ e.2 then ENNReal.ofReal (δ ^ 2 / 2) else 0 := by
    intro e
    by_cases he : e.1 = e.2
    · simp [he, chi]
    · rw [ite_eq_left (show e.1 ≠ e.2 from he)]
      simp only [chi_true (show e.1 ≠ e.2 from he), one_mul]
      exact (lintegral_disp hv he).trans_le (lintegral_excess_le hδ)
  refine (Finset.sum_le_sum fun e _ => h e).trans (le_of_eq ?_)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun e : ι × ι => e.1 ≠ e.2).card
      = Fintype.card ι * (Fintype.card ι - 1) := by
    have : (Finset.univ.filter fun e : ι × ι => e.1 ≠ e.2) = (Finset.univ : Finset ι).offDiag := by
      ext e; simp [Finset.mem_offDiag]
    rw [this, Finset.offDiag_card, Finset.card_univ, Nat.mul_sub_one]
  rw [hc, ← ofReal_natCast, ← ofReal_mul (Nat.cast_nonneg _)]
  congr 2
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | h0
  · simp [h0]
  · rw [Nat.cast_mul, Nat.cast_sub h0, Nat.cast_one]

end gaps

/-! ### The grid -/

/-- **Theorem 1.2 (iii).** `2n Γ({0,1} × {0,…,n-1}) ≥ 1 + n / (4(n-1))` for `n ≥ 2`. -/
theorem grid_lower {n : ℕ} (hn : 2 ≤ n) :
    1 + (n : ℝ) / (4 * (n - 1)) ≤ 2 * n * GammaRank (grid n) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hmem : ∀ (r : Fin 2) (j : Fin n), ![((r : ℕ) : ℤ), ((j : ℕ) : ℤ)] ∈ grid n := by
    intro r j
    refine mem_grid.2 ⟨?_, by positivity, by exact_mod_cast j.2⟩
    fin_cases r <;> simp
  have : Nonempty (grid n) := ⟨⟨_, hmem 0 ⟨0, by omega⟩⟩⟩
  suffices h : (1 + (n : ℝ) / (4 * (n - 1))) / (2 * n) ≤ GammaRank (grid n) by
    rwa [div_le_iff₀ (by positivity), mul_comm (GammaRank _)] at h
  by_contra hlt
  obtain ⟨ℓ, h1, h2⟩ := exists_between (not_le.1 hlt)
  obtain ⟨α, hα⟩ := exists_lt_of_freeSep_lt h1
  choose a ha using fun r j => QuotientAddGroup.mk_surjective (α ⟨_, hmem r j⟩)
  let v : Fin n → ℤ := fun j => ((j : ℕ) : ℤ)
  have hv : Function.Injective v := fun i j h => Fin.ext (Int.ofNat_inj.1 h)
  -- at every time one of the rows covers the circle
  have hcov : ∀ t : ℝ, ∃ r, ∀ z : ℝ, ∃ j, ‖((z - pos v (a r) j t : ℝ) : UnitAddCircle)‖ ≤ ℓ := by
    intro t
    by_contra hc
    push Not at hc
    choose z hz using hc
    obtain ⟨⟨u, hu⟩, hi⟩ := hα ((-z 0 : ℝ) : Circ) ![((z 0 - z 1 : ℝ) : Circ), (t : Circ)]
    have hu' := hu
    rw [show u = ![u 0, u 1] by ext i; fin_cases i <;> rfl, mem_grid] at hu'
    obtain ⟨hr, hc0, hc1⟩ := hu'
    obtain ⟨r, hr⟩ : ∃ r : Fin 2, u 0 = ((r : ℕ) : ℤ) := by
      rcases hr with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨1, by simp [h]⟩
    obtain ⟨j, hj⟩ : ∃ j : Fin n, u 1 = ((j : ℕ) : ℤ) := ⟨⟨(u 1).toNat, by omega⟩, by simp [hc0]⟩
    obtain rfl : u = ![((r : ℕ) : ℤ), ((j : ℕ) : ℤ)] := by
      ext i; fin_cases i
      · exact hr
      · exact hj
    have e : ((-z 0 : ℝ) : Circ) + α ⟨_, hu⟩ + ∑ i, (![((r : ℕ) : ℤ), ((j : ℕ) : ℤ)] : Fin 2 → ℤ) i •
        (![((z 0 - z 1 : ℝ) : Circ), (t : Circ)] : Fin 2 → Circ) i
        = -((z r - pos v (a r) j t : ℝ) : Circ) := by
      rw [← ha r j, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_neg]
      change _ + ((a r j : ℝ) : Circ) + _ = _
      rw [← AddCircle.coe_add, ← AddCircle.coe_add, ← AddCircle.coe_add]
      congr 1
      simp only [pos, v, zsmul_eq_mul]
      have hrow : ∀ r : Fin 2, (((r : ℕ) : ℤ) : ℝ) * (z 0 - z 1) = z 0 - z r :=
        Fin.forall_fin_two.2 ⟨by simp, by simp⟩
      rw [hrow]; ring
    simp only [e, norm_neg] at hi
    exact absurd hi (not_lt.2 (hz r j).le)
  set δ : ℝ := 1 / (2 * (n - 1)) with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hreg : ∀ᵐ t ∂volume.restrict I01, ∀ r, Regular v (a r) ℓ t :=
    ae_restrict_of_ae (ae_all_iff.2 fun r => ae_regular hv ℓ)
  have key : ENNReal.ofReal (1 - n * (2 * ℓ - δ))
      ≤ ENNReal.ofReal (2 * (n * (n - 1) * (δ ^ 2 / 2))) := by
    calc ENNReal.ofReal (1 - n * (2 * ℓ - δ))
        = ∫⁻ _ in I01, ENNReal.ofReal (1 - n * (2 * ℓ - δ)) := by simp
      _ ≤ ∫⁻ t in I01, ∑ r, ∑ e : Fin n × Fin n,
            chi (e.1 ≠ e.2) * excess ℓ δ (disp v (a r) e.1 e.2 t) := by
          refine lintegral_mono_ae ?_
          filter_upwards [hreg] with t ht
          obtain ⟨r, hr⟩ := hcov t
          have h := le_sum_excess (δ := δ) (ht r) (by simpa using hn) hr
          rw [Fintype.card_fin] at h
          exact h.trans (Finset.single_le_sum (f := fun r => ∑ e : Fin n × Fin n,
            chi (e.1 ≠ e.2) * excess ℓ δ (disp v (a r) e.1 e.2 t)) (fun r _ => zero_le)
            (Finset.mem_univ r))
      _ = ∑ r, ∫⁻ t in I01, ∑ e : Fin n × Fin n,
            chi (e.1 ≠ e.2) * excess ℓ δ (disp v (a r) e.1 e.2 t) :=
          lintegral_finsetSum _ fun r _ => Finset.measurable_fun_sum _ fun e _ =>
            (measurable_excess.comp (measurable_disp _ _)).const_mul _
      _ ≤ ∑ _r : Fin 2, ENNReal.ofReal (n * (n - 1) * (δ ^ 2 / 2)) :=
          Finset.sum_le_sum fun r _ => by
            have h := lintegral_sum_excess_le (ℓ := ℓ) (α := a r) hv hδ0
            rwa [Fintype.card_fin] at h
      _ = _ := by
          rw [Fin.sum_univ_two, ← two_mul, ofReal_mul two_pos.le]; norm_num
  have h3 := (ofReal_le_ofReal_iff (by positivity)).1 key
  rw [lt_div_iff₀ (by positivity)] at h2
  have e1 : (n : ℝ) * δ = 2 * (n / (4 * (n - 1))) := by rw [hδ]; field_simp; ring
  have e2 : 2 * ((n : ℝ) * (n - 1) * (δ ^ 2 / 2)) = n / (4 * (n - 1)) := by
    rw [hδ]; field_simp; ring
  rw [e2] at h3
  linarith

/-- **Theorem 1.2 (iii), equality for `n = 2`.** -/
theorem grid_lower_sharp :
    2 * ((2 : ℕ) : ℝ) * GammaRank (grid 2) = 1 + ((2 : ℕ) : ℝ) / (4 * (((2 : ℕ) : ℝ) - 1)) := by
  have := grid22
  push_cast; linarith

/-! ### The ordinary shifted problem with nearly equal speeds -/

/-- **Theorem 1.2 (ii)**, for any interval `[a, b]` that contains the speeds. -/
theorem shifted_lower_bound_of_mem_Icc (V : Finset ℤ) (hV : V.Nonempty) {a b : ℝ} (ha : 0 < a)
    (hab : ∀ u ∈ V, a ≤ u ∧ (u : ℝ) ≤ b) (α : V → Circ) :
    aConst V.card - V.card * (b - a) / (4 * ((a + b) / 2))
      ≤ V.card * ⨆ t : Circ, ⨅ u : V, ‖α u + u.1 • t‖ := by
  have : Nonempty V := hV.to_subtype
  obtain ⟨u₀, hu₀⟩ := hV
  have hab' : a ≤ b := (hab u₀ hu₀).1.trans (hab u₀ hu₀).2
  set m := (a + b) / 2 with hm
  have hm0 : 0 < m := by rw [hm]; linarith
  set S := ⨆ t : Circ, ⨅ u : V, ‖α u + u.1 • t‖ with hS
  have hbdd : BddAbove (range fun t : Circ => ⨅ u : V, ‖α u + u.1 • t‖) :=
    ⟨1 / 2, by rintro _ ⟨t, rfl⟩; exact iInf_norm_le_half _⟩
  have key : Gamma V ≤ S + (b - a) / (4 * m) := by
    refine (ciInf_le ⟨0, ?_⟩ α).trans (ciSup_le fun ⟨s, t⟩ => ?_)
    · rintro _ ⟨β, rfl⟩
      exact Real.iSup_nonneg fun p => Real.iInf_nonneg fun i => norm_nonneg _
    -- replace the shift `s` by a small change `h` of the time
    obtain ⟨σ, hσ, rfl⟩ : s ∈ ((↑) : ℝ → Circ) '' Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by
      rw [AddCircle.coe_image_Ico_eq]; trivial
    have hσ' : |σ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
    have h1 : ⨅ u : V, ‖((σ : ℝ) : Circ) + α u + u.1 • t‖
        ≤ (⨅ u : V, ‖α u + u.1 • (t + ((σ / m : ℝ) : Circ))‖) + (b - a) / (4 * m) := by
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun u => ?_
      rw [sub_le_iff_le_add]
      refine (ciInf_le (bddBelow_norm _) u).trans ?_
      have e : ((σ : ℝ) : Circ) + α u + u.1 • t
          = α u + u.1 • (t + ((σ / m : ℝ) : Circ)) + (((m - u.1) * (σ / m) : ℝ) : Circ) := by
        rw [smul_add, ← AddCircle.coe_zsmul, zsmul_eq_mul, sub_mul, mul_div_cancel₀ _ hm0.ne',
          AddCircle.coe_sub]
        abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      have h2 : ‖(((m - u.1) * (σ / m) : ℝ) : Circ)‖ ≤ |(m - u.1) * (σ / m)| :=
        QuotientAddGroup.norm_mk_le_norm
      refine h2.trans ?_
      have h3 : |m - u.1| ≤ (b - a) / 2 := by
        rw [abs_le]; constructor <;> linarith [(hab u.1 u.2).1, (hab u.1 u.2).2]
      calc |(m - u.1) * (σ / m)| = |m - u.1| * (|σ| / m) := by
            rw [abs_mul, abs_div, abs_of_pos hm0]
        _ ≤ (b - a) / 2 * (1 / 2 / m) := by gcongr
        _ = _ := by rw [div_div, div_mul_div_comm, mul_one, ← mul_assoc]; norm_num
    exact h1.trans (add_le_add_left (le_ciSup hbdd _) _)
  have h4 := (aConst_le V).trans (mul_le_mul_of_nonneg_left key (Nat.cast_nonneg _))
  have e : (V.card : ℝ) * (b - a) / (4 * m) = V.card * ((b - a) / (4 * m)) := by ring
  rw [e]; linarith

/-- **Theorem 1.2 (ii).** Let `m` be the midpoint and `D` the length of the smallest interval that
contains the positive speeds `V`. Without a free shift, `k max_t min_i ‖α_i + v_i t‖` is at least
`a_k - k D / (4 m)`, for all phases. -/
theorem shifted_lower_bound (V : Finset ℤ) (hV : V.Nonempty) (hpos : ∀ u ∈ V, 0 < u)
    (α : V → Circ) :
    aConst V.card - V.card * ((V.max' hV - V.min' hV : ℤ) : ℝ) /
        (4 * (((V.min' hV + V.max' hV : ℤ) : ℝ) / 2))
      ≤ V.card * ⨆ t : Circ, ⨅ u : V, ‖α u + u.1 • t‖ := by
  have h := shifted_lower_bound_of_mem_Icc V hV (a := V.min' hV) (b := V.max' hV)
    (by exact_mod_cast hpos _ (V.min'_mem hV))
    (fun u hu => ⟨by exact_mod_cast V.min'_le u hu, by exact_mod_cast V.le_max' u hu⟩) α
  push_cast
  exact h

end Paper2
