module

public import Paper2UniformShift.GridLower
import Mathlib.Tactic

/-! # Scaled displacements, lifts and the gap density

For `k` runners the displacements are multiplied by `k`, so that the mean gap is `1`. A lift of runner
`m` seen from runner `i` moves on a straight line; this is the language of the geometric arguments.
The density `dens` of the gaps is a sum over the branches of the pairs of runners (§2.2). -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} (v : Fin k → ℤ) (α : Fin k → ℝ)

/-- The scaled displacement from runner `i` forward to runner `j`, in `[0, k)`. -/
def gp (i j : Fin k) (t : ℝ) : ℝ := k * disp v α i j t

/-- The scaled relative velocity of `j` seen from `i`. -/
def sl (i j : Fin k) : ℝ := k * ((v j : ℝ) - v i)

/-- `c` is the scaled position at time `t` of a lift of runner `m`, seen from runner `i`. -/
def Lift (i m : Fin k) (t c : ℝ) : Prop := ∃ n : ℤ, c = k * (pos v α m t - pos v α i t + n)

variable {v α} {i j m : Fin k} {t c c' : ℝ}

theorem card_pos_of (i : Fin k) : (0 : ℝ) < k := by exact_mod_cast i.pos

theorem gp_nonneg (i j : Fin k) (t : ℝ) : 0 ≤ gp v α i j t :=
  mul_nonneg (Nat.cast_nonneg _) (disp_nonneg _ _ _)

theorem gp_lt (i j : Fin k) (t : ℝ) : gp v α i j t < k := by
  have := mul_lt_mul_of_pos_left (disp_lt_one (v := v) (α := α) i j t) (card_pos_of i)
  rwa [mul_one] at this

theorem gp_add_one (i j : Fin k) (t : ℝ) : gp v α i j (t + 1) = gp v α i j t := by
  rw [gp, disp_add_one, gp]

theorem gp_lt_gp {i j i' j' : Fin k} : gp v α i j t < gp v α i' j' t ↔
    disp v α i j t < disp v α i' j' t := by
  unfold gp; exact mul_lt_mul_iff_right₀ (card_pos_of i)

theorem gp_ne_zero (h : disp v α i j t ≠ 0) : gp v α i j t ≠ 0 :=
  mul_ne_zero (card_pos_of i).ne' h

@[fun_prop]
theorem measurable_gp (i j : Fin k) : Measurable (gp v α i j) := by unfold gp; fun_prop

theorem sl_ne_zero (hv : Function.Injective v) (h : i ≠ j) : sl v i j ≠ 0 :=
  mul_ne_zero (card_pos_of i).ne' (sub_ne_zero.2 fun e => h (hv (by exact_mod_cast e)).symm)

theorem sl_neg (i j : Fin k) : sl v j i = -sl v i j := by unfold sl; ring

theorem sl_add (i j m : Fin k) : sl v i j + sl v j m = sl v i m := by unfold sl; ring

/-! ### Lifts -/

theorem lift_gp (i m : Fin k) (t : ℝ) : Lift v α i m t (gp v α i m t) := by
  refine ⟨-⌊pos v α m t - pos v α i t⌋, ?_⟩
  unfold gp disp Int.fract; push_cast; ring

theorem Lift.shift (h : Lift v α i m t c) (s : ℝ) : Lift v α i m (t + s) (c + sl v i m * s) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n, by unfold sl pos; ring⟩

theorem Lift.neg (h : Lift v α i m t c) : Lift v α m i t (-c) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨-n, by push_cast; ring⟩

theorem Lift.add (h : Lift v α i m t c) (h' : Lift v α m j t c') : Lift v α i j t (c + c') := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  exact ⟨n + n', by push_cast; ring⟩

theorem Lift.eq_of_abs_lt (h : Lift v α i m t c) (h' : Lift v α i m t c') (hlt : |c - c'| < k) :
    c = c' := by
  obtain ⟨n, rfl⟩ := h
  obtain ⟨n', rfl⟩ := h'
  have hk := card_pos_of i
  rw [← mul_sub, abs_mul, abs_of_pos hk, mul_lt_iff_lt_one_right hk] at hlt
  have h1 : |((n - n' : ℤ) : ℝ)| < 1 := by
    convert hlt using 2; push_cast; ring
  have h2 : n - n' = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [show n = n' by omega]

theorem Lift.eq_gp (h : Lift v α i m t c) (h0 : 0 ≤ c) (h1 : c < k) : c = gp v α i m t :=
  h.eq_of_abs_lt (lift_gp i m t) (by
    rw [abs_lt]
    constructor <;> linarith [gp_nonneg (v := v) (α := α) i m t, gp_lt (v := v) (α := α) i m t])

/-- Adding a full turn to a lift. -/
theorem Lift.add_card (h : Lift v α i m t c) : Lift v α i m t (c + k) := by
  obtain ⟨n, rfl⟩ := h
  exact ⟨n + 1, by push_cast; ring⟩

/-- No lift of another runner lies strictly between a runner and its successor. -/
theorem Succ.false_of_lift (hs : Succ v α i j t) (hm : m ≠ i) (h : Lift v α i m t c) (h0 : 0 < c)
    (h1 : c < gp v α i j t) : False := by
  have h2 := h.eq_gp h0.le (h1.trans (gp_lt _ _ _))
  by_cases hmj : m = j
  · subst hmj; linarith
  · have := gp_lt_gp.2 (hs m hm hmj)
    linarith

/-- The same seen from the front runner. -/
theorem Succ.false_of_lift' (hs : Succ v α i j t) (h : Lift v α m j t c) (h0 : 0 < c)
    (h1 : c < gp v α i j t) : False := by
  by_cases hmi : m = i
  · subst hmi
    have := h.eq_gp h0.le (h1.trans (gp_lt _ _ _))
    linarith
  · exact hs.false_of_lift hmi ((lift_gp i j t).add h.neg) (by linarith) (by linarith)

/-- Linear motion of a displacement that stays in `[0, k)`. -/
theorem gp_shift (i j : Fin k) (t s : ℝ) (h0 : 0 ≤ gp v α i j t + sl v i j * s)
    (h1 : gp v α i j t + sl v i j * s < k) :
    gp v α i j (t + s) = gp v α i j t + sl v i j * s :=
  (((lift_gp i j t).shift s).eq_gp h0 h1).symm

theorem Succ.unique (h : Succ v α i j t) (h' : Succ v α i m t) (hj : j ≠ i) (hm : m ≠ i) :
    j = m := by
  by_contra hne
  exact absurd (h m hm (Ne.symm hne)) (not_lt.2 (h' j hj hne).le)

theorem Succ.unique' (h : Succ v α i j t) (h' : Succ v α m j t) (hi : i ≠ j) (hm : m ≠ j) :
    i = m := by
  by_contra hne
  have h1 := lt_disp_iff.2 (h m (Ne.symm hne) hm)
  have h2 := lt_disp_iff.2 (h' i hne hi)
  linarith

/-! ### Reflection and reversal -/

theorem disp_reflect (i j : Fin k) (t : ℝ) :
    disp (fun a => -v a) (fun a => -α a) i j t = disp v α j i t := by
  unfold disp pos; congr 1; push_cast; ring

theorem disp_reverse (i j : Fin k) (t : ℝ) :
    disp v (fun a => -α a) i j t = disp v α j i (-t) := by
  unfold disp pos; congr 1; ring

theorem gp_reflect (i j : Fin k) (t : ℝ) :
    gp (fun a => -v a) (fun a => -α a) i j t = gp v α j i t := by
  rw [gp, disp_reflect, gp]

theorem gp_reverse (i j : Fin k) (t : ℝ) : gp v (fun a => -α a) i j t = gp v α j i (-t) := by
  rw [gp, disp_reverse, gp]

theorem sl_reflect (i j : Fin k) : sl (fun a => -v a) i j = sl v j i := by
  unfold sl; push_cast; ring

theorem succ_reflect : Succ (fun a => -v a) (fun a => -α a) j i t ↔ Succ v α i j t := by
  simp only [Succ, disp_reflect]
  exact ⟨fun h m h1 h2 => lt_disp_iff.1 (h m h2 h1), fun h m h1 h2 => lt_disp_iff.2 (h m h2 h1)⟩

theorem succ_reverse : Succ v (fun a => -α a) j i t ↔ Succ v α i j (-t) := by
  simp only [Succ, disp_reverse]
  exact ⟨fun h m h1 h2 => lt_disp_iff.1 (h m h2 h1), fun h m h1 h2 => lt_disp_iff.2 (h m h2 h1)⟩

/-! ### Branches -/

variable (v α)

/-- The branch number `n` of the pair `(i, j)`: a time at which the scaled displacement is `x`. -/
def br (i j : Fin k) (n : ℕ) (x : ℝ) : ℝ := (x / k + n - (α j - α i)) / ((v j - v i : ℤ) : ℝ)

/-- The number of branches of a pair. -/
def nb (i j : Fin k) : ℕ := (v j - v i).natAbs

variable {v α}

@[fun_prop]
theorem measurable_br (i j : Fin k) (n : ℕ) : Measurable (br v α i j n) := by unfold br; fun_prop

theorem cast_nb (i j : Fin k) : ((nb v i j : ℕ) : ℝ) = |((v j - v i : ℤ) : ℝ)| := by
  rw [nb, Nat.cast_natAbs, Int.cast_abs]

theorem nb_pos (hv : Function.Injective v) (h : i ≠ j) : (0 : ℝ) < nb v i j := by
  rw [cast_nb]; exact abs_pos.2 (by exact_mod_cast sub_ne_zero.2 fun e => h (hv e).symm)

theorem gp_br (hv : Function.Injective v) (h : i ≠ j) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) k) :
    gp v α i j (br v α i j n x) = x := by
  have hk := card_pos_of i
  have hd : ((v j - v i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 fun e => h (hv e).symm
  have hx' : x / k ∈ I01 := ⟨div_nonneg hx.1 hk.le, (div_lt_one hk).2 hx.2⟩
  rw [gp, disp_eq, br, mul_div_cancel₀ _ hd, add_sub_cancel, fract_add_natCast_of_mem hx',
    mul_div_cancel₀ _ hk.ne']

theorem br_add (hv : Function.Injective v) (h : i ≠ j) (n : ℕ) (x y : ℝ) :
    br v α i j n x + (y - x) / sl v i j = br v α i j n y := by
  have hk := (card_pos_of i).ne'
  have hd : ((v j - v i : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 fun e => h (hv e).symm
  have e : sl v i j = k * ((v j - v i : ℤ) : ℝ) := by unfold sl; push_cast; ring
  rw [e]; unfold br; field_simp; ring

/-- Scaling of one period. -/
theorem lintegral_scale (hk : 0 < k) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in I01, f x = ENNReal.ofReal (1 / k) * ∫⁻ y in Ico (0 : ℝ) k, f (y / k) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ico (0 : ℝ) k)
    (f := fun y => y / k) (f' := fun _ => 1 / k) measurableSet_Ico
    (fun x _ => by simpa using ((hasDerivAt_id x).div_const (k : ℝ)).hasDerivWithinAt)
    (fun x _ y _ hxy => by simpa [hk'.ne'] using hxy) f
  have e : (fun y : ℝ => y / k) '' Ico (0 : ℝ) k = I01 := by
    ext x
    simp only [mem_image, mem_Ico]
    refine ⟨?_, fun hx => ⟨x * k, ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩, by field_simp⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact ⟨div_nonneg hy.1 hk'.le, (div_lt_one hk').2 hy.2⟩
  rw [e, abs_of_pos (by positivity)] at h
  rw [h, lintegral_const_mul' _ _ ofReal_ne_top]

/-- **Equation (2.2).** The integral over the times is a sum of integrals over the branches. -/
theorem lintegral_branch (hv : Function.Injective v) (h : i ≠ j) {Ψ : ℝ → ℝ≥0∞}
    (hΨ : Function.Periodic Ψ 1) : ∫⁻ t in I01, Ψ t = ENNReal.ofReal (1 / (k * nb v i j)) *
      ∑ n ∈ Finset.range (nb v i j), ∫⁻ x in Ico (0 : ℝ) k, Ψ (br v α i j n x) := by
  have hd : v j - v i ≠ 0 := sub_ne_zero.2 fun e => h (hv e).symm
  have hk := card_pos_of i
  rw [branch_formula hd (α j - α i) hΨ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [lintegral_const_mul' _ _ ofReal_ne_top, lintegral_scale i.pos, ← mul_assoc,
    ← ofReal_mul (by positivity)]
  congr 2
  rw [cast_nb]; field_simp

variable (v α)

/-- The time at which the scaled displacement, followed linearly from time `t`, is `b`. -/
def jt (b : ℝ) (i j : Fin k) (t : ℝ) : ℝ := t + (b - gp v α i j t) / sl v i j

/-- The density of the gaps, `g = ∑_β μ_β χ_β`. -/
def dens (x : ℝ) : ℝ≥0∞ := ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) *
  (ENNReal.ofReal (1 / (k * (k * nb v e.1 e.2))) *
    ∑ n ∈ Finset.range (nb v e.1 e.2), chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)))

variable {v α}

theorem joinTime_eq (b : ℝ) (i j : Fin k) (t : ℝ) : joinTime v α (b / k) i j t = jt v α b i j t := by
  have hk := (card_pos_of i).ne'
  unfold joinTime jt gp sl
  rw [← mul_div_mul_left (b / k - disp v α i j t) _ hk, mul_sub, mul_div_cancel₀ _ hk]

theorem jt_add_one (b : ℝ) (i j : Fin k) (t : ℝ) : jt v α b i j (t + 1) = jt v α b i j t + 1 := by
  unfold jt; rw [gp_add_one]; ring

theorem jt_br (hv : Function.Injective v) (h : i ≠ j) (n : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) k)
    (b : ℝ) : jt v α b i j (br v α i j n x) = br v α i j n b := by
  rw [jt, gp_br hv h n hx, br_add hv h]

theorem measurable_chi_succ_br (i j : Fin k) (n : ℕ) :
    Measurable fun x => chi (Succ v α i j (br v α i j n x)) :=
  (measurable_chi (measurableSet_succ i j)).comp (measurable_br i j n)

@[fun_prop]
theorem measurable_dens : Measurable (dens v α) := by
  unfold dens
  refine Finset.measurable_fun_sum _ fun e _ => ((Finset.measurable_fun_sum _ fun n _ =>
    measurable_chi_succ_br _ _ _).const_mul _).const_mul _

theorem dens_le_one (hv : Function.Injective v) (x : ℝ) : dens v α x ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [dens]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  calc dens v α x ≤ ∑ _e : Fin k × Fin k, ENNReal.ofReal (1 / (k * k)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases h : e.1 = e.2
        · rw [chi_false (not_not.2 h), zero_mul]; exact zero_le
        rw [chi_true h, one_mul]
        have hn := nb_pos hv h
        calc _ ≤ ENNReal.ofReal (1 / (k * (k * nb v e.1 e.2))) *
              ∑ _n ∈ Finset.range (nb v e.1 e.2), 1 := by gcongr; exact chi_le_one _
          _ = ENNReal.ofReal (1 / (k * k)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ← ofReal_natCast,
              ← ofReal_mul (by positivity)]
            congr 1; field_simp
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          ← ofReal_natCast, ← ofReal_mul (by positivity), Nat.cast_mul,
          mul_one_div_cancel (by positivity), ofReal_one]

/-- The sum over the ordered pairs of different runners of an integral over one period. -/
def pairSum (f : Fin k → Fin k → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) * ∫⁻ t in I01, f e.1 e.2 t

theorem pairSum_congr {f f' : Fin k → Fin k → ℝ → ℝ≥0∞}
    (h : ∀ i j, i ≠ j → ∫⁻ t in I01, f i j t = ∫⁻ t in I01, f' i j t) : pairSum f = pairSum f' := by
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.1 = e.2
  · rw [chi_false (not_not.2 he), zero_mul, zero_mul]
  · rw [h _ _ he]

/-- **The sampled gap has density `g`.** -/
theorem pairSum_succ (hv : Function.Injective v) {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    pairSum (fun i j t => chi (Succ v α i j t) * φ (gp v α i j t))
      = ENNReal.ofReal k * ∫⁻ x in Ico (0 : ℝ) k, dens v α x * φ x := by
  have hm : ∀ e : Fin k × Fin k, ∀ n, Measurable fun x =>
      chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)) := fun e n => measurable_chi_succ_br _ _ _
  have h1 : ∫⁻ x in Ico (0 : ℝ) k, dens v α x * φ x = ∑ e : Fin k × Fin k, chi (e.1 ≠ e.2) *
      (ENNReal.ofReal (1 / (k * (k * nb v e.1 e.2))) * ∑ n ∈ Finset.range (nb v e.1 e.2),
        ∫⁻ x in Ico (0 : ℝ) k, chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)) * φ x) := by
    simp only [dens, Finset.sum_mul]
    have hm1 : ∀ e : Fin k × Fin k, Measurable fun x => chi (e.1 ≠ e.2) *
        (ENNReal.ofReal (1 / (k * (k * nb v e.1 e.2))) * ∑ n ∈ Finset.range (nb v e.1 e.2),
          chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x))) * φ x := fun e =>
      (((Finset.measurable_fun_sum _ fun n _ => hm e n).const_mul _).const_mul _).mul hφ
    have hm2 : ∀ (e : Fin k × Fin k) (n : ℕ), Measurable fun x =>
        chi (Succ v α e.1 e.2 (br v α e.1 e.2 n x)) * φ x := fun e n => (hm e n).mul hφ
    rw [lintegral_finsetSum _ fun e _ => hm1 e]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← lintegral_finsetSum _ fun n _ => hm2 e n, ← lintegral_const_mul' _ _ ofReal_ne_top,
      ← lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _))]
    refine lintegral_congr fun x => ?_
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
  rw [h1, Finset.mul_sum, pairSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.1 = e.2
  · rw [chi_false (not_not.2 he)]; simp
  have hk := card_pos_of e.1
  rw [chi_true (show e.1 ≠ e.2 from he), one_mul, one_mul, ← mul_assoc, ← ofReal_mul hk.le,
    lintegral_branch (α := α) hv he (fun t => by simp only [succ_add_one, gp_add_one])]
  congr 1
  · congr 1; field_simp
  · refine Finset.sum_congr rfl fun n _ => setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [gp_br hv he n hx]

/-- **Joins.** Present displacement and the length `b` are independent on every branch. -/
theorem pairSum_join (hv : Function.Injective v) (b : ℝ) (φ : ℝ → ℝ≥0∞) :
    pairSum (fun i j t => chi (Succ v α i j (jt v α b i j t)) * φ (gp v α i j t))
      = ENNReal.ofReal k * (dens v α b * ∫⁻ x in Ico (0 : ℝ) k, φ x) := by
  rw [dens, Finset.sum_mul, Finset.mul_sum, pairSum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.1 = e.2
  · rw [chi_false (not_not.2 he)]; simp
  have hk := card_pos_of e.1
  rw [chi_true (show e.1 ≠ e.2 from he), one_mul, one_mul, ← mul_assoc, ← mul_assoc,
    ← ofReal_mul hk.le,
    lintegral_branch (α := α) hv he (fun t => by simp only [jt_add_one, succ_add_one, gp_add_one]),
    mul_assoc, Finset.sum_mul]
  congr 1
  · congr 1; field_simp
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [← lintegral_const_mul' _ _ (ne_top_of_le_ne_top one_ne_top (chi_le_one _))]
    refine setLIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    simp only [gp_br hv he n hx, jt_br hv he n hx]

/-- The displacement of two different runners is uniformly distributed on `[0, k)`. -/
theorem lintegral_gp (hv : Function.Injective v) (h : i ≠ j) (φ : ℝ → ℝ≥0∞) :
    ∫⁻ t in I01, φ (gp v α i j t) = ENNReal.ofReal (1 / k) * ∫⁻ x in Ico (0 : ℝ) k, φ x := by
  have hk := card_pos_of i
  unfold gp
  rw [lintegral_disp hv h (Φ := fun x => φ (k * x)), lintegral_scale i.pos]
  simp only [mul_div_cancel₀ _ hk.ne']

/-- The proportion of the times at which a displacement lies in an interval. -/
theorem volume_gp_mem_le (hv : Function.Injective v) (h : i ≠ j) (a b : ℝ) :
    volume.restrict I01 {t | gp v α i j t ∈ Icc a b} ≤ ENNReal.ofReal ((b - a) / k) := by
  have hk := card_pos_of i
  have hm : MeasurableSet {t | gp v α i j t ∈ Icc a b} := measurable_gp i j measurableSet_Icc
  rw [← lintegral_indicator_one hm]
  have e : ∀ t, ({t | gp v α i j t ∈ Icc a b}.indicator 1 t : ℝ≥0∞)
      = (Icc a b).indicator 1 (gp v α i j t) := fun t => rfl
  simp only [e]
  rw [lintegral_gp hv h]
  calc _ ≤ ENNReal.ofReal (1 / k) * ENNReal.ofReal (b - a) := by
        gcongr
        refine (setLIntegral_le_lintegral _ _).trans ?_
        rw [lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
    _ = _ := by rw [← ofReal_mul (by positivity)]; congr 1; ring

end Paper2
