module

public import Paper3RiffordArrival.Hits
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# A fast runner is nearly independent of much slower ones

Step 2 of the proof of Theorem 1.5. The manuscript cuts the density into layers and counts the
components of each layer. Here the count is replaced by a bound for the total rise of the density:
`Rise f V` says that some increasing function with values in `[0, V]` dominates every rise of `f`.
Setting `f` to `0` on an interval increases `V` by at most the mean of `f` over that interval
(`Rise.remove`), and a periodic family of intervals occupies its share of `f` up to one interval length
times `V` (`Rise.setIntegral_hits_le`). Together these give Lemma 4.2.
-/

@[expose] public section
noncomputable section

namespace Paper3

open MeasureTheory Set

/-- A nonnegative integrable function on `[0, 1]`, extended by `0`, whose total rise is at most `V`. -/
structure Rise (f : ℝ → ℝ) (V : ℝ) : Prop where
  nonneg : ∀ t, 0 ≤ f t
  integrable : Integrable f
  zero_left : ∀ t ≤ 0, f t = 0
  zero_right : ∀ t, 1 ≤ t → f t = 0
  dominated : ∃ M : ℝ → ℝ, Monotone M ∧ (Monotone fun t => M t - f t) ∧ ∀ t, 0 ≤ M t ∧ M t ≤ V

theorem Rise.mono {f : ℝ → ℝ} {V V' : ℝ} (h : Rise f V) (hV : V ≤ V') : Rise f V' :=
  ⟨h.nonneg, h.integrable, h.zero_left, h.zero_right, by
    obtain ⟨M, h1, h2, h3⟩ := h.dominated
    exact ⟨M, h1, h2, fun t => ⟨(h3 t).1, (h3 t).2.trans hV⟩⟩⟩

private theorem hasDerivAt_phi_poly (u : ℝ) : HasDerivAt (fun u : ℝ => 60 * u ^ 2 * (1 - u) ^ 3)
    (60 * u * (1 - u) ^ 2 * (2 - 5 * u)) u := by
  have h := ((hasDerivAt_pow 2 u).const_mul 60).mul
    (((hasDerivAt_id u).const_sub 1).pow 3)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, id, Nat.cast_ofNat]
  ring

theorem monotoneOn_phi : MonotoneOn phi (Iic (2 / 5)) := by
  have h : MonotoneOn phi (Icc 0 (2 / 5)) := by
    have h1 : MonotoneOn (fun u : ℝ => 60 * u ^ 2 * (1 - u) ^ 3) (Icc 0 (2 / 5)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by fun_prop) (by fun_prop) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_phi_poly u).deriv]
      have := hu.1.le
      have : 0 ≤ 2 - 5 * u := by linarith [hu.2]
      positivity
    refine h1.congr fun u hu => ?_
    rw [phi_eq hu.1 (by linarith [hu.2])]
  intro s hs t ht hst
  rcases le_total s 0 with h0 | h0
  · rw [phi_of_nonpos h0]; exact phi_nonneg t
  · exact h ⟨h0, hs⟩ ⟨h0.trans hst, ht⟩ hst

theorem antitoneOn_phi : AntitoneOn phi (Ici (2 / 5)) := by
  have h : AntitoneOn phi (Icc (2 / 5) 1) := by
    have h1 : AntitoneOn (fun u : ℝ => 60 * u ^ 2 * (1 - u) ^ 3) (Icc (2 / 5) 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (by fun_prop) (by fun_prop) fun u hu => ?_
      rw [interior_Icc] at hu
      rw [(hasDerivAt_phi_poly u).deriv]
      have h2 : 0 ≤ u := by linarith [hu.1]
      have h3 : 2 - 5 * u ≤ 0 := by linarith [hu.1]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    refine h1.congr fun u hu => ?_
    rw [phi_eq (by linarith [hu.1]) hu.2]
  intro s hs t ht hst
  rcases le_total 1 t with h0 | h0
  · rw [phi_of_one_le h0]; exact phi_nonneg s
  · exact h ⟨hs, hst.trans h0⟩ ⟨ht, h0⟩ hst

/-- The maximum in (4.1): `max φ = φ(2 / 5) = 1296 / 625`. -/
theorem isGreatest_phi : IsGreatest (range phi) (1296 / 625) := by
  have h : phi (2 / 5) = 1296 / 625 := by rw [phi_eq (by norm_num) (by norm_num)]; norm_num
  refine ⟨⟨_, h⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [← h]
  rcases le_total t (2 / 5) with h' | h'
  · exact monotoneOn_phi h' self_mem_Iic h'
  · exact antitoneOn_phi self_mem_Ici h' h'

/-- The total rise of `φ` is its maximum, because `φ` increases up to `2 / 5` and then decreases. -/
theorem rise_phi : Rise phi (21 / 10) := by
  refine ⟨phi_nonneg, integrable_phi, fun t => phi_of_nonpos, fun t => phi_of_one_le,
    fun t => phi (min t (2 / 5)), ?_, ?_, fun t => ⟨phi_nonneg _, ?_⟩⟩
  · exact fun s t hst => monotoneOn_phi (min_le_right _ _) (min_le_right _ _) (min_le_min_right _ hst)
  · intro s t hst
    dsimp only
    rcases le_total s (2 / 5) with h | h
    · rw [min_eq_left h, sub_self]
      rcases le_total t (2 / 5) with h' | h'
      · rw [min_eq_left h', sub_self]
      · rw [min_eq_right h', sub_nonneg]
        exact antitoneOn_phi self_mem_Ici h' h'
    · rw [min_eq_right h, min_eq_right (h.trans hst)]
      exact sub_le_sub_left (antitoneOn_phi h (h.trans hst) hst) _
  · refine (monotoneOn_phi (min_le_right _ _) self_mem_Iic (min_le_right _ _)).trans ?_
    rw [phi_eq (by norm_num) (by norm_num)]
    norm_num

/-- Setting `f` to `0` on an initial interval does not increase the bound. -/
theorem Rise.initial {f : ℝ → ℝ} {V : ℝ} (h : Rise f V) (c : ℝ) : Rise ((Ici c).indicator f) V := by
  obtain ⟨M, h1, h2, h3⟩ := h.dominated
  have h4 : ∀ t, 0 ≤ M t - f t := fun t => by
    have h5 := h2 (min_le_left t 0)
    dsimp only at h5
    rw [h.zero_left _ (min_le_right t 0), sub_zero] at h5
    exact (h3 _).1.trans h5
  have h0 : ∀ t, 0 ≤ (Ici c).indicator M t := fun t => indicator_nonneg (fun t _ => (h3 t).1) t
  refine ⟨indicator_nonneg fun t _ => h.nonneg t, h.integrable.indicator measurableSet_Ici,
    fun t ht => ?_, fun t ht => ?_, (Ici c).indicator M, ?_, ?_, fun t => ⟨h0 t, ?_⟩⟩
  · rw [indicator_apply_eq_zero]; exact fun _ => h.zero_left t ht
  · rw [indicator_apply_eq_zero]; exact fun _ => h.zero_right t ht
  · intro s t hst
    by_cases hs : s ∈ Ici c
    · rw [indicator_of_mem hs, indicator_of_mem (mem_Ici.mpr (hs.trans hst))]
      exact h1 hst
    · rw [indicator_of_notMem hs]
      exact h0 t
  · intro s t hst
    dsimp only
    by_cases hs : s ∈ Ici c
    · have ht : t ∈ Ici c := mem_Ici.mpr (hs.trans hst)
      simp only [indicator_of_mem hs, indicator_of_mem ht]
      exact h2 hst
    · simp only [indicator_of_notMem hs, sub_zero]
      by_cases ht : t ∈ Ici c
      · simp only [indicator_of_mem ht]
        exact h4 t
      · simp only [indicator_of_notMem ht, sub_zero, le_refl]
  · exact indicator_apply_le' (fun _ => (h3 t).2) fun _ => (h3 t).1.trans (h3 t).2

/-- Setting `f` to `0` on an interval increases the bound by at most the mean over the interval. In the
manuscript, a layer gains a component only if the whole interval is removed from it. -/
theorem Rise.remove {f : ℝ → ℝ} {V p q : ℝ} (h : Rise f V) (hpq : p < q) :
    Rise ((Ioo p q)ᶜ.indicator f) (V + (∫ t in Ioo p q, f t) / (q - p)) := by
  obtain ⟨M, h1, h2, h3⟩ := h.dominated
  have hvol : volume (Ioo p q) ≠ 0 := by
    rw [Real.volume_Ioo]
    simpa using hpq
  obtain ⟨z, hz, hz'⟩ := exists_le_setAverage hvol (by simp) (h.integrable.integrableOn (s := Ioo p q))
  have hz'' : f z ≤ (∫ t in Ioo p q, f t) / (q - p) := by
    refine hz'.trans_eq ?_
    rw [setAverage_eq, smul_eq_mul, Real.volume_real_Ioo_of_le hpq.le]
    ring
  have hfz := h.nonneg z
  refine Rise.mono (V := V + f z) ?_ (by linarith)
  refine ⟨indicator_nonneg fun t _ => h.nonneg t, h.integrable.indicator measurableSet_Ioo.compl,
    fun t ht => ?_, fun t ht => ?_,
    fun t => if t ≤ p then M t else if t < q then M p else M t + f z, ?_, ?_, fun t => ?_⟩
  · rw [indicator_apply_eq_zero]; exact fun _ => h.zero_left t ht
  · rw [indicator_apply_eq_zero]; exact fun _ => h.zero_right t ht
  · intro s t hst
    dsimp only
    have := h1 hst
    split_ifs with a b c d e f'
    · exact this
    · exact h1 a
    · linarith
    · linarith
    · exact le_rfl
    · linarith [h1 (show p ≤ t by linarith)]
    · linarith
    · linarith
    · linarith
  · intro s t hst
    have h4 := h2 hst
    dsimp only at h4 ⊢
    have hin : ∀ x, ¬ x ≤ p → x < q → (Ioo p q)ᶜ.indicator f x = 0 := fun x hx hx' =>
      indicator_of_notMem (fun h : x ∈ (Ioo p q)ᶜ => h ⟨not_le.mp hx, hx'⟩) f
    have hle : ∀ x, x ≤ p → (Ioo p q)ᶜ.indicator f x = f x := fun x hx =>
      indicator_of_mem (fun h => absurd h.1 (not_lt.mpr hx)) f
    have hge : ∀ x, ¬ x < q → (Ioo p q)ᶜ.indicator f x = f x := fun x hx =>
      indicator_of_mem (fun h => hx h.2) f
    split_ifs with a b c d e f'
    · rw [hle s a, hle t b]; exact h4
    · rw [hle s a, hin t b c]; linarith [h1 a, h.nonneg s]
    · rw [hle s a, hge t c]; linarith
    · linarith
    · rw [hin s a d, hin t e f']
    · rw [hin s a d, hge t f']
      have h5 := h2 (show z ≤ t by linarith [hz.2])
      dsimp only at h5
      linarith [h1 hz.1.le]
    · linarith
    · linarith
    · rw [hge s d, hge t (by linarith)]; linarith
  · dsimp only
    have h4 := h3 t
    have h5 := h3 p
    split_ifs <;> constructor <;> linarith

/-- Setting `f` to `0` on all returns of a runner of speed `y`. -/
theorem Rise.removeHits {f : ℝ → ℝ} {V δ y : ℝ} (h : Rise f V) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hy : 0 < y) :
    Rise ((hits δ y)ᶜ.indicator f) (V + y / (2 * δ) * ∫ t in hits δ y, f t) := by
  have key : ∀ N : ℕ, Rise ((⋃ j ∈ Finset.range N, hit δ y j)ᶜ.indicator f)
      (V + y / (2 * δ) * ∑ j ∈ Finset.range N, ∫ t in hit δ y j, f t) := by
    intro N
    induction N with
    | zero => simpa using h
    | succ N ih =>
      have hlt : (N + 1 - δ) / y < (N + 1 + δ) / y := by gcongr; linarith
      have h1 := ih.remove hlt
      rw [← hit] at h1
      have h2 : ∫ t in hit δ y N, (⋃ j ∈ Finset.range N, hit δ y j)ᶜ.indicator f t =
          ∫ t in hit δ y N, f t := by
        refine setIntegral_congr_fun (isOpen_hit δ y N).measurableSet fun t ht => ?_
        refine indicator_of_mem (fun h' => ?_) f
        obtain ⟨j, hj, h''⟩ := mem_iUnion₂.mp h'
        exact Set.disjoint_left.mp (disjoint_hit hδ' hy (Finset.mem_range.mp hj).ne) h'' ht
      rw [h2, indicator_indicator, ← compl_union, union_comm] at h1
      have h3 : (⋃ j ∈ Finset.range (N + 1), hit δ y j) =
          (⋃ j ∈ Finset.range N, hit δ y j) ∪ hit δ y N := by
        rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
      rw [h3, Finset.sum_range_succ]
      convert h1 using 1
      have : (N + 1 + δ) / y - (N + 1 - δ) / y = 2 * δ / y := by ring
      rw [this]
      field_simp
      ring
  obtain ⟨N, hN⟩ := exists_nat_ge (y + δ)
  have hN' : ∀ u, (N + 1 - δ) / y ≤ u → f u = 0 := fun u hu =>
    h.zero_right u (le_trans ((one_le_div hy).mpr (by linarith)) hu)
  have h1 := key N
  rw [← setIntegral_hits_eq_sum hδ' hy h.integrable hN'] at h1
  convert h1 using 1
  funext t
  by_cases ht : t ∈ hits δ y
  · rw [indicator_of_notMem (not_not.mpr ht)]
    by_cases ht' : t ∈ ⋃ j ∈ Finset.range N, hit δ y j
    · rw [indicator_of_notMem (not_not.mpr ht')]
    · rw [indicator_of_mem ht']
      rw [hits_eq_iUnion hy, mem_iUnion] at ht
      obtain ⟨j, hj⟩ := ht
      refine (hN' t (le_trans ?_ hj.1.le)).symm
      have : N ≤ j := by
        by_contra! hlt
        exact ht' (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hlt, hj⟩)
      have : (N : ℝ) ≤ j := by exact_mod_cast this
      gcongr
  · rw [indicator_of_mem ht, indicator_of_mem]
    intro ht'
    rw [hits_eq_iUnion hy] at ht
    exact ht (iUnion₂_subset (fun j _ => subset_iUnion _ j) ht')

/-- One period of the train: the visit `(m, e)` occupies a share `2 δ` of `(s, e)`. -/
theorem period_le {f M : ℝ → ℝ} {δ y s m e : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) (hy : 0 < y)
    (hf : Integrable f) (hM : Monotone M) (hMf : Monotone fun t => M t - f t)
    (hsm : m - s = (1 - 2 * δ) / y) (hme : e - m = 2 * δ / y) :
    ∫ t in m..e, f t ≤ 2 * δ * (∫ t in s..e, f t) + 2 * δ / y * (M e - M s) := by
  have h1 : 0 < m - s := by rw [hsm]; exact div_pos (by linarith) hy
  have h2 : 0 < e - m := by rw [hme]; positivity
  have hfi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable
  have h3 : ∀ t ∈ Icc m e, (m - s) * f t ≤ (∫ u in s..m, f u) + (m - s) * (M e - M s) := by
    intro t ht
    have h4 := intervalIntegral.integral_mono_on (by linarith : s ≤ m)
      (intervalIntegrable_const (c := f t - (M e - M s))) (hfi s m) fun u hu => ?_
    · rw [intervalIntegral.integral_const, smul_eq_mul] at h4
      linarith
    · have h5 := hMf (hu.2.trans ht.1)
      dsimp only at h5
      linarith [hM ht.2, hM hu.1]
  have h4 := intervalIntegral.integral_mono_on (by linarith : m ≤ e)
    ((hfi m e).const_mul (m - s)) intervalIntegrable_const h3
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, hsm,
    hme] at h4
  rw [← intervalIntegral.integral_add_adjacent_intervals (hfi s m) (hfi m e)]
  have h5 : 0 ≤ M e - M s := sub_nonneg.mpr (hM (by linarith))
  generalize ∫ t in m..e, f t = I at *
  generalize ∫ t in s..m, f t = I' at *
  have h6 : (1 - 2 * δ) * I ≤ 2 * δ * I' + 2 * δ * (1 - 2 * δ) / y * (M e - M s) := by
    have := mul_le_mul_of_nonneg_left h4 hy.le
    field_simp at this ⊢
    linarith
  have h7 : 2 * δ * (1 - 2 * δ) / y * (M e - M s) ≤ 2 * δ / y * (M e - M s) := by
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ hy.le) h5
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  linarith

/-- A periodic family of intervals occupies at most its share of `f`, up to one interval length times
the total rise. -/
theorem Rise.setIntegral_hits_le {f : ℝ → ℝ} {V δ y : ℝ} (h : Rise f V) (hδ : 0 < δ)
    (hδ' : δ < 1 / 2) (hy : 0 < y) :
    ∫ t in hits δ y, f t ≤ 2 * δ * (∫ t, f t) + 2 * δ / y * V := by
  obtain ⟨M, h1, h2, h3⟩ := h.dominated
  obtain ⟨N, hN⟩ := exists_nat_ge (y + δ)
  have hN' : ∀ u, (N + 1 - δ) / y ≤ u → f u = 0 := fun u hu =>
    h.zero_right u (le_trans ((one_le_div hy).mpr (by linarith)) hu)
  rw [setIntegral_hits_eq_sum hδ'.le hy h.integrable hN']
  have h4 : ∀ j ∈ Finset.range N, ∫ t in hit δ y j, f t ≤
      2 * δ * (∫ t in ((j : ℕ) + δ) / y..((j + 1 : ℕ) + δ) / y, f t) +
        2 * δ / y * (M (((j + 1 : ℕ) + δ) / y) - M (((j : ℕ) + δ) / y)) := fun j _ => by
    rw [setIntegral_hit hδ.le hy]
    push_cast
    exact period_le hδ hδ' hy h.integrable h1 h2 (by ring) (by ring)
  refine (Finset.sum_le_sum h4).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    intervalIntegral.sum_integral_adjacent_intervals (a := fun j : ℕ => ((j : ℕ) + δ) / y)
      (fun j _ => h.integrable.intervalIntegrable),
    Finset.sum_range_sub (fun j : ℕ => M (((j : ℕ) + δ) / y))]
  have h5 : ∫ t in ((0 : ℕ) + δ) / y..((N : ℕ) + δ) / y, f t ≤ ∫ t, f t := by
    rw [intervalIntegral.integral_of_le (by gcongr; exact Nat.zero_le N)]
    exact setIntegral_le_integral h.integrable (ae_of_all _ h.nonneg)
  have h6 : M (((N : ℕ) + δ) / y) - M (((0 : ℕ) + δ) / y) ≤ V := by
    linarith [(h3 (((N : ℕ) + δ) / y)).2, (h3 (((0 : ℕ) + δ) / y)).1]
  gcongr

end Paper3
