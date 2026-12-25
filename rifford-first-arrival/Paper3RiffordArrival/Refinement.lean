module

public import Paper3RiffordArrival.Hits
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Successive refinement

This file contains the parts of the proof of Theorem 4.8 that do not depend on the speeds: Lemma 4.7,
bounds for the time that a runner with an arbitrary starting position spends near the origin, and the
removal of cells in stages. At stage `j` an interval is divided into `N Q ^ j` equal cells, and every
surviving cell that meets the set `bad j` is removed. If the mass removed at stage `j + 2` is at most
`p (j + 2)` times the mass that survives stage `j`, and any four consecutive `p j` have sum less than
`1`, then some mass survives every stage.
-/

public section
noncomputable section

namespace Paper3

open MeasureTheory Set

/-! ### Lemma 4.7 -/

/-- **Lemma 4.7.** Stage `j` removes the fraction `a j` of the mass that is left, and
`p j ≥ a j (1 - a (j - 1))`. If all mass is removed at some stage `J`, then four consecutive `p j` have
sum at least `1`. -/
theorem four_budget {a p : ℤ → ℝ} (ha : ∀ j, 0 ≤ a j) (ha' : ∀ j, a j ≤ 1) (h0 : ∀ j < 0, a j = 0)
    (hp : ∀ j, a j * (1 - a (j - 1)) ≤ p j) {J : ℤ} (hJ : a J = 1) :
    ∃ i, 1 ≤ p i + p (i + 1) + p (i + 2) + p (i + 3) := by
  obtain ⟨i, hi, hmin⟩ := Int.exists_least_of_bdd (P := fun i => 1 ≤ a i + a (i + 2))
    ⟨-2, fun i hi => by
      by_contra! h
      rw [h0 i (by omega), h0 (i + 2) (by omega)] at hi
      norm_num at hi⟩
    ⟨J - 2, by rw [sub_add_cancel, hJ]; linarith [ha (J - 2)]⟩
  have h1 : a (i - 2) + a i < 1 := by
    by_contra! h
    have := hmin (i - 2) (by rwa [sub_add_cancel])
    omega
  have p1 := hp (i - 1)
  have p2 := hp i
  have p3 := hp (i + 1)
  have p4 := hp (i + 2)
  rw [show i - 1 - 1 = i - 2 by ring] at p1
  rw [show i + 1 - 1 = i by ring] at p3
  rw [show i + 2 - 1 = i + 1 by ring] at p4
  refine ⟨i - 1, ?_⟩
  rw [show i - 1 + 1 = i by ring, show i - 1 + 2 = i + 1 by ring, show i - 1 + 3 = i + 2 by ring]
  have h2 := mul_nonneg (ha (i - 1)) (sub_nonneg.mpr h1.le)
  have h3 := mul_nonneg (sub_nonneg.mpr (ha' (i + 1))) (sub_nonneg.mpr hi)
  linarith

/-- Lemma 4.7 for the masses: `μ 0` is the initial mass and `μ (j + 1)` the mass left after stage
`j`. -/
theorem mass_pos {μ p : ℕ → ℝ} (h0 : 0 < μ 0) (hμ : ∀ j, 0 ≤ μ j) (hmono : ∀ j, μ (j + 1) ≤ μ j)
    (hp : ∀ j, 0 ≤ p j) (hp0 : μ 0 - μ 1 ≤ p 0 * μ 0)
    (hp1 : ∀ j, μ (j + 1) - μ (j + 2) ≤ p (j + 1) * μ j)
    (hsum : ∀ j, p j + p (j + 1) + p (j + 2) + p (j + 3) < 1) (j : ℕ) : 0 < μ j := by
  by_contra! hj
  -- the first stage that removes everything
  classical
  have hex : ∃ j, μ j = 0 := ⟨j, le_antisymm hj (hμ j)⟩
  obtain ⟨J, hJ⟩ : ∃ J, Nat.find hex = J + 1 := Nat.exists_eq_add_one_of_ne_zero fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    exact h0.ne' this
  have hJ1 : μ (J + 1) = 0 := hJ ▸ Nat.find_spec hex
  have hJ2 : μ J ≠ 0 := Nat.find_min hex (by omega)
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j => (μ j - μ (j + 1)) / μ j := ⟨_, rfl⟩
  have ha0 : ∀ j, 0 ≤ a j := fun j => by
    rw [ha]
    exact div_nonneg (sub_nonneg.mpr (hmono j)) (hμ j)
  have ha1 : ∀ j, a j ≤ 1 := fun j => by
    rw [ha]
    exact div_le_one_of_le₀ (by linarith [hμ (j + 1)]) (hμ j)
  have haJ : a J = 1 := by
    rw [ha]
    simp only [hJ1, sub_zero]
    exact div_self hJ2
  have hap0 : a 0 ≤ p 0 := by
    rw [ha]
    exact (div_le_iff₀ h0).mpr hp0
  have hap1 : ∀ j, a (j + 1) * (1 - a j) ≤ p (j + 1) := by
    intro j
    rcases (hμ (j + 1)).eq_or_lt with h | h
    · have : a (j + 1) = 0 := by
        rw [ha]
        simp only [← h, div_zero]
      rw [this, zero_mul]
      exact hp _
    · have h1 : 0 < μ j := h.trans_le (hmono j)
      have : a (j + 1) * (1 - a j) = (μ (j + 1) - μ (j + 2)) / μ j := by
        rw [ha]
        field_simp
        ring
      rw [this, div_le_iff₀ h1]
      exact hp1 j
  -- extend by zero to negative stages
  obtain ⟨i, hi⟩ := four_budget (a := fun j => if 0 ≤ j then a j.toNat else 0)
    (p := fun j => if 0 ≤ j then p j.toNat else 0) (J := J)
    (fun j => by split_ifs; exacts [ha0 _, le_rfl])
    (fun j => by split_ifs; exacts [ha1 _, zero_le_one])
    (fun j hj => ite_eq_right (not_le.mpr hj))
    (fun j => by
      rcases lt_trichotomy j 0 with h | rfl | h
      · simp [not_le.mpr h]
      · simpa using hap0
      · obtain ⟨n, rfl⟩ : ∃ n : ℕ, j = n + 1 := ⟨(j - 1).toNat, by omega⟩
        have h1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
        have h2 : (0 : ℤ) ≤ n + 1 := by omega
        simpa [h1, h2] using hap1 n)
    (by simpa using haJ)
  have h3 := hsum 0
  simp only [zero_add] at h3
  have p0 := hp 0
  have p1 := hp 1
  have p2 := hp 2
  have p3 := hp 3
  rcases le_or_gt 0 i with h | h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e1 : ((n : ℤ) + 1).toNat = n + 1 := by omega
    have e2 : ((n : ℤ) + 2).toNat = n + 2 := by omega
    have e3 : ((n : ℤ) + 3).toNat = n + 3 := by omega
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_left (by omega), e1, e2, e3, Int.toNat_natCast] at hi
    linarith [hsum n]
  · rcases lt_or_ge i (-3) with h' | h'
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)] at hi
      norm_num at hi
    · interval_cases i <;> norm_num at hi <;> linarith

/-! ### The time near the origin -/

/-- The times at which a runner of speed `v` that starts at `β` is within `e` of the origin. -/
@[expose] def near (e v β : ℝ) : Set ℝ := {t | ‖((v * t + β : ℝ) : UnitAddCircle)‖ < e}

theorem isOpen_near (e v β : ℝ) : IsOpen (near e v β) :=
  isOpen_lt (continuous_norm.comp ((AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)))
    continuous_const

private theorem volume_unit_near {e : ℝ} (c : ℝ) :
    volume (Ico c (c + 1) ∩ {x : ℝ | ‖(x : UnitAddCircle)‖ < e}) ≤ ENNReal.ofReal (2 * e) := by
  have h1 : MeasurableSet {x : UnitAddCircle | ‖x‖ < e} :=
    (isOpen_lt continuous_norm continuous_const).measurableSet
  have h2 := (UnitAddCircle.measurePreserving_mk c).measure_preimage h1.nullMeasurableSet
  rw [Measure.restrict_apply' measurableSet_Ioc] at h2
  calc volume (Ico c (c + 1) ∩ {x : ℝ | ‖(x : UnitAddCircle)‖ < e})
      = volume (Ioc c (c + 1) ∩ {x : ℝ | ‖(x : UnitAddCircle)‖ < e}) :=
        measure_congr (Ico_ae_eq_Ioc.inter .rfl)
    _ = volume {x : UnitAddCircle | ‖x‖ < e} := by rw [inter_comm]; exact h2
    _ ≤ volume (Metric.closedBall (0 : UnitAddCircle) e) := measure_mono fun x hx => by
        rw [mem_closedBall_zero_iff]
        exact le_of_lt hx
    _ ≤ _ := by
        rw [AddCircle.volume_closedBall]
        exact ENNReal.ofReal_le_ofReal (min_le_right _ _)

private theorem volume_period_near {e v : ℝ} (hv : 0 < v) (β c : ℝ) :
    volume (Ico c (c + 1 / v) ∩ near e v β) ≤ ENNReal.ofReal (2 * e / v) := by
  have h1 : Ico c (c + 1 / v) ∩ near e v β = (fun t => v * t) ⁻¹' ((fun x => x + β) ⁻¹'
      (Ico (v * c + β) (v * c + β + 1) ∩ {x : ℝ | ‖(x : UnitAddCircle)‖ < e})) := by
    ext t
    simp only [near, mem_inter_iff, mem_Ico, mem_ofPred_eq, mem_preimage]
    have e1 : v * (c + 1 / v) = v * c + 1 := by field_simp
    refine and_congr_left fun _ => and_congr ?_ ?_
    · rw [add_le_add_iff_right, mul_le_mul_iff_right₀ hv]
    · rw [← mul_lt_mul_iff_right₀ hv, e1]
      constructor <;> intro h <;> linarith
  rw [h1, Real.volume_preimage_mul_left hv.ne', measure_preimage_add_right,
    abs_of_pos (inv_pos.mpr hv), div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.mpr hv).le]
  gcongr
  exact volume_unit_near _

/-- On an interval of length `L` a runner with any starting position is within `e` of the origin for a
time of at most `2 e (L + 1 / v)`. -/
theorem volume_near_le {e v L : ℝ} (he : 0 ≤ e) (hv : 0 < v) (hL : 0 ≤ L) (β c : ℝ) :
    volume (Ico c (c + L) ∩ near e v β) ≤ ENNReal.ofReal (2 * e * (L + 1 / v)) := by
  have hcov : Ico c (c + L) ∩ near e v β ⊆ ⋃ n ∈ Finset.range ⌈L * v⌉₊,
      Ico (c + n / v) (c + n / v + 1 / v) ∩ near e v β := by
    rintro t ⟨⟨h1, h2⟩, h3⟩
    have h4 : 0 ≤ (t - c) * v := mul_nonneg (by linarith) hv.le
    refine mem_iUnion₂.mpr ⟨⌊(t - c) * v⌋₊, Finset.mem_range.mpr ?_, ⟨?_, ?_⟩, h3⟩
    · rw [Nat.floor_lt h4]
      exact lt_of_lt_of_le (by gcongr; linarith) (Nat.le_ceil _)
    · linarith [(div_le_iff₀ hv).mpr (Nat.floor_le h4)]
    · have := div_lt_div_of_pos_right (Nat.lt_floor_add_one ((t - c) * v)) hv
      rw [mul_div_cancel_right₀ _ hv.ne', add_div] at this
      linarith
  refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun n _ => volume_period_near hv β _).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := (Nat.ceil_lt_add_one (show 0 ≤ L * v by positivity)).le
  calc (⌈L * v⌉₊ : ℝ) * (2 * e / v) ≤ (L * v + 1) * (2 * e / v) := by gcongr
    _ = _ := by field_simp

/-- In `[0, b)` the returns of a runner with start `0`, not counting the initial departure, take a time
of at most `2 e b`. -/
theorem volume_hits_le {e v b : ℝ} (he : 0 ≤ e) (he' : e ≤ 1 / 2) (hv : 0 < v) (hb : 0 ≤ b) :
    volume (Ico 0 b ∩ hits e v) ≤ ENNReal.ofReal (2 * e * b) := by
  have hy : 0 ≤ v * b := by positivity
  obtain ⟨n, hn⟩ : ∃ n, n = ⌊v * b + e⌋₊ := ⟨_, rfl⟩
  have hn1 : (n : ℝ) ≤ v * b + e := hn ▸ Nat.floor_le (by positivity)
  have hlt : ∀ t ∈ Ico 0 b, ∀ j : ℕ, t ∈ hit e v j → j + 1 ≤ n := by
    intro t ht j hj
    rw [hn]
    refine Nat.le_floor ?_
    have h1 := hj.1.trans ht.2
    rw [div_lt_iff₀ hv] at h1
    push_cast
    linarith
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · have : Ico 0 b ∩ hits e v = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht => ?_
      rw [hits_eq_iUnion hv] at ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht.2
      have := hlt t ht.1 j hj
      omega
    rw [this, measure_empty]
    exact zero_le
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_add_one_of_ne_zero h0.ne'
    push_cast at hn1
    have hcov : Ico 0 b ∩ hits e v ⊆ (⋃ j ∈ Finset.range m, hit e v j) ∪
        Ioo ((m + 1 - e) / v) (min b ((m + 1 + e) / v)) := by
      intro t ht
      rw [hits_eq_iUnion hv] at ht
      obtain ⟨j, hj⟩ := mem_iUnion.mp ht.2
      rcases (Nat.succ_le_succ_iff.mp (hlt t ht.1 j hj)).lt_or_eq with h | rfl
      · exact Or.inl (mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr h, hj⟩)
      · exact Or.inr ⟨hj.1, lt_min ht.1.2 hj.2⟩
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    have h1 : volume (⋃ j ∈ Finset.range m, hit e v j) ≤ ENNReal.ofReal (m * (2 * e / v)) := by
      refine (measure_biUnion_finset_le _ _).trans ?_
      have h2 : ∀ j ∈ Finset.range m, volume (hit e v j) = ENNReal.ofReal (2 * e / v) := by
        intro j _
        rw [hit, Real.volume_Ioo]
        congr 1
        ring
      rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [Real.volume_Ioo]
    refine (add_le_add_left h1 _).trans ?_
    have h3 : (m + 1 - e) / v ≤ b := by rw [div_le_iff₀ hv]; linarith
    have h4 : (m + 1 - e) / v ≤ (m + 1 + e) / v := by gcongr; linarith
    rw [← ENNReal.ofReal_add (by positivity) (sub_nonneg.mpr (le_min h3 h4))]
    refine ENNReal.ofReal_le_ofReal ?_
    -- in phase units, with `w = v b - (m + 1 - e)`
    refine le_of_mul_le_mul_left ?_ hv
    obtain ⟨w, hw⟩ : ∃ w, w = v * b - (m + 1 - e) := ⟨_, rfl⟩
    have hw0 : 0 ≤ w := by rw [hw]; linarith
    have e1 : v * (m * (2 * e / v) + (min b ((m + 1 + e) / v) - (m + 1 - e) / v)) =
        2 * e * m + min w (2 * e) := by
      rw [mul_add, mul_sub, mul_min_of_nonneg _ _ hv.le, hw,
        show 2 * e = m + 1 + e - (m + 1 - e) by ring, min_sub_sub_right]
      field_simp
    have e2 : v * (2 * e * b) = 2 * e * m + 2 * e * (1 - e + w) := by rw [hw]; ring
    rw [e1, e2, add_le_add_iff_left]
    rcases le_total w (2 * e) with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith

/-! ### Cells -/

/-- A union `G` of cells of length `ℓ` is measurable, and a set that occupies at most the proportion `C`
of every interval of length `ℓ` occupies at most this proportion of `G`. -/
theorem cells {G E : Set ℝ} {a ℓ C : ℝ} {n : ℕ} (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (hG : G ⊆ Ico a (a + n * ℓ))
    (hsat : ∀ s t, ⌊(s - a) / ℓ⌋ = ⌊(t - a) / ℓ⌋ → s ∈ G → t ∈ G)
    (hE : ∀ c, volume (Ico c (c + ℓ) ∩ E) ≤ ENNReal.ofReal (C * ℓ)) :
    MeasurableSet G ∧ volume (G ∩ E) ≤ ENNReal.ofReal C * volume G := by
  classical
  obtain ⟨F, hF⟩ : ∃ F, F = (Finset.range n).filter fun i : ℕ => a + i * ℓ ∈ G := ⟨_, rfl⟩
  have hfloor : ∀ (i : ℕ) (t : ℝ), t ∈ Ico (a + i * ℓ) (a + i * ℓ + ℓ) ↔ ⌊(t - a) / ℓ⌋ = i := by
    intro i t
    rw [Int.floor_eq_iff, le_div_iff₀ hℓ, div_lt_iff₀ hℓ, mem_Ico]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hGF : G = ⋃ i ∈ F, Ico (a + i * ℓ) (a + i * ℓ + ℓ) := by
    ext t
    simp only [mem_iUnion, exists_prop]
    constructor
    · intro ht
      obtain ⟨h1, h2⟩ := hG ht
      have h3 : 0 ≤ (t - a) / ℓ := div_nonneg (by linarith) hℓ.le
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (Int.floor_nonneg.mpr h3)
      have h4 := (hfloor i t).mpr hi
      refine ⟨i, ?_, h4⟩
      rw [hF, Finset.mem_filter, Finset.mem_range]
      constructor
      · have h5 : (i : ℝ) * ℓ < n * ℓ := by linarith [h4.1]
        exact_mod_cast lt_of_mul_lt_mul_right h5 hℓ.le
      · refine hsat t _ ?_ ht
        rw [hi]
        exact ((hfloor i _).mp ⟨le_rfl, by linarith⟩).symm
    · rintro ⟨i, hi, ht⟩
      rw [hF, Finset.mem_filter] at hi
      refine hsat _ t ?_ hi.2
      rw [(hfloor i t).mp ht]
      exact (hfloor i _).mp ⟨le_rfl, by linarith⟩
  have hdisj : (F : Set ℕ).PairwiseDisjoint fun i : ℕ => Ico (a + i * ℓ) (a + i * ℓ + ℓ) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun t hi hj => hij ?_
    have := ((hfloor i t).mp hi).symm.trans ((hfloor j t).mp hj)
    exact_mod_cast this
  constructor
  · rw [hGF]
    exact Finset.measurableSet_biUnion _ fun _ _ => measurableSet_Ico
  · calc volume (G ∩ E) = volume (⋃ i ∈ F, Ico (a + i * ℓ) (a + i * ℓ + ℓ) ∩ E) := by
          conv_lhs => rw [hGF, iUnion₂_inter]
      _ ≤ ∑ i ∈ F, volume (Ico (a + i * ℓ) (a + i * ℓ + ℓ) ∩ E) := measure_biUnion_finset_le _ _
      _ ≤ ∑ i ∈ F, ENNReal.ofReal C * volume (Ico (a + i * ℓ) (a + i * ℓ + ℓ)) := by
          refine Finset.sum_le_sum fun i _ => (hE _).trans (le_of_eq ?_)
          rw [Real.volume_Ico, add_sub_cancel_left, ENNReal.ofReal_mul hC]
      _ = ENNReal.ofReal C * volume G := by
          rw [← Finset.mul_sum, ← measure_biUnion_finset hdisj fun _ _ => measurableSet_Ico, ← hGF]

/-- What is left of `[a, b)` after stage `j`: stage `j + 1` removes the cells of level `j + 1` that
meet `bad j`. The cells of level `j` have length `ℓ j`. -/
private def surv (a b : ℝ) (ℓ : ℕ → ℝ) (bad : ℕ → Set ℝ) : ℕ → Set ℝ
  | 0 => Ico a b
  | j + 1 => {t ∈ surv a b ℓ bad j |
      ∀ s, ⌊(s - a) / ℓ (j + 1)⌋ = ⌊(t - a) / ℓ (j + 1)⌋ → s ∉ bad j}

/-- **Successive refinement.** Level `j` consists of `N Q ^ j` equal cells of `[a, b)`. If one stage
removes only times in the sets `E₁` (stage `1`) and `E j` (stage `j + 2`), and these sets have the
stated measures, then there is a time in `[a, b)` outside `bad 0, …, bad (J - 1)`. -/
theorem exists_survivor {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {N Q : ℕ} (hN : 0 < N) (hQ : 0 < Q)
    {bad E : ℕ → Set ℝ} {E₁ : Set ℝ} {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j) (hp0 : a ≤ p 0 * b)
    (hbad1 : ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, |s - t| ≤ (b - a) / (N * Q ^ 1) → s ∈ bad 0 → t ∈ E₁)
    (hbad2 : ∀ j, ∀ s ∈ Ico a b, ∀ t ∈ Ico a b, |s - t| ≤ (b - a) / (N * Q ^ (j + 2)) →
      s ∈ bad (j + 1) → t ∈ E j)
    (hE₁ : volume (Ico 0 b ∩ E₁) ≤ ENNReal.ofReal (p 1 * b))
    (hE : ∀ j c, volume (Ico c (c + (b - a) / (N * Q ^ j)) ∩ E j) ≤
      ENNReal.ofReal (p (j + 2) * ((b - a) / (N * Q ^ j))))
    (hsum : ∀ j, p j + p (j + 1) + p (j + 2) + p (j + 3) < 1) (J : ℕ) :
    ∃ t ∈ Ico a b, ∀ j < J, t ∉ bad j := by
  have hb : 0 < b := ha.trans_lt hab
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hba : 0 < b - a := by linarith
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℕ → ℝ, ℓ = fun j => (b - a) / (N * Q ^ j) := ⟨_, rfl⟩
  have hℓ0 : ∀ j, 0 < ℓ j := fun j => by rw [hℓ]; positivity
  have hℓn : ∀ j, a + ((N * Q ^ j : ℕ) : ℝ) * ℓ j = b := fun j => by
    rw [hℓ]; push_cast; field_simp; ring
  -- a cell of level `j + 1` lies in a cell of level `j`
  have hrefine : ∀ j s t, ⌊(s - a) / ℓ (j + 1)⌋ = ⌊(t - a) / ℓ (j + 1)⌋ →
      ⌊(s - a) / ℓ j⌋ = ⌊(t - a) / ℓ j⌋ := by
    intro j s t h
    have e : ∀ x, (x - a) / ℓ j = (x - a) / ℓ (j + 1) / Q := fun x => by
      rw [hℓ]; field_simp; ring
    rw [e, e, Int.floor_div_natCast, Int.floor_div_natCast, h]
  have hsub : ∀ j, surv a b ℓ bad (j + 1) ⊆ surv a b ℓ bad j := fun j t ht => ht.1
  have hsubI : ∀ j, surv a b ℓ bad j ⊆ Ico a b := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ j ih => exact (hsub j).trans ih
  -- the survivors are unions of cells
  have hsatI : ∀ j s t, ⌊(s - a) / ℓ j⌋ = ⌊(t - a) / ℓ j⌋ → s ∈ Ico a b → t ∈ Ico a b := by
    intro j s t h hs
    have h1 : 0 ≤ ⌊(s - a) / ℓ j⌋ := Int.floor_nonneg.mpr (div_nonneg (by linarith [hs.1]) (hℓ0 j).le)
    have h2 : ⌊(s - a) / ℓ j⌋ < ((N * Q ^ j : ℕ) : ℤ) := by
      rw [Int.floor_lt, div_lt_iff₀ (hℓ0 j)]
      have := hℓn j
      push_cast at this ⊢
      linarith [hs.2]
    rw [h] at h1 h2
    rw [Int.floor_lt, div_lt_iff₀ (hℓ0 j)] at h2
    have h1 := Int.floor_nonneg.mp h1
    rw [le_div_iff₀ (hℓ0 j), zero_mul] at h1
    have := hℓn j
    push_cast at this h2
    exact ⟨by linarith, by linarith⟩
  have hsat : ∀ j s t, ⌊(s - a) / ℓ j⌋ = ⌊(t - a) / ℓ j⌋ → s ∈ surv a b ℓ bad j →
      t ∈ surv a b ℓ bad j := by
    intro j
    induction j with
    | zero => exact hsatI 0
    | succ j ih =>
      intro s t h hs
      exact ⟨ih s t (hrefine j s t h) hs.1, fun s' hs' => hs.2 s' (hs'.trans h.symm)⟩
  have hdist : ∀ j s t, ⌊(s - a) / ℓ j⌋ = ⌊(t - a) / ℓ j⌋ → |s - t| ≤ ℓ j := by
    intro j s t h
    have h1 := Int.abs_sub_lt_one_of_floor_eq_floor h
    rw [← sub_div, abs_div, abs_of_pos (hℓ0 j), div_lt_one (hℓ0 j)] at h1
    simpa using h1.le
  -- one stage removes only times in `E`
  have hrem : ∀ j, ∀ t ∈ surv a b ℓ bad j, t ∉ surv a b ℓ bad (j + 1) →
      ∃ s ∈ Ico a b, |s - t| ≤ ℓ (j + 1) ∧ s ∈ bad j := by
    intro j t ht ht'
    have : ∃ s, ⌊(s - a) / ℓ (j + 1)⌋ = ⌊(t - a) / ℓ (j + 1)⌋ ∧ s ∈ bad j := by
      by_contra! h
      exact ht' ⟨ht, h⟩
    obtain ⟨s, hs, hsb⟩ := this
    exact ⟨s, hsatI (j + 1) t s hs.symm (hsubI j ht), hdist (j + 1) s t hs, hsb⟩
  have hcells : ∀ j, MeasurableSet (surv a b ℓ bad j) ∧
      volume (surv a b ℓ bad j ∩ E j) ≤ ENNReal.ofReal (p (j + 2)) * volume (surv a b ℓ bad j) := by
    intro j
    refine cells (n := N * Q ^ j) (hℓ0 j) (hp _) ((hsubI j).trans_eq (by rw [hℓn])) (hsat j) ?_
    rw [hℓ]
    exact hE j
  have hfin : ∀ j, volume (surv a b ℓ bad j) ≠ ⊤ := fun j =>
    ((measure_mono (hsubI j)).trans_lt (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)).ne
  -- the masses
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → ℝ, μ = fun j => Nat.casesOn j b fun j => volume.real (surv a b ℓ bad j) :=
    ⟨_, rfl⟩
  have hμ0 : μ 0 = b := congrFun hμ 0
  have hμs : ∀ j, μ (j + 1) = volume.real (surv a b ℓ bad j) := fun j =>
    congrFun hμ (j + 1)
  have hμ1 : μ 1 = b - a := by
    rw [hμs, surv, Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal hba.le]
  have hdiff : ∀ j, μ (j + 1) - μ (j + 2) =
      volume.real (surv a b ℓ bad j \ surv a b ℓ bad (j + 1)) := by
    intro j
    rw [hμs, hμs, measureReal_sdiff (hsub j) (hcells (j + 1)).1 (hfin j)]
  have hpos := mass_pos (μ := μ) (p := p) (by rw [hμ0]; exact hb)
    (fun j => by
      cases j with
      | zero => rw [hμ0]; exact hb.le
      | succ j => rw [hμs]; exact measureReal_nonneg)
    (fun j => by
      cases j with
      | zero => rw [hμ0, hμ1]; linarith
      | succ j => rw [hμs, hμs]; exact measureReal_mono (hsub j) (hfin j))
    hp (by rw [hμ0, hμ1]; linarith)
    (fun j => by
      rw [hdiff]
      cases j with
      | zero =>
        rw [hμ0]
        refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (hp 1) hb.le)
          ((measure_mono fun t ht => ?_).trans hE₁)
        obtain ⟨s, hs, hst, hsb⟩ := hrem 0 t ht.1 ht.2
        have ht' := hsubI 0 ht.1
        exact ⟨⟨ha.trans ht'.1, ht'.2⟩, hbad1 s hs t ht' (by rwa [hℓ] at hst) hsb⟩
      | succ j =>
        rw [hμs]
        have h1 : volume (surv a b ℓ bad (j + 1) \ surv a b ℓ bad (j + 2)) ≤
            ENNReal.ofReal (p (j + 2)) * volume (surv a b ℓ bad j) := by
          refine (measure_mono fun t ht => ?_).trans (hcells j).2
          obtain ⟨s, hs, hst, hsb⟩ := hrem (j + 1) t ht.1 ht.2
          exact ⟨hsub j ht.1, hbad2 j s hs t (hsubI _ ht.1) (by rwa [hℓ] at hst) hsb⟩
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin j)) h1
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _)] at h2)
    hsum (J + 1)
  rw [hμs] at hpos
  obtain ⟨t, ht⟩ : (surv a b ℓ bad J).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, measureReal_empty] at hpos
    exact lt_irrefl _ hpos
  refine ⟨t, hsubI J ht, fun j hj => ?_⟩
  have h1 : surv a b ℓ bad J ⊆ surv a b ℓ bad (j + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hj)
    clear hj ht hpos
    induction d with
    | zero => exact subset_rfl
    | succ d ih => exact (hsub _).trans ih
  exact (h1 ht).2 t rfl

end Paper3
