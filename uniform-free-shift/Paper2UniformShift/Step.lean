module

public import Paper2UniformShift.Transport
import Mathlib.Tactic

/-! # Faster and faster runners

Let `S` be an upward closed set of labels whose neighbours are usually slower by at least `β`. Then a
positive proportion of the runners is faster than some runner of `S` by `β / (1000 P)`, where `P` is the
proportion of `S`. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

/-- Runner `i` is faster than both neighbours, by at least `β`; the gaps are not close to `0` or `2`,
their sum is larger than `2`, and the front neighbour is the faster one of the two. -/
def Src (v : Fin k → ℤ) (α : Fin k → ℝ) (ε a δ β : ℝ) (i : Fin k) (t : ℝ) : Prop :=
  ∃ J L, J ≠ i ∧ L ≠ i ∧ Succ v α J i t ∧ Succ v α i L t ∧ ¬Bad v α ε J i t ∧ ¬Bad v α ε i L t ∧
    gp v α J i t ∈ Icc a (2 - a) ∧ gp v α i L t ∈ Icc a (2 - a) ∧ β ≤ sl v L i ∧
    sl v L i ≤ sl v J i ∧ 2 + δ ≤ gp v α J i t + gp v α i L t

/-- The distance to the successor when the gap behind reaches `2`. -/
def reach (v : Fin k → ℤ) (α : Fin k → ℝ) (J i L : Fin k) (t : ℝ) : ℝ :=
  gp v α i L t - (2 - gp v α J i t) * (sl v L i / sl v J i)

/-- A source with the distance `reach` between `e` and `D`. -/
def SrcD (v : Fin k → ℤ) (α : Fin k → ℝ) (ε a β e D : ℝ) (i : Fin k) (t : ℝ) : Prop :=
  ∃ J L, J ≠ i ∧ L ≠ i ∧ Succ v α J i t ∧ Succ v α i L t ∧ ¬Bad v α ε J i t ∧ ¬Bad v α ε i L t ∧
    gp v α J i t ∈ Icc a (2 - a) ∧ gp v α i L t ∈ Icc a (2 - a) ∧ β ≤ sl v L i ∧
    sl v L i ≤ sl v J i ∧ e ≤ reach v α J i L t ∧ reach v α J i L t ≤ D

theorem Src.reach_mem {ε a δ β t : ℝ} {i : Fin k} (ha : 0 < a) (hβ : 0 < β) (D : ℝ)
    (h : Src v α ε a δ β i t) : SrcD v α ε a β δ D i t ∨ SrcD v α ε a β D 2 i t := by
  obtain ⟨J, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  have hr : 0 < sl v L i := hβ.trans_le h9
  have hp : 0 < sl v J i := hr.trans_le h10
  have hq : sl v L i / sl v J i ≤ 1 := (div_le_one hp).2 h10
  have hq0 : 0 < sl v L i / sl v J i := div_pos hr hp
  have hx : 0 < 2 - gp v α J i t := by linarith [h7.2]
  have h12 : δ ≤ reach v α J i L t := by
    unfold reach
    have := mul_le_mul_of_nonneg_left hq hx.le
    linarith
  have h13 : reach v α J i L t ≤ 2 := by
    unfold reach
    have := mul_pos hx hq0
    linarith [h8.2]
  rcases le_total (reach v α J i L t) D with h14 | h14
  · exact .inl ⟨J, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h14⟩
  · exact .inr ⟨J, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h14, h13⟩

/-- **Sources with a prescribed distance are rare if there are few much faster runners.** -/
theorem prob_srcD_le (hv : Function.Injective v) (hk : 3 ≤ k) {S U : Finset (Fin k)}
    {ε a β e D τ M : ℝ} (hε : 0 < ε) (ha : 16 * ε ≤ a) (hβ : 0 < β) (he : 100 * ε ≤ e)
    (he1 : e ≤ 1) (hD : 0 < D) (hτ : 4 * ε ≤ τ) (hM : 0 ≤ M)
    (hU : ∀ i ∈ S, ∀ m, β / D ≤ sl v i m → m ∈ U)
    (hf : prob (fun i t => ¬Fine v α ε i t) ≤ ENNReal.ofReal M) :
    prob (fun i t => i ∈ S ∧ SrcD v α ε a β e D i t) ≤ ENNReal.ofReal
      (10 / e * (M + 4 * (S.card / k * τ) + 2 * (S.card / k * (U.card / k)))) := by
  have he0 : 0 < e := by linarith
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hτ0 : 0 < τ := by linarith
  set F : Fin k → ℝ → Prop := fun i t => i ∈ S ∧ ((¬Fine v α ε i t ∨ Edge v α τ i t) ∨
    ∃ m, m ∈ U ∧ m ≠ i ∧ gp v α m i t ∈ Icc 0 2) with hF
  have mF : ∀ i, Measurable (F i) := fun i => measurable_const.and
    (((measurable_fine ε i).not.or (measurable_edge τ i)).or
      (Measurable.exists fun m => measurable_const.and (measurable_const.and
        (measurable_gp_mem m i _ _))))
  have hFp : ∀ i t, F i (t + 1) ↔ F i t := fun i t => by
    simp only [hF, fine_add_one, edge_add_one, gp_add_one]
  have h1 : prob F ≤ ENNReal.ofReal
      (M + 4 * (S.card / k * τ) + 2 * (S.card / k * (U.card / k))) := by
    calc prob F ≤ prob (fun i t => (¬Fine v α ε i t ∨ (i ∈ S ∧ Edge v α τ i t)) ∨
          (i ∈ S ∧ ∃ m ∈ U, m ≠ i ∧ gp v α m i t ∈ Icc 0 2)) := by
          refine prob_mono (.of_forall fun t i ⟨hi, h⟩ => ?_)
          rcases h with (h | h) | h
          · exact .inl (.inl h)
          · exact .inl (.inr ⟨hi, h⟩)
          · exact .inr ⟨hi, h⟩
      _ ≤ (ENNReal.ofReal M + ENNReal.ofReal (4 * (S.card / k * τ))) +
          ENNReal.ofReal (S.card / k * (U.card / k) * (2 - 0)) :=
          (prob_or_le _ _).trans (add_le_add ((prob_or_le _ _).trans
            (add_le_add hf (prob_edge_le hv S hτ0.le))) (prob_near_le' hv S U 0 2))
      _ = _ := by
          rw [← ofReal_add hM (by positivity), ← ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  have h2 : prob (fun i t => i ∈ S ∧ SrcD v α ε a β e D i t) ≤
      ENNReal.ofReal (2 / (e / 5)) * prob F := by
    refine prob_transport (α := α) hv (by omega) (by positivity) mF hFp ?_
    rintro i t ⟨hi, J, L, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    refine ⟨L, h2, h4, by linarith [h8.2], ?_⟩
    obtain ⟨d, hd⟩ : ∃ d, d = reach v α J i L t := ⟨_, rfl⟩
    rw [← hd] at h11 h12
    obtain ⟨x, hx⟩ : ∃ x, gp v α J i t = x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, gp v α i L t = y := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, sl v J i = p := ⟨_, rfl⟩
    obtain ⟨r, hr⟩ : ∃ r, sl v L i = r := ⟨_, rfl⟩
    rw [hx] at h7
    rw [hy] at h8
    rw [hr] at h9 h10
    rw [hp] at h10
    have hr0 : 0 < r := by linarith
    have hp0 : 0 < p := by linarith
    have hpd : p * (y - d) = r * (2 - x) := by
      rw [hd, reach, hx, hy, hp, hr]; field_simp; ring
    have hdy : d ≤ y := by
      have h13 : 0 ≤ p * (y - d) := by
        rw [hpd]; exact mul_nonneg hr0.le (by linarith [h7.2])
      linarith [nonneg_of_mul_nonneg_right h13 hp0]
    have hd0 : 0 < d := by linarith
    have hsL : sl v i L = -r := by rw [sl_neg L i, hr]
    -- most displacements in `(d / 4, d / 2)` are good
    have h13 := volume_le_of_not_bad hε h6 (a := 0) (b := 2) (by norm_num) (gp_nonneg _ _ _)
      (by rw [hy]; linarith [h8.2])
    have h14 : Ioo (d / 4) (d / 2) ⊆
        {y | y ∈ Ioo 0 2 ∧ Succ v α i L (jt v α y i L t) ∧ F i (jt v α y i L t)} ∪
          (Ioo 0 2 ∩ {y | y ∈ Ioo 0 2 ∧ ¬Succ v α i L (jt v α y i L t)}) := by
      intro y' hy'
      have h15 : y' ∈ Ioo (0 : ℝ) 2 := ⟨by linarith [hy'.1], by linarith [hy'.2, h8.2]⟩
      by_cases h16 : Succ v α i L (jt v α y' i L t)
      swap
      · exact .inr ⟨h15, h15, h16⟩
      refine .inl ⟨h15, h16, hi, ?_⟩
      by_contra hcon
      push Not at hcon
      obtain ⟨⟨hfine, hedge⟩, hno⟩ := hcon
      obtain ⟨s, hs⟩ : ∃ s, r * s = y - y' := ⟨(y - y') / r, by field_simp⟩
      have hj : jt v α y' i L t = t + s := by
        unfold jt
        have h17 : (y' - y) / -r = s := by rw [div_eq_iff (by linarith)]; linarith
        rw [hy, hsL, h17]
      rw [hj] at h16 hfine hedge hno
      have hy'' : gp v α i L (t + s) = y' := by
        have h17 : gp v α i L t + sl v i L * s = y' := by rw [hy, hsL]; linarith
        rw [gp_shift i L t s (by rw [h17]; exact h15.1.le) (by rw [h17]; linarith [h15.2]), h17]
      obtain ⟨⟨H, hH1, hH2, hH3, hH4⟩, L', hL1, hL2, hL3, hL4⟩ := hfine
      obtain rfl : L' = L := hL2.unique h16 hL1 h2
      have hz0 := gp_nonneg (v := v) (α := α) H i (t + s)
      have hz1 : τ ≤ gp v α H i (t + s) := by
        by_contra h17
        exact hedge ⟨H, hH1, .inr (.inl ⟨hz0, by linarith⟩)⟩
      have hz2 : gp v α H i (t + s) ≤ 2 - τ := by
        by_contra h17
        exact hedge ⟨H, hH1, .inr (.inr ⟨by linarith, hH3.le⟩)⟩
      have h18 := arrival hv hk hε h1 h2.symm hH1 h5 hL4 hH4 hx hy'' rfl hp hr hr0 h10 hs hpd
        (by linarith [h7.1]) (by linarith [h7.1, h7.2]) (by linarith [h8.2]) h11 he he1 hy'.1 hy'.2
        hz1 hz2 hτ
      refine hno H (hU i hi H ?_) hH1 ⟨hz0, hH3.le⟩
      have h19 : 0 < sl v i H := pos_of_mul_pos_right (hr0.trans_le h18) hd0.le
      rw [div_le_iff₀ hD]
      calc β ≤ d * sl v i H := h9.trans h18
        _ ≤ sl v i H * D := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h12 h19.le
    have h15 : ENNReal.ofReal (d / 4) ≤
        volume {y | y ∈ Ioo 0 2 ∧ Succ v α i L (jt v α y i L t) ∧ F i (jt v α y i L t)} +
          ENNReal.ofReal (2 * ε) := by
      calc ENNReal.ofReal (d / 4) = volume (Ioo (d / 4) (d / 2)) := by
            rw [Real.volume_Ioo]; congr 1; ring
        _ ≤ _ := (measure_mono h14).trans (measure_union_le _ _)
        _ ≤ _ := by
            refine add_le_add_right (h13.trans (le_of_eq ?_)) _
            congr 1; ring
    refine (ENNReal.add_le_add_iff_right (ofReal_ne_top (r := 2 * ε))).1 (le_trans ?_ h15)
    rw [← ofReal_add (by positivity) (by positivity)]
    exact ofReal_le_ofReal (by linarith)
  refine h2.trans ((mul_le_mul_right h1 _).trans (le_of_eq ?_))
  rw [← ofReal_mul (by positivity)]
  congr 1; field_simp; ring

/-! ### Reversal of the time -/

theorem prob_neg {E : Fin k → ℝ → Prop} (hE : ∀ i t, E i (t + 1) ↔ E i t) :
    prob (fun i t => E i (-t)) = prob E := by
  unfold prob
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : {t | E i (-t)} ∩ Ico 0 1 = (fun t => 1 - t) ⁻¹' ({t | E i t} ∩ Ioc 0 1) := by
    ext t
    have h2 : E i (1 - t) ↔ E i (-t) := by rw [← hE i (-t)]; ring_nf
    simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_Ico, mem_Ioc, h2]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩ <;>
      constructor <;> linarith [h.1, h.2]
  have h3 : ({t | E i t} ∩ Ioc 0 1 : Set ℝ) =ᵐ[volume] ({t | E i t} ∩ Ico 0 1 : Set ℝ) :=
    ae_eq_set_inter (by rfl) Ico_ae_eq_Ioc.symm
  rw [vol01, I01, Measure.restrict_apply' measurableSet_Ico, Measure.restrict_apply' measurableSet_Ico,
    h1, (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage_emb
      (MeasurableEquiv.subLeft (1 : ℝ)).measurableEmbedding, measure_congr h3]

theorem src_add_one {ε a δ β : ℝ} (i : Fin k) (t : ℝ) :
    Src v α ε a δ β i (t + 1) ↔ Src v α ε a δ β i t := by
  simp only [Src, succ_add_one, gp_add_one, bad_add_one]

/-! ### The step -/

/-- Runner `i` of `S` has a neighbour that is not slower by `β` or more. -/
def Slow (v : Fin k → ℤ) (α : Fin k → ℝ) (S : Finset (Fin k)) (β : ℝ) (i : Fin k) (t : ℝ) : Prop :=
  i ∈ S ∧ ∃ m, m ≠ i ∧ (Succ v α i m t ∨ Succ v α m i t) ∧ sl v m i < β

/-- The common part of the two versions of the step: if sources are rare for both orientations, then
runners of `S` with slower neighbours are rare. -/
theorem slow_of_src (hv : Function.Injective v) (hk : 3 ≤ k) {S : Finset (Fin k)}
    {ε β P M : ℝ} (hP : P = S.card / k) (hP0 : 0 < P) (hP1 : P ≤ 1) (hε : 0 < ε)
    (hεP : ε ≤ P / 10 ^ 7) (hM : 0 ≤ M) (hMP : M ≤ P ^ 2 / 10 ^ 6) (hβ : 0 < β)
    (hf : prob (fun i t => ¬Fine v α ε i t) ≤ ENNReal.ofReal M)
    (hs : prob (fun i t => i ∈ S ∧ Src v α ε (1 / 100) (P / 100) β i t) ≤ ENNReal.ofReal (P / 20))
    (hs' : prob (fun i t => i ∈ S ∧ Src v (fun a => -α a) ε (1 / 100) (P / 100) β i t) ≤
      ENNReal.ofReal (P / 20)) :
    ENNReal.ofReal (P / 10) < prob (Slow v α S β) := by
  by_contra hcon
  push Not at hcon
  have hs2 := (prob_neg (E := fun i t => i ∈ S ∧ Src v (fun a => -α a) ε (1 / 100) (P / 100) β i t)
    fun i t => by simp only [src_add_one]).le.trans hs'
  have h1 : prob (fun i _ => i ∈ S) ≤ prob (fun i t => ((Slow v α S β i t ∨ ¬Fine v α ε i t) ∨
      ((i ∈ S ∧ Edge v α (1 / 100) i t) ∨ ∃ J L, J ≠ i ∧ Succ v α J i t ∧
        gp v α J i t + gp v α i L t ∈ Icc (2 - P / 100) (2 + P / 100))) ∨
      ((i ∈ S ∧ Src v α ε (1 / 100) (P / 100) β i t) ∨
        (i ∈ S ∧ Src v (fun a => -α a) ε (1 / 100) (P / 100) β i (-t)))) := by
    refine prob_mono (.of_forall fun t i hi => ?_)
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hcon
    obtain ⟨⟨J, hJ, hJs, hJ2, hJB⟩, L, hL, hLs, hL2, hLB⟩ := h2
    have h7 : β ≤ sl v J i := by
      by_contra h; exact h1 ⟨hi, J, hJ, .inr hJs, not_le.1 h⟩
    have h8 : β ≤ sl v L i := by
      by_contra h; exact h1 ⟨hi, L, hL, .inl hLs, not_le.1 h⟩
    have h9 := gp_nonneg (v := v) (α := α) J i t
    have h10 := gp_nonneg (v := v) (α := α) i L t
    have h11 : gp v α J i t ∈ Icc (1 / 100) (2 - 1 / 100) := by
      constructor
      · by_contra h; exact h3 hi ⟨J, hJ, .inr (.inl ⟨h9, (not_le.1 h).le⟩)⟩
      · by_contra h; exact h3 hi ⟨J, hJ, .inr (.inr ⟨(not_le.1 h).le, hJ2.le⟩)⟩
    have h12 : gp v α i L t ∈ Icc (1 / 100) (2 - 1 / 100) := by
      constructor
      · by_contra h; exact h3 hi ⟨L, hL, .inl (.inl ⟨h10, (not_le.1 h).le⟩)⟩
      · by_contra h; exact h3 hi ⟨L, hL, .inl (.inr ⟨(not_le.1 h).le, hL2.le⟩)⟩
    have h13 := two_sub_lt_add hv hk hε hJ hL.symm hJB hLB rfl rfl rfl rfl (hβ.trans_le h7)
      (hβ.trans_le h8) (by linarith [h11.1]) hJ2 (by linarith [h12.1]) hL2
    have h14 : 2 + P / 100 ≤ gp v α J i t + gp v α i L t := by
      by_contra h
      exact h4 J L hJ hJs ⟨by linarith, (not_le.1 h).le⟩
    rcases le_total (sl v L i) (sl v J i) with h15 | h15
    · exact h5 hi ⟨J, L, hJ, hL, hJs, hLs, hJB, hLB, h11, h12, h8, h15, h14⟩
    · refine h6 hi ⟨L, J, hL, hJ, ?_, ?_, ?_, ?_, ?_, ?_, h7, h15, ?_⟩ <;>
        simp only [succ_reverse, bad_reverse, gp_reverse, neg_neg]
      · exact hLs
      · exact hJs
      · exact hLB
      · exact hJB
      · exact h12
      · exact h11
      · linarith
  have h2 := h1.trans ((prob_or_le _ _).trans (add_le_add ((prob_or_le _ _).trans (add_le_add
    ((prob_or_le _ _).trans (add_le_add hcon hf)) ((prob_or_le _ _).trans (add_le_add
      (prob_edge_le hv S (by norm_num)) (prob_sum_near_le hv hk (by positivity) (by linarith))))))
    ((prob_or_le _ _).trans (add_le_add hs hs2))))
  rw [prob_const, ← hP] at h2
  simp (disch := positivity) only [← ofReal_add] at h2
  rw [ofReal_le_ofReal_iff (by positivity)] at h2
  have h3 : P ^ 2 ≤ P := by nlinarith
  linarith

/-- **Step, few runners.** -/
theorem step (hv : Function.Injective v) (hk : 3 ≤ k) {S U : Finset (Fin k)}
    {ε β P κ : ℝ} (hP : P = S.card / k) (hP0 : 0 < P) (hP1 : P ≤ 1 / 1000) (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hε : 0 < ε) (hT : Tight v α (κ ^ 6)) (hεP : ε ≤ P / 10 ^ 7)
    (hMP : 2 * (κ ^ 6 + 230 * κ / ε) ≤ P ^ 2 / 10 ^ 6) (hβ : 0 < β)
    (hS : ∀ i ∈ S, ∀ m, v i < v m → m ∈ S)
    (hU : ∀ i ∈ S, ∀ m, β / (1000 * P) ≤ sl v i m → m ∈ U)
    (hs : prob (Slow v α S β) ≤ ENNReal.ofReal (P / 10)) : P / 10 ^ 5 ≤ U.card / k := by
  by_contra hcon
  push Not at hcon
  have hk0 : (0 : ℝ) < k := by
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hM : 0 ≤ 2 * (κ ^ 6 + 230 * κ / ε) := by positivity
  have hu : (0 : ℝ) ≤ U.card / k := by positivity
  have hε1 : ε ≤ 1 := by linarith
  have hS' : ∀ i ∈ S, ∀ m, β / 2 ≤ sl v i m → m ∈ S := fun i hi m hm => by
    refine hS i hi m ?_
    have h1 : 0 < sl v i m := by linarith
    have h2 := pos_of_mul_pos_right h1 hk0.le
    exact_mod_cast sub_pos.1 h2
  have hb : ∀ α' : Fin k → ℝ, Tight v α' (κ ^ 6) →
      prob (fun i t => i ∈ S ∧ Src v α' ε (1 / 100) (P / 100) β i t) ≤ ENNReal.ofReal (P / 20) := by
    intro α' hT'
    have hf := prob_not_fine_le hv hk hκ hκ1 hε hε1 hT'
    have h1 := prob_srcD_le hv hk (S := S) (U := U) (a := 1 / 100) (e := P / 100) (D := 1000 * P)
      (τ := P / 10 ^ 6) hε (by linarith) hβ (by linarith) (by linarith) (by positivity) (by linarith)
      hM hU hf
    have h2 := prob_srcD_le hv hk (S := S) (U := S) (a := 1 / 100) (e := 1000 * P) (D := 2)
      (τ := P / 10 ^ 6) hε (by linarith) hβ (by linarith) (by linarith) (by positivity) (by linarith)
      hM hS' hf
    calc _ ≤ prob (fun i t => (i ∈ S ∧ SrcD v α' ε (1 / 100) β (P / 100) (1000 * P) i t) ∨
          (i ∈ S ∧ SrcD v α' ε (1 / 100) β (1000 * P) 2 i t)) :=
          prob_mono (.of_forall fun t i ⟨hi, h⟩ =>
            (h.reach_mem (by norm_num) hβ (1000 * P)).imp (⟨hi, ·⟩) (⟨hi, ·⟩))
      _ ≤ _ := (prob_or_le _ _).trans (add_le_add h1 h2)
      _ ≤ _ := by
          rw [← ofReal_add (by positivity) (by positivity), ← hP]
          refine ofReal_le_ofReal ?_
          generalize 2 * (κ ^ 6 + 230 * κ / ε) = M at *
          generalize (U.card : ℝ) / k = u at *
          have h3 : 10 / (P / 100) * (M + 4 * (P * (P / 10 ^ 6)) + 2 * (P * u)) ≤ P / 40 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith [mul_lt_mul_of_pos_left hcon hP0]
          have h4 : 10 / (1000 * P) * (M + 4 * (P * (P / 10 ^ 6)) + 2 * (P * P)) ≤ P / 40 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
          linarith
  exact (slow_of_src hv hk hP hP0 (by linarith) hε hεP hM hMP hβ
    (prob_not_fine_le hv hk hκ hκ1 hε hε1 hT) (hb α hT) (hb _ hT.reverse)).not_ge hs

/-- **Step, one runner.** The fastest runner has a slower neighbour all the time, which is impossible. -/
theorem step_one (hv : Function.Injective v) (hk : 3 ≤ k) {ε P κ : ℝ} (hP : P = 1 / k)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hε : 0 < ε) (hT : Tight v α (κ ^ 6)) (hεP : ε ≤ P / 10 ^ 7)
    (hMP : 2 * (κ ^ 6 + 230 * κ / ε) ≤ P ^ 2 / 10 ^ 6) : False := by
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hP0 : 0 < P := by rw [hP]; positivity
  have hP1 : P ≤ 1 := by rw [hP, div_le_one hk0]; linarith
  have hM : 0 ≤ 2 * (κ ^ 6 + 230 * κ / ε) := by positivity
  have hε1 : ε ≤ 1 := by linarith
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin k)) v
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hP' : P = (({i₀} : Finset (Fin k)).card : ℝ) / k := by
    rw [Finset.card_singleton, Nat.cast_one, hP]
  have hb : ∀ α' : Fin k → ℝ, Tight v α' (κ ^ 6) →
      prob (fun i t => i ∈ ({i₀} : Finset (Fin k)) ∧ Src v α' ε (1 / 100) (P / 100) k i t) ≤
        ENNReal.ofReal (P / 20) := by
    intro α' hT'
    have h1 := prob_srcD_le hv hk (S := {i₀}) (U := ∅) (a := 1 / 100) (β := k) (e := P / 100) (D := 2)
      (τ := P / 10 ^ 6) hε (by linarith) hk0 (by linarith) (by linarith) (by positivity) (by linarith)
      hM (fun i hi m hm => by
        exfalso
        rw [Finset.mem_singleton.1 hi] at hm
        have h1 : 0 < sl v i₀ m := by linarith
        have h2 := pos_of_mul_pos_right h1 hk0.le
        have h3 : v i₀ < v m := by exact_mod_cast sub_pos.1 h2
        exact absurd (hi₀ m (Finset.mem_univ m)) (not_le.2 h3))
      (prob_not_fine_le hv hk hκ hκ1 hε hε1 hT')
    calc _ ≤ prob (fun i t => i ∈ ({i₀} : Finset (Fin k)) ∧
          SrcD v α' ε (1 / 100) k (P / 100) 2 i t) :=
          prob_mono (.of_forall fun t i ⟨hi, h⟩ => ⟨hi, by
            rcases h.reach_mem (by norm_num) hk0 2 with h2 | h2
            · exact h2
            · obtain ⟨J, L, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ := h2
              exact ⟨J, L, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by linarith, h14⟩⟩)
      _ ≤ _ := h1
      _ ≤ _ := by
          rw [← hP', Finset.card_empty, Nat.cast_zero, zero_div, mul_zero, mul_zero, add_zero]
          refine ofReal_le_ofReal ?_
          generalize 2 * (κ ^ 6 + 230 * κ / ε) = M at *
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith
  refine absurd (slow_of_src hv hk hP' hP0 hP1 hε hεP hM hMP hk0
    (prob_not_fine_le hv hk hκ hκ1 hε hε1 hT) (hb α hT) (hb _ hT.reverse)) (not_lt.2 ?_)
  calc _ ≤ prob (fun i _ => i ∈ (∅ : Finset (Fin k))) := by
        refine prob_mono (.of_forall fun t i ⟨hi, m, hm, _, h⟩ => ?_)
        exfalso
        rw [Finset.mem_singleton.1 hi] at hm h
        have h1 : v m < v i₀ := lt_of_le_of_ne (hi₀ m (Finset.mem_univ m)) (hv.ne hm)
        have h2 : (v m : ℝ) + 1 ≤ v i₀ := by exact_mod_cast h1
        have h3 : (k : ℝ) * 1 ≤ sl v m i₀ := mul_le_mul_of_nonneg_left (by linarith) hk0.le
        linarith
    _ ≤ _ := by
        rw [prob_const, Finset.card_empty, Nat.cast_zero, zero_div]
        exact ofReal_le_ofReal (by positivity)

end Paper2
