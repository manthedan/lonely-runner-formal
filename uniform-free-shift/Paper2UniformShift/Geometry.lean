module

public import Paper2UniformShift.Persist
import Mathlib.Tactic

/-! # The arcs of radius `1/k` do not cover the circle at every time, for `k ≥ 3`

In the equality case consider the fastest runner `I`. When it meets a runner, some `J` is exactly
`2ℓ` behind it, and nobody has met `I` since `J` did. The same holds for the reversed motion, and the
two statements contradict each other because the speeds are different. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set Filter Topology

variable {ι : Type*} {v : ι → ℤ} {α : ι → ℝ} {ℓ : ℝ}

/-! ### Displacements near a given time -/

/-- The displacement is an affine function of time away from collisions. -/
theorem disp_near {i j : ι} {T : ℝ} (h : disp v α i j T ≠ 0) :
    ∀ᶠ t in 𝓝 T, disp v α i j t = disp v α i j T + (v j - v i) * (t - T) := by
  have h0 := lt_of_le_of_ne (disp_nonneg (v := v) (α := α) i j T) h.symm
  have h1 := disp_lt_one (v := v) (α := α) i j T
  have hc : ContinuousAt (fun t => disp v α i j T + ((v j : ℝ) - v i) * (t - T)) T := by fun_prop
  have hI : Ioo (0 : ℝ) 1 ∈ 𝓝 (disp v α i j T + ((v j : ℝ) - v i) * (T - T)) := by
    rw [sub_self, mul_zero, add_zero]; exact Ioo_mem_nhds h0 h1
  filter_upwards [hc hI] with t ht
  refine fract_eq_of ⌊pos v α j T - pos v α i T⌋ ?_ ht.1.le ht.2
  have h2 := Int.floor_add_fract (pos v α j T - pos v α i T)
  simp only [disp, pos] at *; linarith

/-- Just before a collision the slower runner is a full turn behind. -/
theorem disp_before_collision {i j : ι} (hd : v i < v j) {T : ℝ} (h : disp v α i j T = 0) :
    ∀ᶠ t in 𝓝[<] T, disp v α i j t = 1 + (v j - v i) * (t - T) := by
  have hd' : (0 : ℝ) < v j - v i := sub_pos.2 (by exact_mod_cast hd)
  have hT : T - 1 / ((v j : ℝ) - v i) < T := by linarith [one_div_pos.2 hd']
  filter_upwards [Ioo_mem_nhdsLT hT] with t ht
  have h3 : ((v j : ℝ) - v i) * (T - t) < 1 := by
    have := mul_lt_mul_of_pos_left (show T - t < 1 / ((v j : ℝ) - v i) by linarith [ht.1]) hd'
    rwa [mul_one_div_cancel hd'.ne'] at this
  have h4 : 0 < ((v j : ℝ) - v i) * (T - t) := mul_pos hd' (by linarith [ht.2])
  refine fract_eq_of (⌊pos v α j T - pos v α i T⌋ - 1) ?_ (by linarith) (by linarith)
  have h2 := Int.floor_add_fract (pos v α j T - pos v α i T)
  simp only [disp, pos] at *; push_cast; linarith

/-- Just after a collision the slower runner is just behind. -/
theorem disp_after_collision {i j : ι} (hd : v i < v j) {T : ℝ} (h : disp v α i j T = 0) :
    ∀ᶠ t in 𝓝[>] T, disp v α i j t = (v j - v i) * (t - T) := by
  have hd' : (0 : ℝ) < v j - v i := sub_pos.2 (by exact_mod_cast hd)
  have hT : T < T + 1 / ((v j : ℝ) - v i) := by linarith [one_div_pos.2 hd']
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  have h3 : ((v j : ℝ) - v i) * (t - T) < 1 := by
    have := mul_lt_mul_of_pos_left (show t - T < 1 / ((v j : ℝ) - v i) by linarith [ht.2]) hd'
    rwa [mul_one_div_cancel hd'.ne'] at this
  have h4 : 0 < ((v j : ℝ) - v i) * (t - T) := mul_pos hd' (by linarith [ht.1])
  refine fract_eq_of ⌊pos v α j T - pos v α i T⌋ ?_ h4.le h3
  have h2 := Int.floor_add_fract (pos v α j T - pos v α i T)
  simp only [disp, pos] at *; linarith

/-- The last collision before the time `T`. -/
theorem disp_last_collision {i j : ι} (hd : v i < v j) (T : ℝ) :
    disp v α i j (T - disp v α i j T / (v j - v i)) = 0 := by
  have hd' : (v j : ℝ) - v i ≠ 0 := (sub_pos.2 (by exact_mod_cast hd)).ne'
  refine fract_eq_of ⌊pos v α j T - pos v α i T⌋ ?_ le_rfl one_pos
  have h1 := Int.floor_add_fract (pos v α j T - pos v α i T)
  have h2 : ((v j : ℝ) - v i) * (disp v α i j T / (v j - v i)) = disp v α i j T :=
    mul_div_cancel₀ _ hd'
  simp only [disp, pos] at *; linarith

theorem disp_symm_zero {i j : ι} {t : ℝ} (h : disp v α i j t = 0) : disp v α j i t = 0 := by
  refine fract_eq_of (-⌊pos v α j t - pos v α i t⌋) ?_ le_rfl one_pos
  have h1 := Int.floor_add_fract (pos v α j t - pos v α i t)
  simp only [disp] at *; push_cast; linarith

/-- Adjacency seen from the front runner. -/
theorem lt_disp_iff {i j m : ι} {t : ℝ} :
    disp v α j i t < disp v α m i t ↔ disp v α j i t < disp v α j m t := by
  have h1 := Int.floor_add_fract (pos v α i t - pos v α j t)
  have h2 := Int.floor_add_fract (pos v α i t - pos v α m t)
  have h3 := Int.floor_add_fract (pos v α m t - pos v α j t)
  have b1 := disp_nonneg (v := v) (α := α) j i t
  have b2 := disp_lt_one (v := v) (α := α) m i t
  have b3 := disp_lt_one (v := v) (α := α) j m t
  constructor
  · intro h
    have : disp v α j m t = 1 + disp v α j i t - disp v α m i t := by
      refine fract_eq_of (⌊pos v α i t - pos v α j t⌋ - ⌊pos v α i t - pos v α m t⌋ - 1) ?_
        (by linarith) (by linarith)
      simp only [disp] at *; push_cast; linarith
    linarith
  · intro h
    have : disp v α m i t = 1 + disp v α j i t - disp v α j m t := by
      refine fract_eq_of (⌊pos v α i t - pos v α j t⌋ - ⌊pos v α m t - pos v α j t⌋ - 1) ?_
        (by linarith) (by linarith)
      simp only [disp] at *; push_cast; linarith
    linarith

/-- Adjacency is an open condition away from collisions. -/
theorem succ_open [Finite ι] {i j : ι} {T : ℝ} (hs : Succ v α i j T) (h : disp v α i j T ≠ 0) :
    ∀ᶠ t in 𝓝 T, Succ v α i j t := by
  unfold Succ
  refine eventually_all.2 fun m => ?_
  by_cases hmi : m = i
  · exact .of_forall fun t h => absurd hmi h
  by_cases hmj : m = j
  · exact .of_forall fun t _ h => absurd hmj h
  have h1 := hs m hmi hmj
  have h2 : disp v α i m T ≠ 0 := by linarith [disp_nonneg (v := v) (α := α) i j T]
  have hlt : ∀ᶠ t in 𝓝 T, disp v α i j T + ((v j : ℝ) - v i) * (t - T)
      < disp v α i m T + ((v m : ℝ) - v i) * (t - T) :=
    ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using h1)
  filter_upwards [disp_near h, disp_near h2, hlt] with t e1 e2 e3 _ _
  rwa [e1, e2]

/-! ### Collisions with the fastest runner -/

section
variable [Fintype ι]

/-- If `J` is directly behind the fastest runner `I` at some displacement in `(0, 2ℓ)` after a
collision, then no runner meets `I` until the displacement is `2ℓ`. -/
theorem no_hit (hv : Function.Injective v) (hℓ : Fintype.card ι * ℓ = 1) (hℓ0 : 0 < ℓ)
    (hℓ2 : 2 * ℓ < 1) (H : Covered v α ℓ) {I J : ι} (hI : ∀ j, j ≠ I → v j < v I) (hJ : J ≠ I)
    {U : ℝ} (hU : disp v α J I U = 0) {x₁ : ℝ} (hx₁ : x₁ ∈ Ioo 0 (2 * ℓ))
    (hs : ∀ᶠ x in 𝓝 x₁, Succ v α J I (U + x / (v I - v J))) {s : ℝ}
    (hs1 : U < s) (hs2 : s < U + 2 * ℓ / (v I - v J)) {M : ι} (hM : M ≠ I) :
    disp v α M I s ≠ 0 := by
  intro h0
  have hdJ : (0 : ℝ) < v I - v J := sub_pos.2 (by exact_mod_cast hI J hJ)
  have hdM : (0 : ℝ) < v I - v M := sub_pos.2 (by exact_mod_cast hI M hM)
  have hvJ : v J ≠ v I := (hI J hJ).ne
  have hmul : ∀ s, ((v I : ℝ) - v J) * (s - U) / (v I - v J) = s - U :=
    fun s => mul_div_cancel_left₀ _ hdJ.ne'
  have hbd : ∀ s, U < s → s < U + 2 * ℓ / (v I - v J) →
      ((v I : ℝ) - v J) * (s - U) ∈ Ioo 0 (2 * ℓ) := by
    intro s h1 h2
    refine ⟨mul_pos hdJ (by linarith), ?_⟩
    have := mul_lt_mul_of_pos_left (show s - U < 2 * ℓ / ((v I : ℝ) - v J) by linarith) hdJ
    rwa [mul_div_cancel₀ _ hdJ.ne'] at this
  have hx := hbd s hs1 hs2
  have hdisp : disp v α J I s = ((v I : ℝ) - v J) * (s - U) := by
    have := disp_after hvJ hU hx.1.le (hx.2.trans hℓ2)
    rwa [hmul, add_sub_cancel] at this
  have hMJ : M ≠ J := by
    rintro rfl; linarith [hx.1]
  -- right after `s` the runner `M` is between `J` and `I`
  have hnot : ∀ᶠ t in 𝓝[>] s, ¬Succ v α J I t := by
    have hne : disp v α J I s ≠ 0 := by rw [hdisp]; exact hx.1.ne'
    have hlt : ∀ᶠ t in 𝓝 s, ((v I : ℝ) - v M) * (t - s)
        < disp v α J I s + ((v I : ℝ) - v J) * (t - s) :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by
        simp only [sub_self, mul_zero, add_zero]; rw [hdisp]; exact hx.1)
    filter_upwards [disp_after_collision (hI M hM) h0, nhdsWithin_le_nhds (disp_near hne),
      nhdsWithin_le_nhds hlt] with t e1 e2 e3 hsucc
    have := lt_disp_iff.2 (hsucc M hMJ hM)
    linarith
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hnot.and (Ioo_mem_nhdsGT hs2))
  obtain ⟨t₂, ht₂⟩ := exists_between (show s < u from hu)
  have h2 := (hsub ht₂).2
  have hcont : ContinuousAt (fun x => U + x / ((v I : ℝ) - v J)) (((v I : ℝ) - v J) * (t₂ - U)) := by
    fun_prop
  have hmem : Ioo s u ∈ 𝓝 (U + ((v I : ℝ) - v J) * (t₂ - U) / (v I - v J)) := by
    rw [hmul, add_sub_cancel]; exact Ioo_mem_nhds ht₂.1 ht₂.2
  refine persist hv hℓ hℓ0 hℓ2 H hJ hU hx₁ (hbd t₂ (hs1.trans ht₂.1) h2.2) hs ?_
  filter_upwards [hcont hmem] with x hx
  exact (hsub hx).1

/-- The times just before `T` meet every set of full measure. -/
instance neBot_left (T : ℝ) : (𝓝[<] T ⊓ ae (volume : Measure ℝ)).NeBot := by
  refine inf_neBot_iff.2 fun {s} hs {s'} hs' => ?_
  obtain ⟨u, hu, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
  obtain ⟨x, hx, hxu⟩ := (Measure.dense_of_ae (p := (· ∈ s')) hs').exists_between
    (show u < T from hu)
  exact ⟨x, hsub hxu, hx⟩

/-- When a runner meets the fastest runner `I`, some runner `J` is exactly `2ℓ` behind `I`, and
nobody met `I` since `J` did. -/
theorem behind (hv : Function.Injective v) (hℓ : Fintype.card ι * ℓ = 1) (hℓ0 : 0 < ℓ)
    (hℓ2 : 2 * ℓ < 1) (H : Covered v α ℓ) {I L : ι} (hI : ∀ j, j ≠ I → v j < v I) (hL : L ≠ I)
    {T : ℝ} (hT : disp v α L I T = 0) :
    ∃ J, J ≠ I ∧ disp v α J I T = 2 * ℓ ∧
      ∀ s ∈ Ioo (T - 2 * ℓ / (v I - v J)) T, ∀ M, M ≠ I → disp v α M I s ≠ 0 := by
  classical
  set F := 𝓝[<] T ⊓ ae (volume : Measure ℝ)
  have hFl : ∀ {P : ℝ → Prop}, (∀ᶠ t in 𝓝[<] T, P t) → ∀ᶠ t in F, P t :=
    fun h => h.filter_mono inf_le_left
  -- a single runner `J` is directly behind `I` at times arbitrarily close to `T`
  have hex : ∀ᶠ t in F, ∃ J, J ≠ I ∧ Succ v α J I t := by
    filter_upwards [(ae_regular (α := α) hv ℓ).filter_mono inf_le_right] with t ht
    obtain ⟨J, hJ, hmin⟩ := (Finset.univ.erase I).exists_min_image (fun m => disp v α m I t)
      ⟨L, by simp [hL]⟩
    have hJI := (Finset.mem_erase.1 hJ).1
    refine ⟨J, hJI, fun m hmJ hmI => lt_disp_iff.1 (lt_of_le_of_ne (hmin m (by simp [hmI])) ?_)⟩
    intro heq
    refine (ht J m hmJ.symm).1 (fract_eq_of
      (⌊pos v α I t - pos v α J t⌋ - ⌊pos v α I t - pos v α m t⌋) ?_ le_rfl one_pos)
    have h1 := Int.floor_add_fract (pos v α I t - pos v α J t)
    have h2 := Int.floor_add_fract (pos v α I t - pos v α m t)
    simp only [disp] at heq; push_cast; linarith
  obtain ⟨J, hfreq⟩ : ∃ J, ∃ᶠ t in F, J ≠ I ∧ Succ v α J I t := by
    by_contra hc
    push Not at hc
    have h1 : ∀ᶠ t in F, ∀ J, ¬(J ≠ I ∧ Succ v α J I t) :=
      eventually_all.2 fun J => (hc J).mono fun t h h' => h h'.1 h'.2
    obtain ⟨t, ⟨J, hJ⟩, h2⟩ := (hex.and h1).exists
    exact h2 J hJ
  have hJ : J ≠ I := by obtain ⟨t, ht⟩ := hfreq.exists; exact ht.1
  have hdJ : (0 : ℝ) < v I - v J := sub_pos.2 (by exact_mod_cast hI J hJ)
  have htend : ∀ c c' : ℝ, c < c' → ∀ᶠ t in F, c < c' + ((v I : ℝ) - v J) * (t - T) := by
    intro c c' hcc
    have : ∀ᶠ t in 𝓝 T, c < c' + ((v I : ℝ) - v J) * (t - T) :=
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hcc)
    exact hFl (nhdsWithin_le_nhds this)
  have hne : disp v α J I T ≠ 0 := by
    intro h0
    obtain ⟨t, ht, h1, h2⟩ := (hfreq.and_eventually
      ((hFl (disp_before_collision (hI J hJ) h0)).and (htend _ _ hℓ2))).exists
    linarith [H.disp_le ht.2]
  have hnear := hFl (nhdsWithin_le_nhds (disp_near hne))
  have hle : disp v α J I T ≤ 2 * ℓ := by
    by_contra hc
    obtain ⟨t, ht, h1, h2⟩ := (hfreq.and_eventually (hnear.and (htend _ _ (not_le.1 hc)))).exists
    linarith [H.disp_le ht.2]
  have hpos := lt_of_le_of_ne (disp_nonneg (v := v) (α := α) J I T) hne.symm
  -- hence nobody meets `I` while the displacement from `J` runs through `(0, 2ℓ)`
  set U := T - disp v α J I T / (v I - v J) with hUdef
  have hU : disp v α J I U = 0 := disp_last_collision (hI J hJ) T
  have hrun : ∀ s, U < s → s < U + 2 * ℓ / (v I - v J) → ∀ M, M ≠ I → disp v α M I s ≠ 0 := by
    obtain ⟨t, ht, h1, h2, h3⟩ := (hfreq.and_eventually (hnear.and ((htend _ _ hpos).and
      (hFl self_mem_nhdsWithin)))).exists
    have h3' : t < T := h3
    have hx : ((v I : ℝ) - v J) * (t - U) = disp v α J I t := by
      rw [h1, hUdef]
      have := mul_div_cancel₀ (disp v α J I T) hdJ.ne'
      linear_combination this
    have hopen := succ_open ht.2 (by rw [h1]; exact h2.ne')
    have hcont : ContinuousAt (fun x => U + x / ((v I : ℝ) - v J)) (disp v α J I t) := by
      fun_prop
    have hval : U + disp v α J I t / ((v I : ℝ) - v J) = t := by
      rw [← hx, mul_div_cancel_left₀ _ hdJ.ne', add_sub_cancel]
    refine fun s hs1 hs2 M hM => no_hit hv hℓ hℓ0 hℓ2 H hI hJ hU (x₁ := disp v α J I t)
      ⟨by rw [h1]; exact h2, ?_⟩ ?_ hs1 hs2 hM
    · have := mul_pos hdJ (sub_pos.2 h3')
      rw [h1]; linarith
    · have h4 : ∀ᶠ y in 𝓝 (U + disp v α J I t / ((v I : ℝ) - v J)), Succ v α J I y := by
        rwa [hval]
      exact hcont.eventually h4
  have hUT : U < T := by
    have := div_pos hpos hdJ
    linarith
  have heq : disp v α J I T = 2 * ℓ := by
    refine hle.eq_of_not_lt fun hlt => hrun T hUT ?_ L hL hT
    have := div_lt_div_of_pos_right hlt hdJ
    linarith
  refine ⟨J, hJ, heq, fun s hs M hM => hrun s ?_ ?_ M hM⟩
  · rw [hUdef, heq]; exact hs.1
  · rw [hUdef, heq, sub_add_cancel]; exact hs.2

/-- **Strictness of the baseline.** With at least three runners of different speeds, the arcs of
radius `1 / k` around the runners do not cover the circle at every time. -/
theorem not_covered (hv : Function.Injective v) (hcard : 3 ≤ Fintype.card ι) :
    ¬Covered v α (1 / Fintype.card ι) := by
  intro H
  have hk : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hcard
  set ℓ : ℝ := 1 / Fintype.card ι
  have hℓ : Fintype.card ι * ℓ = 1 := mul_one_div_cancel (by linarith)
  have hℓ0 : 0 < ℓ := one_div_pos.2 (by linarith)
  have hℓ2 : 2 * ℓ < 1 := by nlinarith
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  -- the fastest runner, and a time at which it is met
  obtain ⟨I, -, hmax⟩ := Finset.univ.exists_max_image v Finset.univ_nonempty
  have hI : ∀ j, j ≠ I → v j < v I := fun j hj =>
    lt_of_le_of_ne (hmax j (Finset.mem_univ _)) fun h => hj (hv h)
  obtain ⟨L, hL⟩ := exists_ne I
  set T := 0 - disp v α L I 0 / ((v I : ℝ) - v L)
  have hT : disp v α L I T = 0 := disp_last_collision (hI L hL) 0
  -- the runner behind
  obtain ⟨J, hJ, hJT, hJhit⟩ := behind hv hℓ hℓ0 hℓ2 H hI hL hT
  have hdJ : (0 : ℝ) < v I - v J := sub_pos.2 (by exact_mod_cast hI J hJ)
  set U := T - 2 * ℓ / ((v I : ℝ) - v J) with hUdef
  have hU : disp v α J I U = 0 := by
    have := disp_last_collision (α := α) (hI J hJ) T
    rwa [hJT] at this
  -- the runner ahead, from the reversed motion
  set β : ι → ℝ := fun i => -α i with hβ
  have hpos : ∀ i t, pos v β i (-t) = -pos v α i t := by
    intro i t; simp only [pos, hβ]; ring
  have hdisp : ∀ i j t, disp v β i j (-t) = disp v α j i t := by
    intro i j t; simp only [disp, hpos]; congr 1; ring
  have H' : Covered v β ℓ := by
    intro z t
    obtain ⟨i, hi⟩ := H (-z) (-t)
    refine ⟨i, ?_⟩
    have h1 := hpos i (-t)
    rw [neg_neg] at h1
    rw [h1, show z - -pos v α i (-t) = -(-z - pos v α i (-t)) by ring, AddCircle.coe_neg, norm_neg]
    exact hi
  obtain ⟨N, hN, hNU, hNhit⟩ := behind hv hℓ hℓ0 hℓ2 H' hI hJ
    (show disp v β J I (-U) = 0 by rw [hdisp]; exact disp_symm_zero hU)
  have hdN : (0 : ℝ) < v I - v N := sub_pos.2 (by exact_mod_cast hI N hN)
  set T' := U + 2 * ℓ / ((v I : ℝ) - v N) with hT'def
  have hT' : disp v α N I T' = 0 := by
    have := disp_last_collision (α := β) (hI N hN) (-U)
    rw [hNU, show -U - 2 * ℓ / ((v I : ℝ) - v N) = -T' by rw [hT'def]; ring, hdisp] at this
    exact disp_symm_zero this
  have hUT : U < T := by have := div_pos (by linarith : 0 < 2 * ℓ) hdJ; linarith
  have hUT' : U < T' := by have := div_pos (by linarith : 0 < 2 * ℓ) hdN; linarith
  rcases lt_trichotomy T T' with h | h | h
  · -- `L` meets `I` at the time `T`, before `N` does
    refine hNhit (-T) ⟨?_, by linarith⟩ L hL (by rw [hdisp]; exact disp_symm_zero hT)
    rw [hT'def] at h; linarith
  · -- the speeds of `J` and `N` agree
    have h1 : 2 * ℓ / ((v I : ℝ) - v J) = 2 * ℓ / ((v I : ℝ) - v N) := by linarith
    have h2 : (v I : ℝ) - v J = v I - v N := by
      rw [div_eq_div_iff hdJ.ne' hdN.ne'] at h1
      exact (mul_left_cancel₀ (by linarith : (2 * ℓ : ℝ) ≠ 0) h1).symm
    have h3 : J = N := hv (by exact_mod_cast (by linarith : (v J : ℝ) = v N))
    rw [← h3, hdisp, disp_symm_zero hU] at hNU
    linarith
  · -- `N` meets `I` at the time `T'`, while `J` is behind
    exact hJhit T' ⟨hUT', h⟩ N hN hT'

end

end Paper2
