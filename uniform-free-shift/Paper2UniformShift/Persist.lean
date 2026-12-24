module

public import Paper2UniformShift.Equality
import Mathlib.Tactic

/-! # Persistence of adjacency in the equality case -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set Filter Topology

/-- A property that holds almost everywhere and one that holds near a point hold together
somewhere. -/
theorem exists_of_ae_of_eventually {P Q : ℝ → Prop} {a : ℝ} (hP : ∀ᵐ x, P x)
    (hQ : ∀ᶠ x in 𝓝 a, Q x) : ∃ x, P x ∧ Q x :=
  (Measure.dense_of_ae hP).inter_nhds_nonempty hQ

variable {ι : Type*} {v : ι → ℤ} {α : ι → ℝ} {ℓ : ℝ}

theorem back_eventually (z : ℝ) (i : ι) (t : ℝ) :
    ∀ᶠ z' in 𝓝[>] z, back v α z' i t = back v α z i t + (z' - z) := by
  have h : z < z + (1 - back v α z i t) := by linarith [back_lt_one (v := v) (α := α) z i t]
  filter_upwards [Ioo_mem_nhdsGT h] with z' hz'
  refine fract_eq_of ⌊z - pos v α i t⌋ ?_ ?_ (by linarith [hz'.2])
  · have := Int.floor_add_fract (z - pos v α i t)
    simp only [back]; linarith
  · linarith [hz'.1, back_nonneg (v := v) (α := α) z i t]

theorem back_lt_eventually (z : ℝ) (i : ι) (t c : ℝ) :
    ∀ᶠ z' in 𝓝[>] z, (back v α z' i t + c < ℓ ↔ back v α z i t + c < ℓ) := by
  by_cases h : back v α z i t + c < ℓ
  · have h' : z < z + (ℓ - c - back v α z i t) := by linarith
    filter_upwards [back_eventually z i t, Ioo_mem_nhdsGT h'] with z' h1 h2
    exact ⟨fun _ => h, fun _ => by rw [h1]; linarith [h2.2]⟩
  · filter_upwards [back_eventually z i t, self_mem_nhdsWithin] with z' h1 h2
    refine ⟨fun h3 => ?_, fun h3 => absurd h3 h⟩
    rw [h1] at h3
    have : z < z' := h2
    linarith

section
variable [Fintype ι]

/-- The windows are locally constant to the right. -/
theorem window_eventually (b z t : ℝ) : ∀ᶠ z' in 𝓝[>] z,
    win v α ℓ z' t = win v α ℓ z t ∧ joins v α ℓ b z' t = joins v α ℓ b z t := by
  have h1 : ∀ᶠ z' in 𝓝[>] z, ∀ i, (back v α z' i t + 0 < ℓ ↔ back v α z i t + 0 < ℓ) :=
    eventually_all.2 fun i => back_lt_eventually z i t 0
  have h2 : ∀ᶠ z' in 𝓝[>] z, ∀ e : ι × ι,
      (back v α z' e.2 t + disp v α e.1 e.2 t < ℓ ↔ back v α z e.2 t + disp v α e.1 e.2 t < ℓ) :=
    eventually_all.2 fun e => back_lt_eventually z e.2 t _
  filter_upwards [h1, h2] with z' h1 h2
  constructor
  · ext i; simpa [mem_win] using h1 i
  · ext e; rw [mem_joins, mem_joins, h2 e]

/-- An identity that holds for almost every window holds for every window. -/
theorem forall_window {b t : ℝ}
    (h : ∀ᵐ z ∂vol01, (joins v α ℓ b z t).card = (win v α ℓ z t).card - 1) (z : ℝ) :
    (joins v α ℓ b z t).card = (win v α ℓ z t).card - 1 := by
  have hback : ∀ i, back v α z i t = back v α (Int.fract z) i t := by
    intro i
    have : z - pos v α i t = Int.fract z - pos v α i t + (⌊z⌋ : ℤ) := by
      have := Int.floor_add_fract z; linarith
    simp only [back]; rw [this, Int.fract_add_intCast]
  have e1 : win v α ℓ z t = win v α ℓ (Int.fract z) t := by
    ext i; rw [mem_win, mem_win, hback]
  have e2 : joins v α ℓ b z t = joins v α ℓ b (Int.fract z) t := by
    ext e; rw [mem_joins, mem_joins, hback]
  rw [e1, e2]
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((window_eventually (v := v) (α := α) (ℓ := ℓ) b (Int.fract z) t).and
      (Ioo_mem_nhdsGT (Int.fract_lt_one z)))
  have h' : ∀ᵐ z, z ∈ I01 → (joins v α ℓ b z t).card = (win v α ℓ z t).card - 1 :=
    (ae_restrict_iff' measurableSet_Ico).1 h
  obtain ⟨z', hz', hz'u⟩ := (Measure.dense_of_ae h').exists_between hu
  obtain ⟨⟨h1, h2⟩, h3⟩ := hsub hz'u
  rw [← h1, ← h2]
  exact hz' ⟨(Int.fract_nonneg z).trans h3.1.le, h3.2⟩

/-- For almost every length and time, short consecutive pairs are exactly those pairs which are
consecutive when their displacement is `b`. -/
theorem ae_succ_iff (hv : Function.Injective v) (hℓ : Fintype.card ι * ℓ = 1) (hℓ0 : 0 < ℓ)
    (hℓ2 : 2 * ℓ < 1) (H : Covered v α ℓ) :
    ∀ᵐ b : ℝ, b ∈ Ioc ℓ (2 * ℓ) → ∀ᵐ t : ℝ, t ∈ I01 → ∀ p r, p ≠ r → disp v α p r t < ℓ →
      (Succ v α p r t ↔ Succ v α p r (joinTime v α b p r t)) := by
  filter_upwards [ae_joins_eq hv hℓ hℓ0 hℓ2 H] with b hb hbB
  filter_upwards [(ae_restrict_iff' measurableSet_Ico).1 (hb hbB), ae_regular (α := α) hv ℓ]
    with t ht hreg htI p r hpr hlt
  exact succ_iff_succ hv hℓ0 hbB.1 (hbB.2.trans_lt hℓ2) hreg (forall_window (ht htI)) hpr hlt

end

theorem disp_after {p r : ι} (hpr : v p ≠ v r) {t₀ x : ℝ} (h0 : disp v α p r t₀ = 0)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : disp v α p r (t₀ + x / (v r - v p)) = x := by
  have hd : (v r : ℝ) - v p ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpr.symm)
  refine fract_eq_of ⌊pos v α r t₀ - pos v α p t₀⌋ ?_ hx0 hx1
  have h1 := Int.floor_add_fract (pos v α r t₀ - pos v α p t₀)
  have h2 : ((v r : ℝ) - v p) * (x / (v r - v p)) = x := mul_div_cancel₀ _ hd
  simp only [disp, pos] at *
  linarith

theorem quasi_affine {d : ℝ} (hd : d ≠ 0) (c : ℝ) {P : ℝ → Prop} (h : ∀ᵐ t, P t) :
    ∀ᵐ x, P (c + x / d) := by
  have h1 : ∀ᵐ y, P (c + y) :=
    (measurePreserving_add_left volume c).quasiMeasurePreserving.ae h
  have h2 : QuasiMeasurePreserving (fun x : ℝ => d⁻¹ * x) volume volume :=
    ⟨by fun_prop, by
      rw [Real.map_volume_mul_left (inv_ne_zero hd)]
      exact Measure.smul_absolutelyContinuous⟩
  filter_upwards [h2.ae h1] with x hx
  rwa [div_eq_inv_mul]

section
variable [Fintype ι]

/-- After a collision at the time `1/2`, adjacency is almost everywhere constant while the
displacement runs through `(0, 2ℓ)`. -/
theorem persist_aux (hv : Function.Injective v) (hℓ : Fintype.card ι * ℓ = 1) (hℓ0 : 0 < ℓ)
    (hℓ2 : 2 * ℓ < 1) (H : Covered v α ℓ) {p r : ι} (hpr : p ≠ r)
    (h0 : disp v α p r (1 / 2) = 0) :
    ∃ R : Prop, ∀ᵐ x : ℝ, x ∈ Ioo 0 (2 * ℓ) → (Succ v α p r (1 / 2 + x / (v r - v p)) ↔ R) := by
  have hvv : v p ≠ v r := fun h => hpr (hv h)
  have hd : (v r : ℝ) - v p ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hvv.symm)
  have hd1 : 1 ≤ |(v r : ℝ) - v p| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hvv.symm)
  set C : ℝ → Prop := fun x => Succ v α p r (1 / 2 + x / (v r - v p)) with hC
  have key : ∀ᵐ b : ℝ, b ∈ Ioc ℓ (2 * ℓ) → ∀ᵐ x : ℝ, x ∈ Ioo 0 ℓ → (C x ↔ C b) := by
    filter_upwards [ae_succ_iff hv hℓ hℓ0 hℓ2 H] with b hb hbB
    filter_upwards [quasi_affine hd (1 / 2) (hb hbB)] with x hx hx0
    have hdx : disp v α p r (1 / 2 + x / (v r - v p)) = x :=
      disp_after hvv h0 hx0.1.le (by linarith [hx0.2])
    have habs : |x / ((v r : ℝ) - v p)| < 1 / 2 := by
      rw [abs_div, div_lt_iff₀ (by linarith), abs_of_pos hx0.1]
      nlinarith [hx0.2]
    rw [abs_lt] at habs
    have h1 := hx ⟨by linarith [habs.1], by linarith [habs.2]⟩ p r hpr (by rw [hdx]; exact hx0.2)
    rw [joinTime, hdx, show 1 / 2 + x / ((v r : ℝ) - v p) + (b - x) / (v r - v p)
      = 1 / 2 + b / (v r - v p) by ring] at h1
    exact h1
  obtain ⟨b₀, hb₀, hb₀B⟩ := (Measure.dense_of_ae key).exists_between (by linarith : ℓ < 2 * ℓ)
  have hb₀' : ∀ᵐ x : ℝ, x ∈ Ioo 0 ℓ → (C x ↔ C b₀) := hb₀ ⟨hb₀B.1, hb₀B.2.le⟩
  refine ⟨C b₀, ?_⟩
  have hne : ∀ᵐ x : ℝ, x ≠ ℓ := by simp [ae_iff]
  filter_upwards [hb₀', key, hne] with x h1 h2 h3 hx
  rcases lt_or_gt_of_ne h3 with h | h
  · exact h1 ⟨hx.1, h⟩
  · obtain ⟨y, hy, hyI⟩ := (Measure.dense_of_ae (hb₀'.and (h2 ⟨h, hx.2.le⟩))).exists_between hℓ0
    exact (hy.2 hyI).symm.trans (hy.1 hyI)

/-- **Persistence of adjacency.** After a collision of `p` and `r`, it is impossible that `r` is the
successor of `p` around one displacement in `(0, 2ℓ)` and is not around another. -/
theorem persist (hv : Function.Injective v) (hℓ : Fintype.card ι * ℓ = 1) (hℓ0 : 0 < ℓ)
    (hℓ2 : 2 * ℓ < 1) (H : Covered v α ℓ) {p r : ι} (hpr : p ≠ r) {t₀ : ℝ}
    (h0 : disp v α p r t₀ = 0) {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Ioo 0 (2 * ℓ)) (h₂ : x₂ ∈ Ioo 0 (2 * ℓ))
    (hT : ∀ᶠ x in 𝓝 x₁, Succ v α p r (t₀ + x / (v r - v p)))
    (hF : ∀ᶠ x in 𝓝 x₂, ¬Succ v α p r (t₀ + x / (v r - v p))) : False := by
  -- move the collision to the time `1 / 2`
  set β : ι → ℝ := fun i => α i + v i * (t₀ - 1 / 2) with hβ
  have hpos : ∀ i t, pos v β i t = pos v α i (t + (t₀ - 1 / 2)) := by
    intro i t; simp only [pos, hβ]; ring
  have hdisp : ∀ i j t, disp v β i j t = disp v α i j (t + (t₀ - 1 / 2)) := by
    intro i j t; simp only [disp, hpos]
  have hS : ∀ x, Succ v β p r (1 / 2 + x / (v r - v p)) ↔ Succ v α p r (t₀ + x / (v r - v p)) := by
    intro x
    simp only [Succ, hdisp]
    rw [show 1 / 2 + x / ((v r : ℝ) - v p) + (t₀ - 1 / 2) = t₀ + x / (v r - v p) by ring]
  obtain ⟨R, hR⟩ := persist_aux (α := β) hv hℓ hℓ0 hℓ2 (fun z t => by simpa only [hpos] using H z _)
    hpr (by rw [hdisp, add_sub_cancel, h0])
  simp only [hS] at hR
  obtain ⟨y₁, hy₁, hy₁', hy₁I⟩ := exists_of_ae_of_eventually hR (hT.and (Ioo_mem_nhds h₁.1 h₁.2))
  obtain ⟨y₂, hy₂, hy₂', hy₂I⟩ := exists_of_ae_of_eventually hR (hF.and (Ioo_mem_nhds h₂.1 h₂.2))
  exact hy₂' ((hy₂ hy₂I).2 ((hy₁ hy₁I).1 hy₁'))

end

end Paper2
