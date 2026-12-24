module

public import Paper2UniformShift.Window
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic

/-! # The first unit window: sharpness of `√2 - 1` (Theorem 1.4 (ii)) -/

@[expose] public section
noncomputable section

namespace Paper2

open Set

section
variable {ι κ : Type*}

theorem L1_le {v α : ι → ℝ} {c : ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ i, ‖((v i * t + α i : ℝ) : UnitAddCircle)‖ ≤ c) : L1 v α ≤ c := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, by simp⟩⟩
  refine ciSup_le fun t => ?_
  obtain ⟨i, hi⟩ := h t t.2
  exact (ciInf_le (bddBelow_norm _) i).trans hi

theorem L1_reindex (e : κ ≃ ι) (v α : ι → ℝ) : L1 (v ∘ e) (α ∘ e) = L1 v α := by
  unfold L1
  congr 1; ext t
  exact e.iInf_congr fun i => rfl

end

/-- `m` consecutive intervals of length `w` cover `[0, mw]`. -/
theorem exists_tile {m : ℕ} (hm : 0 < m) {w x : ℝ} (hw : 0 < w) (h0 : 0 ≤ x) (h1 : x ≤ m * w) :
    ∃ j : Fin m, |x - (j + 1 / 2) * w| ≤ w / 2 := by
  by_cases hx : x = m * w
  · refine ⟨⟨m - 1, by omega⟩, ?_⟩
    have : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm]; simp
    simp only [this, hx]
    rw [abs_le]; constructor <;> linarith
  · have h2 : x / w < m := by rw [div_lt_iff₀ hw]; exact lt_of_le_of_ne h1 hx
    have h3 : 0 ≤ x / w := by positivity
    refine ⟨⟨⌊x / w⌋₊, (Nat.floor_lt h3).2 h2⟩, ?_⟩
    have h4 := Nat.floor_le h3
    have h5 := Nat.lt_floor_add_one (x / w)
    rw [le_div_iff₀ hw] at h4
    rw [div_lt_iff₀ hw] at h5
    simp only
    rw [abs_le]; constructor <;> linarith

/-- The width `w = (√2 - 1) / m`. -/
def wid (m : ℕ) : ℝ := (√2 - 1) / m

theorem one_lt_sqrt_two : 1 < √2 := by
  rw [Real.lt_sqrt zero_le_one]; norm_num

/-- The extremal phases of the sharpness proof. -/
def phase (m : ℕ) : Fin m ⊕ Fin m → ℝ
  | .inl j => -(1 - sq + (j + 1 / 2) * wid m)
  | .inr j => -((j + 1 / 2) * wid m)

/-- The extremal speeds `1` and `1/s = √2`. -/
def speed (m : ℕ) : Fin m ⊕ Fin m → ℝ
  | .inl _ => 1
  | .inr _ => √2

theorem norm_coe_le (x : ℝ) (n : ℤ) : ‖(x : UnitAddCircle)‖ ≤ |x - n| := by
  rw [UnitAddCircle.norm_eq]; exact round_le x n

/-- The slabs of the `2m` extremal runners cover `[0,1]`. -/
theorem extremal_cover {m : ℕ} (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i, ‖((speed m i * t + phase m i : ℝ) : UnitAddCircle)‖ ≤ wid m / 2 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : 0 < wid m := div_pos (by linarith [one_lt_sqrt_two]) hm'
  have hmw : m * wid m = √2 - 1 := by unfold wid; field_simp
  have h2 := two_sq
  have h3 : √2 * sq = 1 := by unfold sq; field_simp
  have h4 := one_lt_sqrt_two
  rcases le_total t (1 - sq) with h | h
  · obtain ⟨j, hj⟩ := exists_tile hm hw (x := √2 * t) (mul_nonneg (by linarith) ht.1)
      (by rw [hmw]; nlinarith)
    refine ⟨.inr j, (norm_coe_le _ 0).trans ?_⟩
    simpa [speed, phase, sub_eq_add_neg] using hj
  · rcases le_total t sq with h' | h'
    · obtain ⟨j, hj⟩ := exists_tile hm hw (x := t - (1 - sq)) (by linarith)
        (by rw [hmw]; linarith)
      refine ⟨.inl j, (norm_coe_le _ 0).trans ?_⟩
      convert hj using 2
      simp only [speed, phase]; push_cast; ring
    · obtain ⟨j, hj⟩ := exists_tile hm hw (x := √2 * t - 1) (by nlinarith)
        (by rw [hmw]; nlinarith [ht.2])
      refine ⟨.inr j, (norm_coe_le _ 1).trans ?_⟩
      convert hj using 2
      simp only [speed, phase]; push_cast; ring

/-- Equality holds for `2m` runners when speeds may repeat. -/
theorem window_attained {m : ℕ} (hm : 0 < m) :
    ((2 * m : ℕ) : ℝ) * L1 (speed m) (phase m) = √2 - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  apply le_antisymm
  · have h := L1_le (v := speed m) (α := phase m) (c := wid m / 2) fun t ht => extremal_cover hm ht
    calc ((2 * m : ℕ) : ℝ) * L1 (speed m) (phase m) ≤ ((2 * m : ℕ) : ℝ) * (wid m / 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = √2 - 1 := by unfold wid; push_cast; field_simp
  · have h := window_lower_bound (speed m) (phase m) fun i => by
      cases i
      · exact le_rfl
      · exact one_lt_sqrt_two.le
    convert h using 2
    simp [two_mul]

/-- Distinct speeds close to the extremal ones, with an optional extra runner. -/
def speed' (m : ℕ) (δ : ℝ) : Option (Fin m ⊕ Fin m) → ℝ
  | none => 5
  | some (.inl j) => 1 + δ * j
  | some (.inr j) => √2 + δ * j

def phase' (m : ℕ) : Option (Fin m ⊕ Fin m) → ℝ
  | none => 0
  | some i => phase m i

theorem speed'_injective {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (h : δ * m ≤ √2 - 1) :
    Function.Injective (speed' m δ) := by
  have h2 : √2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hj : ∀ j : Fin m, δ * j < √2 - 1 := fun j =>
    lt_of_lt_of_le (mul_lt_mul_of_pos_left (by exact_mod_cast j.2) hδ) h
  have hj0 : ∀ j : Fin m, 0 ≤ δ * (j : ℝ) := fun j => by positivity
  have hinj : ∀ i j : Fin m, δ * (i : ℝ) = δ * j → i = j := fun i j hij => by
    have := mul_left_cancel₀ hδ.ne' hij
    exact Fin.ext (by exact_mod_cast this)
  rintro (_ | i | i) (_ | j | j) hij <;> simp only [speed'] at hij
  · rfl
  · linarith [hj j]
  · linarith [hj j]
  · linarith [hj i]
  · rw [hinj i j (by linarith)]
  · linarith [hj i, hj0 j]
  · linarith [hj i]
  · linarith [hj j, hj0 i]
  · rw [hinj i j (by linarith)]

theorem one_le_speed' {m : ℕ} {δ : ℝ} (hδ : 0 < δ) (i) : 1 ≤ speed' m δ i := by
  have := one_lt_sqrt_two
  rcases i with _ | i | i <;> simp only [speed']
  · norm_num
  · have : 0 ≤ δ * (i : ℝ) := by positivity
    linarith
  · have : 0 ≤ δ * (i : ℝ) := by positivity
    linarith

theorem perturbed_cover {m : ℕ} (hm : 0 < m) {δ : ℝ} (hδ : 0 < δ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ i : Fin m ⊕ Fin m,
      ‖((speed' m δ (some i) * t + phase' m (some i) : ℝ) : UnitAddCircle)‖ ≤ wid m / 2 + δ * m := by
  obtain ⟨i, hi⟩ := extremal_cover hm ht
  refine ⟨i, ?_⟩
  obtain ⟨j, hj⟩ : ∃ j : Fin m, speed' m δ (some i) = speed m i + δ * j := by
    rcases i with j | j <;> exact ⟨j, rfl⟩
  have h1 : speed' m δ (some i) * t + phase' m (some i)
      = (speed m i * t + phase m i) + δ * j * t := by rw [hj]; simp only [phase']; ring
  rw [h1, AddCircle.coe_add]
  refine (norm_add_le _ _).trans (add_le_add hi ((norm_coe_le _ 0).trans ?_))
  have h2 : 0 ≤ δ * (j : ℝ) * t := mul_nonneg (by positivity) ht.1
  rw [Int.cast_zero, sub_zero, abs_of_nonneg h2]
  have h3 : δ * (j : ℝ) ≤ δ * m := mul_le_mul_of_nonneg_left (by exact_mod_cast j.2.le) hδ.le
  nlinarith [ht.2, ht.1, show 0 ≤ δ * (j : ℝ) by positivity]

/-- **Theorem 1.4 (ii), sharpness for even `k`.** Over distinct real speeds `v_i ≥ 1` and all phases
the infimum of `k L₁(v; α)` is `√2 - 1`. -/
theorem window_sharp_even {m : ℕ} (hm : 0 < m) :
    IsGLB {x : ℝ | ∃ v α : Fin (2 * m) → ℝ, Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧
      x = ((2 * m : ℕ) : ℝ) * L1 v α} (√2 - 1) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  constructor
  · rintro _ ⟨v, α, -, hv, rfl⟩
    simpa using window_lower_bound v α hv
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h4 := one_lt_sqrt_two
    set δ : ℝ := min ((√2 - 1) / m) (ε / (2 * m * m))
    have hδ : 0 < δ := lt_min (div_pos (by linarith) hm') (by positivity)
    have h1 : δ * m ≤ √2 - 1 := by
      have := min_le_left ((√2 - 1) / m) (ε / (2 * m * m))
      rwa [le_div_iff₀ hm'] at this
    have h2 : δ * (2 * m * m) ≤ ε := by
      have := min_le_right ((√2 - 1) / m) (ε / (2 * m * m))
      rwa [le_div_iff₀ (by positivity)] at this
    let e : Fin (2 * m) ≃ Fin m ⊕ Fin m := (finCongr (two_mul m)).trans finSumFinEquiv.symm
    refine (hb ⟨(speed' m δ ∘ some) ∘ e, (phase' m ∘ some) ∘ e,
      ((speed'_injective hδ h1).comp (Option.some_injective _)).comp e.injective,
      fun i => one_le_speed' hδ _, rfl⟩).trans ?_
    rw [L1_reindex]
    have h3 := L1_le (v := speed' m δ ∘ some) (α := phase' m ∘ some) fun t ht =>
      perturbed_cover hm hδ ht
    calc _ ≤ ((2 * m : ℕ) : ℝ) * (wid m / 2 + δ * m) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = √2 - 1 + δ * (2 * m * m) := by unfold wid; push_cast; field_simp
      _ ≤ √2 - 1 + ε := by linarith

/-- **Theorem 1.4 (ii), odd `k`.** For `k = 2m + 1` the infimum is at most
`(√2 - 1)(1 + 1/(2m))`. -/
theorem window_odd {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ∃ v α : Fin (2 * m + 1) → ℝ, Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧
      ((2 * m + 1 : ℕ) : ℝ) * L1 v α ≤ (√2 - 1) * (1 + 1 / (2 * m)) + ε := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h4 := one_lt_sqrt_two
  set δ : ℝ := min ((√2 - 1) / m) (ε / ((2 * m + 1) * m))
  have hδ : 0 < δ := lt_min (div_pos (by linarith) hm') (by positivity)
  have h1 : δ * m ≤ √2 - 1 := by
    have := min_le_left ((√2 - 1) / m) (ε / ((2 * m + 1) * m))
    rwa [le_div_iff₀ hm'] at this
  have h2 : δ * ((2 * m + 1) * m) ≤ ε := by
    have := min_le_right ((√2 - 1) / m) (ε / ((2 * m + 1) * m))
    rwa [le_div_iff₀ (by positivity)] at this
  let e : Fin (2 * m + 1) ≃ Option (Fin m ⊕ Fin m) :=
    Fintype.equivOfCardEq (by simp [two_mul])
  refine ⟨speed' m δ ∘ e, phase' m ∘ e, (speed'_injective hδ h1).comp e.injective,
      fun i => one_le_speed' hδ _, ?_⟩
  rw [L1_reindex]
  have h3 := L1_le (v := speed' m δ) (α := phase' m) fun t ht =>
    let ⟨i, hi⟩ := perturbed_cover hm hδ ht; ⟨some i, hi⟩
  calc _ ≤ ((2 * m + 1 : ℕ) : ℝ) * (wid m / 2 + δ * m) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (√2 - 1) * (1 + 1 / (2 * m)) + δ * ((2 * m + 1) * m) := by
        unfold wid; push_cast; field_simp
    _ ≤ _ := by linarith

/-- **Theorem 1.4 (ii), odd `k`.** Along `k = 2m + 1` the infima of `k L₁(v; α)` tend to
`√2 - 1`. -/
theorem window_odd_tendsto : Filter.Tendsto (fun m : ℕ => sInf {x : ℝ |
    ∃ v α : Fin (2 * m + 1) → ℝ, Function.Injective v ∧ (∀ i, 1 ≤ v i) ∧
      x = ((2 * m + 1 : ℕ) : ℝ) * L1 v α}) Filter.atTop (nhds (√2 - 1)) := by
  have hlow : ∀ m : ℕ, ∀ x ∈ {x : ℝ | ∃ v α : Fin (2 * m + 1) → ℝ, Function.Injective v ∧
      (∀ i, 1 ≤ v i) ∧ x = ((2 * m + 1 : ℕ) : ℝ) * L1 v α}, √2 - 1 ≤ x := by
    rintro m _ ⟨v, α, -, hv, rfl⟩
    simpa using window_lower_bound v α hv
  have hlim : Filter.Tendsto (fun m : ℕ => (√2 - 1) * (1 + 1 / (2 * (m : ℝ)))) Filter.atTop
      (nhds (√2 - 1)) := by
    have h : Filter.Tendsto (fun m : ℕ => (√2 - 1) * (1 + 1 / 2 * (1 / (m : ℝ)))) Filter.atTop
        (nhds ((√2 - 1) * (1 + 1 / 2 * 0))) :=
      ((tendsto_one_div_atTop_nhds_zero_nat.const_mul _).const_add _).const_mul _
    rw [mul_zero, add_zero, mul_one] at h
    refine h.congr fun m => ?_
    rw [one_div_mul_one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    obtain ⟨v, α, h1, h2, -⟩ := window_odd hm one_pos
    exact le_csInf ⟨_, v, α, h1, h2, rfl⟩ (hlow m)
  · filter_upwards [Filter.eventually_gt_atTop 0] with m hm
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨v, α, h1, h2, h3⟩ := window_odd hm hε
    exact (csInf_le ⟨_, hlow m⟩ ⟨v, α, h1, h2, rfl⟩).trans h3

end Paper2
