module

public import Paper3RiffordArrival.Defs
public import Mathlib.Topology.Connected.Basic
import Paper3RiffordArrival.Arrival
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Trains of intervals

Sections 2.1 and 2.4 of the manuscript. The time variable is `s = D t` with `D = k + 1`. The train of
parameter `p` and offset `ω` is the family of open intervals `ω + p (D j - 1, D j + 1)`, `j ∈ ℤ`. A runner
of speed `v` is within `1 / D` of its start exactly on the train of parameter `1 / v` and offset `0`.

Lemma 2.5 on connected components is stated twice: for an open interval contained in the union of the
trains, which is the form used later, and for connected components.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Set

/-- The train of parameter `p` and offset `ω`: the intervals `ω + p (D j - 1, D j + 1)`, `j ∈ ℤ`. -/
def train (D : ℕ) (p ω : ℝ) : Set ℝ :=
  {s | ∃ j : ℤ, ω + p * (D * j - 1) < s ∧ s < ω + p * (D * j + 1)}

/-! ### Good times and trains -/

/-- **(2.1).** At time `t = s / D` a runner of speed `v` is within `1 / D` of its start exactly when `s`
lies in its train. -/
theorem norm_lt_iff_mem_train {D : ℕ} (hD : 0 < D) {v : ℝ} (hv : 0 < v) (s : ℝ) :
    ‖((v * (s / D) : ℝ) : UnitAddCircle)‖ < 1 / (D : ℝ) ↔ s ∈ train D (1 / v) 0 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have key : ∀ j : ℤ, (0 + 1 / v * (D * j - 1) < s ∧ s < 0 + 1 / v * (D * j + 1)) ↔
      ((j : ℝ) - 1 / D < v * (s / D) ∧ v * (s / D) < j + 1 / D) := fun j => by
    rw [zero_add, zero_add, one_div_mul_eq_div, one_div_mul_eq_div, div_lt_iff₀ hv, lt_div_iff₀ hv,
      show (j : ℝ) - 1 / D = (D * j - 1) / D by field_simp,
      show (j : ℝ) + 1 / D = (D * j + 1) / D by field_simp, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right hD', div_lt_div_iff_of_pos_right hD', mul_comm v s]
  constructor
  · intro h
    rw [UnitAddCircle.norm_eq, abs_lt] at h
    exact ⟨round (v * (s / D)), (key _).mpr ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  · rintro ⟨j, hj⟩
    have := (key j).mp hj
    exact norm_coe_lt j this.1 this.2

variable {k : ℕ}

/-- The time `t = s / (k + 1)` is clear for all runners exactly when `s` lies in no train. -/
theorem clear_iff {v : Fin k → ℝ} (hv : ∀ i, 0 < v i) (s : ℝ) :
    Clear (1 / ((k : ℝ) + 1)) v (s / (k + 1)) ↔ ∀ i, s ∉ train (k + 1) (1 / v i) 0 := by
  refine forall_congr' fun i => ?_
  rw [← norm_lt_iff_mem_train k.succ_pos (hv i), not_lt]
  push_cast
  rfl

/-- The good values of `s = (k + 1) t`. The first of them is the number `T(v)` of the manuscript. -/
def goodValues (v : Fin k → ℝ) : Set ℝ := {s | 0 < s ∧ ∀ i, s ∉ train (k + 1) (1 / v i) 0}

theorem IsSpeeds.pos [NeZero k] {v : Fin k → ℝ} (h : IsSpeeds v) (i : Fin k) : 0 < v i :=
  h.1.trans_le (h.2.monotone (Fin.zero_le i))

theorem isGood_iff {v : Fin k → ℝ} (hv : ∀ i, 0 < v i) (s : ℝ) :
    IsGood v (s / (k + 1)) ↔ s ∈ goodValues v := by
  have : (0 : ℝ) < k + 1 := by positivity
  rw [IsGood, clear_iff hv, goodValues, mem_ofPred_eq, div_pos_iff_of_pos_right this]

theorem mem_arrivals_iff [NeZero k] {v : Fin k → ℝ} (hv : ∀ i, 0 < v i) (x : ℝ) :
    x ∈ arrivals v ↔ (k + 1) * (x / v 0) ∈ goodValues v := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  have h0 := hv 0
  rw [← isGood_iff hv, mul_div_cancel_left₀ _ h1.ne']
  constructor
  · rintro ⟨t, ht, rfl⟩
    rwa [mul_div_cancel_left₀ _ h0.ne']
  · exact fun h => ⟨_, h, by field_simp⟩

theorem mem_arrivals_of_goodValues [NeZero k] {v : Fin k → ℝ} (hv : ∀ i, 0 < v i) {s : ℝ}
    (h : s ∈ goodValues v) : v 0 * s / (k + 1) ∈ arrivals v := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  have h0 := hv 0
  rw [mem_arrivals_iff hv]
  convert h using 1
  field_simp

/-- The slowest train covers `(0, 1)`. -/
theorem mem_train_of_lt_one {D : ℕ} {p s : ℝ} (hs : 0 < s) (h : s < p) : s ∈ train D p 0 :=
  ⟨0, by push_cast; linarith, by push_cast; linarith⟩

/-- The slowest train leaves `[1, k]` free. -/
theorem not_mem_train_of_mem_Icc {s : ℝ} (hs : s ∈ Icc (1 : ℝ) k) : s ∉ train (k + 1) 1 0 := by
  rintro ⟨j, h1, h2⟩
  push_cast at h1 h2
  have hk : (0 : ℝ) < k := by linarith [hs.1, hs.2]
  rcases le_or_gt j 0 with hj | hj
  · have : (j : ℝ) ≤ 0 := by exact_mod_cast hj
    nlinarith [hs.1]
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith [hs.2]

/-- The slowest train covers `(k, k + 2)`. -/
theorem mem_train_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (k : ℝ) (k + 2)) : s ∈ train (k + 1) 1 0 :=
  ⟨1, by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩

/-- **The covering criterion.** With `v₁ = 1` and `X ≥ 1`, the first good value exceeds `X` exactly
when the trains cover `[1, X]`. -/
theorem lt_tau_iff_cover [NeZero k] {v : Fin k → ℝ} (hv : IsSpeeds v) (h0 : v 0 = 1) (X : ℝ) :
    ((X / (k + 1) : ℝ) : EReal) < tau v ↔ Icc 1 X ⊆ ⋃ i, train (k + 1) (1 / v i) 0 := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  constructor
  · intro h s hs
    by_contra hc
    rw [mem_iUnion, not_exists] at hc
    have := mem_arrivals_of_goodValues hv.pos (s := s) ⟨by linarith [hs.1], hc⟩
    rw [h0, one_mul] at this
    refine absurd (h.trans_le (iInf₂_le _ this)) (not_lt.mpr (EReal.coe_le_coe_iff.mpr ?_))
    exact div_le_div_of_nonneg_right hs.2 h1.le
  · intro h
    refine lt_tau hv.1 fun x hx => ?_
    rw [mem_arrivals_iff hv.pos, h0, div_one] at hx
    by_contra! hle
    rw [le_div_iff₀ h1, mul_comm] at hle
    rcases lt_or_ge ((k + 1) * x) 1 with hlt | hge
    · exact hx.2 0 (by rw [h0, div_one]; exact mem_train_of_lt_one hx.1 hlt)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (h ⟨hge, hle⟩)
      exact hx.2 i hi

/-- The same criterion for `T(v) ≥ X`: the trains cover `[1, X)`. -/
theorem le_tau_iff_cover [NeZero k] {v : Fin k → ℝ} (hv : IsSpeeds v) (h0 : v 0 = 1) (X : ℝ) :
    ((X / (k + 1) : ℝ) : EReal) ≤ tau v ↔ Ico 1 X ⊆ ⋃ i, train (k + 1) (1 / v i) 0 := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  constructor
  · intro h s hs
    by_contra hc
    rw [mem_iUnion, not_exists] at hc
    have := mem_arrivals_of_goodValues hv.pos (s := s) ⟨by linarith [hs.1], hc⟩
    rw [h0, one_mul] at this
    refine absurd (h.trans (iInf₂_le _ this)) (not_le.mpr (EReal.coe_lt_coe_iff.mpr ?_))
    exact div_lt_div_of_pos_right hs.2 h1
  · intro h
    refine le_tau fun x hx => ?_
    rw [mem_arrivals_iff hv.pos, h0, div_one] at hx
    by_contra! hle
    rw [lt_div_iff₀ h1, mul_comm] at hle
    rcases lt_or_ge ((k + 1) * x) 1 with hlt | hge
    · exact hx.2 0 (by rw [h0, div_one]; exact mem_train_of_lt_one hx.1 hlt)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp (h ⟨hge, hle⟩)
      exact hx.2 i hi

/-- **(2.2).** With `v₁ = 1`, the vector is late, that is `τ(v) > k / (k + 1)`, exactly when the trains
of `v₂, …, v_k` cover `[1, k]`. -/
theorem late_iff_cover [NeZero k] {v : Fin k → ℝ} (hv : IsSpeeds v) (h0 : v 0 = 1) :
    ((k / (k + 1) : ℝ) : EReal) < tau v ↔
      Icc (1 : ℝ) k ⊆ ⋃ i ∈ ({0}ᶜ : Set (Fin k)), train (k + 1) (1 / v i) 0 := by
  rw [lt_tau_iff_cover hv h0]
  refine forall₂_congr fun s hs => ?_
  simp only [mem_iUnion, mem_compl_iff, mem_singleton_iff, exists_prop]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, fun h => not_mem_train_of_mem_Icc hs ?_, hi⟩
    rwa [h, h0, div_one] at hi
  · exact fun ⟨i, _, hi⟩ => ⟨i, hi⟩

/-- If the trains of `v₂, …, v_k` miss a point of `[1, X)`, `X ≤ k`, then `T(v) < X`. -/
theorem tau_lt_of_uncovered [NeZero k] {v : Fin k → ℝ} (hv : IsSpeeds v) (h0 : v 0 = 1) {X s : ℝ}
    (hX : X ≤ k) (h1 : 1 ≤ s) (h2 : s < X) (h : ∀ i, i ≠ 0 → s ∉ train (k + 1) (1 / v i) 0) :
    tau v < ((X / (k + 1) : ℝ) : EReal) := by
  rw [← not_le, le_tau_iff_cover hv h0]
  intro hc
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hc ⟨h1, h2⟩)
  rcases eq_or_ne i 0 with rfl | hne
  · rw [h0, div_one] at hi
    exact not_mem_train_of_mem_Icc ⟨h1, h2.le.trans hX⟩ hi
  · exact h i hne hi

/-! ### Lemma 2.5: components -/

section Components

variable {D : ℕ} {p q r ω ω' ω'' a b : ℝ}

theorem not_mem_train_of_gap (hp : 0 < p) {j : ℤ} {s : ℝ} (h1 : ω + p * (D * j + 1) ≤ s)
    (h2 : s ≤ ω + p * (D * (j + 1) - 1)) : s ∉ train D p ω := by
  rintro ⟨i, h3, h4⟩
  have h5 : (D : ℝ) * j < D * i := by
    have := (lt_of_mul_lt_mul_left (a := p) (by linarith) hp.le : (D : ℝ) * j + 1 < D * i + 1)
    linarith
  have h6 : (D : ℝ) * i < D * (j + 1) := by
    have := (lt_of_mul_lt_mul_left (a := p) (by linarith) hp.le :
      (D : ℝ) * i - 1 < D * (j + 1) - 1)
    linarith
  have h7 : j < i := by exact_mod_cast lt_of_mul_lt_mul_left h5 D.cast_nonneg
  have h8 : i < j + 1 := by exact_mod_cast lt_of_mul_lt_mul_left h6 D.cast_nonneg
  omega

/-- The right end of an interval of a train lies in none of its intervals. -/
theorem right_not_mem_train (hD : 2 ≤ D) (hp : 0 < p) (j : ℤ) :
    ω + p * (D * j + 1) ∉ train D p ω := by
  have : (2 : ℝ) ≤ D := by exact_mod_cast hD
  exact not_mem_train_of_gap hp (j := j) le_rfl (by nlinarith)

/-- The left end of an interval of a train lies in none of its intervals. -/
theorem left_not_mem_train (hD : 2 ≤ D) (hp : 0 < p) (j : ℤ) :
    ω + p * (D * j - 1) ∉ train D p ω := by
  have : (2 : ℝ) ≤ D := by exact_mod_cast hD
  refine not_mem_train_of_gap hp (j := j - 1) ?_ ?_ <;> push_cast <;> nlinarith

theorem isOpen_train : IsOpen (train D p ω) := by
  have : train D p ω = ⋃ j : ℤ, Ioo (ω + p * (D * j - 1)) (ω + p * (D * j + 1)) := by
    ext s; simp [train]
  rw [this]
  exact isOpen_iUnion fun _ => isOpen_Ioo

/-- An open interval in one train has length at most `2p`. -/
theorem length_le_of_subset_train (hD : 2 ≤ D) (hp : 0 < p) (h : Ioo a b ⊆ train D p ω) :
    b - a ≤ 2 * p := by
  rcases le_or_gt b a with hab | hab
  · linarith
  obtain ⟨j, h1, h2⟩ := h (show (a + b) / 2 ∈ Ioo a b from ⟨by linarith, by linarith⟩)
  have h3 : b ≤ ω + p * (D * j + 1) := by
    by_contra! hc
    exact right_not_mem_train hD hp j (h ⟨by linarith, hc⟩)
  have h4 : ω + p * (D * j - 1) ≤ a := by
    by_contra! hc
    exact left_not_mem_train hD hp j (h ⟨hc, by linarith⟩)
  linarith

/-- To the right of an interval of the `p`-train, up to `b`, only the other set `W` is met, provided
that `W` contains no interval as long as a gap of the `p`-train. -/
theorem subset_right (hp : 0 < p) {W : Set ℝ}
    (hW : ∀ c d, Ioo c d ⊆ W → d - c < (D - 2) * p) (h : Ioo a b ⊆ train D p ω ∪ W) {j : ℤ}
    (ha : a ≤ ω + p * (D * j + 1)) : Ioo (ω + p * (D * j + 1)) b ⊆ W := by
  have h1 : Ioo (ω + p * (D * j + 1)) (min b (ω + p * (D * j + 1) + (D - 2) * p)) ⊆ W := by
    rintro s ⟨hs1, hs2⟩
    rw [lt_min_iff] at hs2
    refine (h ⟨by linarith, hs2.1⟩).resolve_left ?_
    exact not_mem_train_of_gap hp (j := j) hs1.le (by linarith [hs2.2])
  have h2 := hW _ _ h1
  rcases min_choice b (ω + p * (D * j + 1) + (D - 2) * p) with h3 | h3
  · rwa [h3] at h1
  · rw [h3] at h2; linarith

/-- The same to the left. -/
theorem subset_left (hp : 0 < p) {W : Set ℝ}
    (hW : ∀ c d, Ioo c d ⊆ W → d - c < (D - 2) * p) (h : Ioo a b ⊆ train D p ω ∪ W) {j : ℤ}
    (hb : ω + p * (D * j - 1) ≤ b) : Ioo a (ω + p * (D * j - 1)) ⊆ W := by
  have h1 : Ioo (max a (ω + p * (D * j - 1) - (D - 2) * p)) (ω + p * (D * j - 1)) ⊆ W := by
    rintro s ⟨hs1, hs2⟩
    rw [max_lt_iff] at hs1
    refine (h ⟨hs1.1, by linarith⟩).resolve_left ?_
    refine not_mem_train_of_gap hp (j := j - 1) ?_ ?_ <;> push_cast <;> linarith [hs1.2]
  have h2 := hW _ _ h1
  rcases max_choice a (ω + p * (D * j - 1) - (D - 2) * p) with h3 | h3
  · rwa [h3] at h1
  · rw [h3] at h2; linarith

/-- An open interval in the union of two trains: its length is at most `2q`, or it is at most
`2p + 4q`, and in the second case it is at most `2p + 2q` or `(D - 2) q < 2p`. -/
theorem length_cases (hD : 4 ≤ D) (hq : 0 < q) (hqp : q < p)
    (h : Ioo a b ⊆ train D p ω ∪ train D q ω') :
    b - a ≤ 2 * p + 2 * q ∨ b - a ≤ 2 * p + 4 * q ∧ (D - 2) * q < 2 * p := by
  have hp := hq.trans hqp
  have hD' : (4 : ℝ) ≤ D := by exact_mod_cast hD
  have hW : ∀ c d, Ioo c d ⊆ train D q ω' → d - c < (D - 2) * p := fun c d hc => by
    have := length_le_of_subset_train (by omega) hq hc
    nlinarith
  by_cases hx : ∃ x ∈ Ioo a b, x ∈ train D p ω
  · obtain ⟨x, hx, j, h1, h2⟩ := hx
    have h3 := length_le_of_subset_train (by omega) hq
      (subset_right hp hW h (j := j) (by linarith [hx.1]))
    have h4 := length_le_of_subset_train (by omega) hq
      (subset_left hp hW h (j := j) (by linarith [hx.2]))
    rcases le_or_gt b (ω + p * (D * j + 1)) with hb | hb
    · left; linarith
    rcases le_or_gt (ω + p * (D * j - 1)) a with ha | ha
    · left; linarith
    refine Or.inr ⟨by linarith, ?_⟩
    obtain ⟨m, hm1, hm2⟩ := (h ⟨by linarith [hx.1], hb⟩).resolve_left
      (right_not_mem_train (by omega) hp j)
    obtain ⟨l, hl1, hl2⟩ := (h ⟨ha, by linarith [hx.2]⟩).resolve_left
      (left_not_mem_train (by omega) hp j)
    have h5 : l < m := by
      by_contra! hc
      have h6 : (m : ℝ) ≤ l := by exact_mod_cast hc
      have h7 : q * (D * m) ≤ q * (D * l) := by gcongr
      nlinarith
    have h6 : (l : ℝ) + 1 ≤ m := by exact_mod_cast h5
    have h7 : q * (D * (l + 1)) ≤ q * (D * m) := by gcongr
    nlinarith
  · push Not at hx
    have := length_le_of_subset_train (by omega) hq fun s hs => (h hs).resolve_left (hx s hs)
    left; linarith

/-- For `D ≥ 4`, an open interval in the union of the trains of parameters `p > q` has length at most
`2p + 4q`. -/
theorem length_le_two (hD : 4 ≤ D) (hq : 0 < q) (hqp : q < p)
    (h : Ioo a b ⊆ train D p ω ∪ train D q ω') : b - a ≤ 2 * p + 4 * q := by
  rcases length_cases hD hq hqp h with h | h <;> linarith [h]

/-- **Lemma 2.5(a)** for open intervals. -/
theorem length_lt_two (hD : 6 ≤ D) (hq : 0 < q) (hqp : q < p)
    (h : Ioo a b ⊆ train D p ω ∪ train D q ω') : b - a < 4 * p := by
  have hD' : (6 : ℝ) ≤ D := by exact_mod_cast hD
  rcases length_cases (by omega) hq hqp h with h | ⟨h, h'⟩
  · linarith
  · nlinarith

/-- **Lemma 2.5(b)** for open intervals. -/
theorem length_lt_three (hD : 6 ≤ D) (hr : 0 < r) (hrq : r < q) (hqp : q < p)
    (h : Ioo a b ⊆ train D p ω ∪ (train D q ω' ∪ train D r ω'')) :
    b - a < 2 * p + 8 * q ∧ b - a < 10 * p := by
  have hq := hr.trans hrq
  have hp := hq.trans hqp
  have hD' : (6 : ℝ) ≤ D := by exact_mod_cast hD
  have hW : ∀ c d, Ioo c d ⊆ train D q ω' ∪ train D r ω'' → d - c < (D - 2) * p := fun c d hc => by
    have := length_lt_two hD hr hrq hc
    nlinarith
  suffices b - a < 2 * p + 8 * q from ⟨this, by linarith⟩
  by_cases hx : ∃ x ∈ Ioo a b, x ∈ train D p ω
  · obtain ⟨x, hx, j, h1, h2⟩ := hx
    have h3 := length_lt_two hD hr hrq (subset_right hp hW h (j := j) (by linarith [hx.1]))
    have h4 := length_lt_two hD hr hrq (subset_left hp hW h (j := j) (by linarith [hx.2]))
    linarith
  · push Not at hx
    have := length_lt_two hD hr hrq fun s hs => (h hs).resolve_left (hx s hs)
    linarith

/-- **Lemma 2.5(c).** If `p < 1` and the three trains cover a closed interval of length `D - 2`, then
`p > (D - 2) / 10`, `q > (D - 4) / 8`, and each train meets the interval. -/
theorem of_cover_three (hD : 6 ≤ D) (hr : 0 < r) (hrq : r < q) (hqp : q < p) (hp1 : p < 1) {c : ℝ}
    (h : Icc c (c + (D - 2)) ⊆ train D p ω ∪ (train D q ω' ∪ train D r ω'')) :
    ((D : ℝ) - 2) / 10 < p ∧ ((D : ℝ) - 4) / 8 < q ∧
      (Icc c (c + (D - 2)) ∩ train D p ω).Nonempty ∧ (Icc c (c + (D - 2)) ∩ train D q ω').Nonempty ∧
      (Icc c (c + (D - 2)) ∩ train D r ω'').Nonempty := by
  have hD' : (6 : ℝ) ≤ D := by exact_mod_cast hD
  obtain ⟨h1, h2⟩ := length_lt_three hD hr hrq hqp (Ioo_subset_Icc_self.trans h)
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩ <;> by_contra hc <;>
    rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty, disjoint_left] at hc
  · have := length_lt_two hD hr hrq fun s hs =>
      (h (Ioo_subset_Icc_self hs)).resolve_left (hc (Ioo_subset_Icc_self hs))
    linarith
  · have := length_lt_two (ω := ω) (ω' := ω'') hD hr (hrq.trans hqp) fun s hs =>
      (h (Ioo_subset_Icc_self hs)).imp_right fun h' => h'.resolve_left (hc (Ioo_subset_Icc_self hs))
    linarith
  · have := length_lt_two (ω := ω) (ω' := ω') hD (hr.trans hrq) hqp fun s hs =>
      (h (Ioo_subset_Icc_self hs)).imp_right fun h' => h'.resolve_right (hc (Ioo_subset_Icc_self hs))
    linarith

/-- If all open intervals inside an open set `U ⊆ ℝ` have length less than `L`, every connected
component of `U` is an open interval of length less than `L`. -/
theorem component_eq_Ioo {U : Set ℝ} (hU : IsOpen U) {L : ℝ}
    (h : ∀ c d, Ioo c d ⊆ U → d - c < L) {x : ℝ} (hx : x ∈ U) :
    ∃ c d, connectedComponentIn U x = Ioo c d ∧ d - c < L := by
  set C := connectedComponentIn U x with hC
  have hxC : x ∈ C := mem_connectedComponentIn hx
  have hCU : C ⊆ U := connectedComponentIn_subset U x
  have hpre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hopen : IsOpen C := hU.connectedComponentIn
  have hlen : ∀ y ∈ C, ∀ z ∈ C, z - y < L := fun y hy z hz =>
    h y z ((Ioo_subset_Icc_self.trans (hpre.Icc_subset hy hz)).trans hCU)
  have hb : BddBelow C := ⟨x - L, fun y hy => by linarith [hlen y hy x hxC]⟩
  have ha : BddAbove C := ⟨x + L, fun y hy => by linarith [hlen x hxC y hy]⟩
  have hsub : Ioo (sInf C) (sSup C) ⊆ C := IsConnected.Ioo_csInf_csSup_subset ⟨⟨x, hxC⟩, hpre⟩ hb ha
  refine ⟨sInf C, sSup C, subset_antisymm (fun y hy => ⟨?_, ?_⟩) hsub, h _ _ (hsub.trans hCU)⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hy
    have : y - ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [csInf_le hb this]
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y hy
    have : y + ε / 2 ∈ C := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
    linarith [le_csSup ha this]

/-- **Lemma 2.5(a).** For `D ≥ 6`, every connected component of the union of two trains of parameters
`p > q` is an open interval of length less than `4p`. -/
theorem component_two (hD : 6 ≤ D) (hq : 0 < q) (hqp : q < p) {x : ℝ}
    (hx : x ∈ train D p ω ∪ train D q ω') :
    ∃ c d, connectedComponentIn (train D p ω ∪ train D q ω') x = Ioo c d ∧ d - c < 4 * p :=
  component_eq_Ioo (isOpen_train.union isOpen_train) (fun _ _ => length_lt_two hD hq hqp) hx

/-- **Lemma 2.5(b).** For three trains of parameters `p > q > r` the length is less than `2p + 8q`, hence
less than `10p`. -/
theorem component_three (hD : 6 ≤ D) (hr : 0 < r) (hrq : r < q) (hqp : q < p) {x : ℝ}
    (hx : x ∈ train D p ω ∪ (train D q ω' ∪ train D r ω'')) :
    ∃ c d, connectedComponentIn (train D p ω ∪ (train D q ω' ∪ train D r ω'')) x = Ioo c d ∧
      d - c < 2 * p + 8 * q ∧ d - c < 10 * p := by
  obtain ⟨c, d, h, h'⟩ := component_eq_Ioo
    (isOpen_train.union (isOpen_train.union isOpen_train))
    (fun _ _ h => (length_lt_three hD hr hrq hqp h).1) hx
  exact ⟨c, d, h, h', by linarith⟩

end Components

end Paper3
