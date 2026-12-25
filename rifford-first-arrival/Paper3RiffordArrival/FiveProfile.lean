module

public import Paper3RiffordArrival.FiveSpeeds
public import Paper3RiffordArrival.RatioBounds
import Paper3RiffordArrival.Arrival
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# The five-speed profile

The rest of Theorem 1.1: late vectors with `v₅/v₁ = ρ` exist exactly for `5 < ρ < 1235/187`, the supremum of
`6 τ(v)` over the vectors with `v₅/v₁ = ρ` is `Φ(ρ)`, and it is attained if and only if `ρ ≥ 89167/14399`.
The upper bounds are in `FiveSpeeds.lean`. The lower bounds come from the five rows of Table 1. A row is
given by a chain and a closed matrix of ratio bounds (2.6) under which every step of the chain is a jump.
Lemma 2.2(a) then produces speeds with a prescribed ratio `v₅/v₁` and with an endpoint value as close as we
like to the supremum.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Set

/-! ### Chains forced by ratio bounds -/

/-- The bounds `vᵢ / vⱼ < Bᵢⱼ` imply that `p → q` is a jump. -/
def ForcedJump (B : Fin 5 → Fin 5 → ℚ) (p q : Endpoint 5) : Prop :=
  q.1 ≠ p.1 ∧ 0 < p.2 ∧ 7 ≤ q.2 ∧ q.2 % 6 = 1 ∧ B p.1 q.1 * (q.2 - 2) ≤ p.2 ∧ B q.1 p.1 * p.2 ≤ q.2

instance (B : Fin 5 → Fin 5 → ℚ) (p q : Endpoint 5) : Decidable (ForcedJump B p q) := by
  unfold ForcedJump; infer_instance

/-- The matrix `B` satisfies (2.6), orders the speeds, and forces the chain `(0, 1) :: l`. -/
def IsLateRow (B : Fin 5 → Fin 5 → ℚ) (l : List (Endpoint 5)) : Prop :=
  ((∀ i j, 0 < B i j) ∧ (∀ i, B i i = 1) ∧ (∀ i j m, B i m ≤ B i j * B j m) ∧
    ∀ i j, i ≠ j → 1 < B i j * B j i) ∧
  (∀ i j, i < j → B i j ≤ 1) ∧ List.IsChain (ForcedJump B) ((0, 1) :: l)

instance (B : Fin 5 → Fin 5 → ℚ) (l : List (Endpoint 5)) : Decidable (IsLateRow B l) := by
  unfold IsLateRow; infer_instance

variable {B : Fin 5 → Fin 5 → ℚ} {l : List (Endpoint 5)} {ρ X : ℝ}

theorem IsLateRow.isClosedBounds (h : IsLateRow B l) : IsClosedBounds fun i j => (B i j : ℝ) where
  pos i j := by exact_mod_cast h.1.1 i j
  diag i := by exact_mod_cast h.1.2.1 i
  tri i j m := by exact_mod_cast h.1.2.2.1 i j m
  cyc i j hij := by exact_mod_cast h.1.2.2.2 i j hij

theorem ForcedJump.realJump {v : Fin 5 → ℝ} (hv : ∀ i, 0 < v i)
    (hB : RatioBounds (fun i j => (B i j : ℝ)) v) {p q : Endpoint 5} (h : ForcedJump B p q) :
    RealJump v p q := by
  obtain ⟨hne, h0, h7, h6, h1, h2⟩ := h
  have h0' : (0 : ℝ) < p.2 := by exact_mod_cast h0
  have h7' : (7 : ℝ) ≤ q.2 := by exact_mod_cast h7
  have h1' : (B p.1 q.1 : ℝ) * (q.2 - 2) ≤ p.2 := by exact_mod_cast h1
  have h2' : (B q.1 p.1 : ℝ) * p.2 ≤ q.2 := by exact_mod_cast h2
  have h3 := (div_lt_iff₀ (hv q.1)).mp (hB p.1 q.1 hne.symm)
  have h4 := (div_lt_iff₀ (hv p.1)).mp (hB q.1 p.1 hne)
  refine ⟨hne, ⟨q.2 / 6, by omega, by omega⟩, ?_, ?_⟩
  · rw [Endpoint.value, div_lt_div_iff₀ (hv q.1) (hv p.1)]
    nlinarith [mul_lt_mul_of_pos_left h3 (show (0 : ℝ) < q.2 - 2 by linarith),
      mul_le_mul_of_nonneg_right h1' (hv q.1).le]
  · rw [Endpoint.value, Endpoint.value, div_lt_div_iff₀ (hv p.1) (hv q.1)]
    nlinarith [mul_lt_mul_of_pos_left h4 h0', mul_le_mul_of_nonneg_right h2' (hv p.1).le]

/-- Speeds prescribed on `K` within the bounds extend to a vector with the given chain. -/
theorem IsLateRow.exists_speeds (h : IsLateRow B l) {K : Finset (Fin 5)} (h0 : 0 ∈ K) {v : Fin 5 → ℝ}
    (hv : ∀ i ∈ K, 0 < v i) (hK : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → v i / v j < B i j) :
    ∃ w : Fin 5 → ℝ, IsSpeeds w ∧ (∀ i ∈ K, w i = v i) ∧ IsRealChain w l := by
  obtain ⟨w, h1, h2, h3⟩ := exists_extension h.isClosedBounds ⟨0, h0⟩ hv hK
  refine ⟨w, ⟨h2 0, fun i j hij => ?_⟩, h1, h.2.2.imp fun p q hpq => hpq.realJump h2 h3⟩
  have h4 := h3 i j hij.ne
  have h5 : (B i j : ℝ) ≤ 1 := by exact_mod_cast h.2.1 i j hij
  exact (div_lt_one (h2 j)).mp (h4.trans_le h5)

/-- The value of the last endpoint of a chain is at most `6 τ(v)`. -/
theorem chainEnd_le_tau {w : Fin 5 → ℝ} (hw : IsSpeeds w) (h0 : w 0 = 1) (h : IsRealChain w l) :
    (((chainEnd l).value w / 6 : ℝ) : EReal) ≤ tau w := by
  refine le_tau fun x hx => ?_
  rw [mem_arrivals_iff hw.pos, h0, div_one] at hx
  have := chainEnd_value_le h hx
  push_cast at this
  linarith

/-- Lemma 2.2(a) with `K = {1, 5}`: a row realizes every ratio `1/B₁₅ < ρ < B₅₁`. -/
theorem IsLateRow.exists_ratio (h : IsLateRow B l) (hρ : 0 < ρ) (h1 : 1 < B 0 4 * ρ) (h2 : ρ < B 4 0) :
    ∃ w : Fin 5 → ℝ, IsSpeeds w ∧ w 0 = 1 ∧ w 4 = ρ ∧
      (((chainEnd l).value w / 6 : ℝ) : EReal) ≤ tau w := by
  obtain ⟨w, h3, h4, h5⟩ := h.exists_speeds (K := {0, 4}) (by simp) (v := fun i => if i = 0 then 1 else ρ)
    (by simp [hρ]) (by
      have h6 : ρ⁻¹ < B 0 4 := (inv_lt_iff_one_lt_mul₀ hρ).mpr h1
      simp [h2, h6])
  have h6 : w 0 = 1 := by simpa using h4 0 (by simp)
  exact ⟨w, h3, h6, by simpa using h4 4 (by simp), chainEnd_le_tau h3 h6 h5⟩

/-- Lemma 2.2(a) with `K = {1, i, 5}`: at the ratio `ρ` a row with last endpoint `(i, u)`, `1 < i < 5`, has
endpoint values above every `X < min (u B₁ᵢ, u B₅ᵢ / ρ)`. -/
theorem IsLateRow.exists_value_gt (h : IsLateRow B l) (hρ : 0 < ρ) (h1 : 1 < B 0 4 * ρ) (h2 : ρ < B 4 0)
    (hi : (chainEnd l).1 ≠ 0) (hi' : (chainEnd l).1 ≠ 4) (hX : 0 < X)
    (h3 : X < (chainEnd l).2 * B 0 (chainEnd l).1) (h4 : X * ρ < (chainEnd l).2 * B 4 (chainEnd l).1) :
    ∃ w : Fin 5 → ℝ, IsSpeeds w ∧ w 0 = 1 ∧ w 4 = ρ ∧ ((X / 6 : ℝ) : EReal) < tau w := by
  have hB := h.isClosedBounds
  obtain ⟨⟨i, u⟩, hp⟩ : ∃ p, chainEnd l = p := ⟨_, rfl⟩
  simp only [hp] at hi hi' h3 h4
  have p0 := hB.pos 0 i
  have p1 := hB.pos 4 i
  have p2 := hB.pos i 0
  have p3 := hB.pos i 4
  have c0 := hB.cyc 0 i hi.symm
  have c1 := hB.cyc 4 i hi'.symm
  have t0 := hB.tri 0 i 4
  have t1 := hB.tri 4 i 0
  have hu : (0 : ℝ) < u := pos_of_mul_pos_left (hX.trans h3) p0.le
  obtain ⟨x, hx, hx'⟩ : ∃ x : ℝ, max (1 / (B 0 i : ℝ)) (ρ / B 4 i) < x ∧
      x < min (min (B i 0 : ℝ) (B i 4 * ρ)) (u / X) := by
    refine exists_between ?_
    refine max_lt (lt_min (lt_min ?_ ?_) ?_) (lt_min (lt_min ?_ ?_) ?_)
    · rw [div_lt_iff₀ p0]; linarith
    · rw [div_lt_iff₀ p0]; nlinarith
    · rw [div_lt_div_iff₀ p0 hX]; linarith
    · rw [div_lt_iff₀ p1]; linarith
    · rw [div_lt_iff₀ p1]; nlinarith
    · rw [div_lt_div_iff₀ p1 hX]; linarith
  simp only [max_lt_iff, lt_min_iff] at hx hx'
  have hx0 : 0 < x := (one_div_pos.mpr p0).trans hx.1
  obtain ⟨w, h5, h6, h7⟩ := h.exists_speeds (K := {0, i, 4}) (by simp)
    (v := fun j => if j = 0 then 1 else if j = 4 then ρ else x)
    (by simp [hρ, hi, hi', hx0]) (by
      have e1 : 1 / ρ < B 0 4 := by rw [div_lt_iff₀ hρ]; exact h1
      have e2 : 1 / x < B 0 i := by
        rw [div_lt_iff₀ hx0]; have := (div_lt_iff₀ p0).mp hx.1; linarith
      have e3 : ρ / x < B 4 i := by
        rw [div_lt_iff₀ hx0]; have := (div_lt_iff₀ p1).mp hx.2; linarith
      have e4 : x / ρ < B i 4 := by rw [div_lt_iff₀ hρ]; exact hx'.1.2
      have e5 := hx'.1.1
      intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      exacts [absurd rfl hab, by simpa [hi, hi'] using e2, by simpa using e1,
        by simpa [hi, hi'] using e5, absurd rfl hab, by simpa [hi, hi'] using e4, by simpa using h2,
        by simpa [hi, hi'] using e3, absurd rfl hab])
  have h8 : w 0 = 1 := by simpa using h6 0 (by simp)
  have h9 : w i = x := by simpa [hi, hi'] using h6 i (by simp)
  refine ⟨w, h5, h8, by simpa using h6 4 (by simp), lt_of_lt_of_le ?_ (chainEnd_le_tau h5 h8 h7)⟩
  rw [EReal.coe_lt_coe_iff, hp, Endpoint.value, h9]
  have : X < u / x := by
    rw [lt_div_iff₀ hx0]; have := (lt_div_iff₀ hX).mp hx'.2; linarith
  linarith

/-! ### The rows of Table 1 -/

/-- The matrix of row 1 of Table 1, `(ρ₋, ρ₊) = (5, 1235/187)`, last endpoint `(1, 7)`. -/
def lateBounds1 : Fin 5 → Fin 5 → ℚ :=
  ![![1, 4693/10285, 19/55, 247/935, 1/5],
    ![845/289, 1, 13/17, 169/289, 2197/4913],
    ![65/17, 247/187, 1, 13/17, 169/289],
    ![5, 19/11, 25/19, 1, 13/17],
    ![1235/187, 4693/2057, 19/11, 247/187, 1]]

/-- The chain of row 1, after `(0, 1)`. -/
def lateChain1 : List (Endpoint 5) :=
  [(4, 7), (3, 7), (2, 7), (1, 7), (3, 13), (4, 19), (2, 13), (3, 19), (1, 13), (2, 19), (3, 25),
    (0, 7)]

theorem isLateRow1 : IsLateRow lateBounds1 lateChain1 := by decide +kernel

/-- The matrix of row 2, `(5, 5239/935)`, last endpoint `(3, 25)`, `c_* = 95/11`, `d_* = 475/11`. -/
def lateBounds2 : Fin 5 → Fin 5 → ℚ :=
  ![![1, 7/17, 19/55, 49/187, 1/5],
    ![13/5, 1, 1729/2057, 7/11, 91/187],
    ![5239/1615, 403/323, 1, 13/17, 169/289],
    ![403/95, 31/19, 247/187, 1, 13/17],
    ![5239/935, 403/187, 19/11, 247/187, 1]]

/-- The chain of row 2, after `(0, 1)`. -/
def lateChain2 : List (Endpoint 5) :=
  [(4, 7), (3, 7), (2, 7), (1, 7), (3, 13), (4, 19), (2, 13), (3, 19), (1, 13), (0, 7), (1, 19),
    (3, 31), (2, 25)]

theorem isLateRow2 : IsLateRow lateBounds2 lateChain2 := by decide +kernel

/-- The matrix of row 3, `(493/91, 7657/1309)`, last endpoint `(2, 19)`, `c_* = 2527/319`, `d_* = 89167/2057`. -/
def lateBounds3 : Fin 5 → Fin 5 → ℚ :=
  ![![1, 133/319, 1729/5423, 7/29, 91/493],
    ![13/5, 1, 4693/5797, 19/31, 247/527],
    ![403/119, 247/187, 1, 13/17, 169/289],
    ![31/7, 19/11, 247/187, 1, 13/17],
    ![7657/1309, 4693/2057, 19/11, 247/187, 1]]

/-- The chain of row 3, after `(0, 1)`. -/
def lateChain3 : List (Endpoint 5) :=
  [(4, 7), (3, 7), (2, 7), (1, 7), (3, 13), (4, 19), (2, 13), (3, 19), (1, 13), (0, 7), (3, 31),
    (1, 19)]

theorem isLateRow3 : IsLateRow lateBounds3 lateChain3 := by decide +kernel

/-- The matrix of row 4, `(493/91, 89167/14399)`, last endpoint `(2, 19)`, `c_* = 133/17`, `d_* = 89167/2057`. -/
def lateBounds4 : Fin 5 → Fin 5 → ℚ :=
  ![![1, 7/17, 1729/5423, 22477/92191, 91/493],
    ![19/7, 1, 247/319, 3211/5423, 13/29],
    ![4693/1309, 247/187, 1, 13/17, 169/289],
    ![361/77, 19/11, 247/187, 1, 13/17],
    ![89167/14399, 4693/2057, 19/11, 247/187, 1]]

/-- The chain of row 4, after `(0, 1)`. -/
def lateChain4 : List (Endpoint 5) :=
  [(4, 7), (3, 7), (2, 7), (1, 7), (3, 13), (4, 19), (2, 13), (3, 19), (1, 13), (4, 31), (0, 7),
    (1, 19)]

theorem isLateRow4 : IsLateRow lateBounds4 lateChain4 := by decide +kernel

/-- The matrix of row 5, `(85/13, 361/55)`, last endpoint `(5, 49)`, `d_* = 49`. -/
def lateBounds5 : Fin 5 → Fin 5 → ℚ :=
  ![![1, 19/55, 247/935, 1/5, 13/85],
    ![247/85, 1, 13/17, 247/425, 3211/7225],
    ![19/5, 361/275, 1, 19/25, 247/425],
    ![4693/935, 19/11, 247/187, 1, 13/17],
    ![361/55, 6859/3025, 19/11, 361/275, 1]]

/-- The chain of row 5, after `(0, 1)`. -/
def lateChain5 : List (Endpoint 5) :=
  [(3, 7), (2, 7), (1, 7), (3, 13), (4, 19), (2, 13), (3, 19), (1, 13), (2, 19), (0, 7), (3, 37),
    (4, 49)]

theorem isLateRow5 : IsLateRow lateBounds5 lateChain5 := by decide +kernel

/-! ### The rest of Theorem 1.1 -/

/-- For `1235/187 > ρ ≥ 89167/14399` the value `Φ(ρ)` is reached, by row 1 or by row 5. -/
theorem exists_profile_le_tau (h1 : 89167 / 14399 ≤ ρ) (h2 : ρ < 1235 / 187) :
    ∃ w : Fin 5 → ℝ, IsSpeeds w ∧ w 0 = 1 ∧ w 4 = ρ ∧
      ((fiveProfile ρ / 6 : ℝ) : EReal) ≤ tau w := by
  have hρ : 0 < ρ := by linarith
  by_cases h : 85 / 13 < ρ ∧ ρ < 361 / 55
  · obtain ⟨w, h3, h4, h5, h6⟩ := isLateRow5.exists_ratio hρ
      (by norm_num [lateBounds5]; linarith [h.1]) (by norm_num [lateBounds5]; exact h.2)
    refine ⟨w, h3, h4, h5, le_trans (EReal.coe_le_coe_iff.mpr ?_) h6⟩
    have e1 : (chainEnd lateChain5).value w = 49 / ρ := by
      rw [show chainEnd lateChain5 = (4, 49) by decide +kernel, Endpoint.value, h5]; norm_num
    rw [e1, fiveProfile, ite_eq_right (by linarith), ite_eq_right (by linarith),
      ite_eq_right (by linarith [h.1]), ite_eq_left h]
  · obtain ⟨w, h3, h4, h5, h6⟩ := isLateRow1.exists_ratio hρ
      (by norm_num [lateBounds1]; linarith) (by norm_num [lateBounds1]; exact h2)
    refine ⟨w, h3, h4, h5, le_trans (EReal.coe_le_coe_iff.mpr ?_) h6⟩
    have e1 : (chainEnd lateChain1).value w = 7 := by
      rw [show chainEnd lateChain1 = (0, 7) by decide +kernel, Endpoint.value, h4]; norm_num
    rw [e1, fiveProfile, ite_eq_right (by linarith), ite_eq_right (by linarith)]
    rcases h1.eq_or_lt with h7 | h7
    · rw [ite_eq_left h7.ge, ← h7]; norm_num
    · rw [ite_eq_right (by linarith), ite_eq_right h]

/-- For `5 < ρ < 89167/14399` there are speeds with `6 τ` above any given `X < Φ(ρ)`, by rows 2, 3, 4. -/
theorem exists_lt_tau (h1 : 5 < ρ) (h2 : ρ < 89167 / 14399) (hX : 0 < X) (h : X < fiveProfile ρ) :
    ∃ w : Fin 5 → ℝ, IsSpeeds w ∧ w 0 = 1 ∧ w 4 = ρ ∧ ((X / 6 : ℝ) : EReal) < tau w := by
  have hρ : 0 < ρ := by linarith
  have c2 : chainEnd lateChain2 = (2, 25) := by decide +kernel
  have c3 : chainEnd lateChain3 = (1, 19) := by decide +kernel
  have c4 : chainEnd lateChain4 = (1, 19) := by decide +kernel
  have row3 : 493 / 91 < ρ → ρ < 7657 / 1309 → X < 2527 / 319 → X * ρ < 89167 / 2057 →
      ∃ w : Fin 5 → ℝ, IsSpeeds w ∧ w 0 = 1 ∧ w 4 = ρ ∧ ((X / 6 : ℝ) : EReal) < tau w := by
    intro h3 h4 h5 h6
    refine isLateRow3.exists_value_gt hρ ?_ ?_ (by rw [c3]; decide) (by rw [c3]; decide) hX ?_ ?_ <;>
      norm_num [lateBounds3, c3] <;> linarith
  unfold fiveProfile at h
  split_ifs at h with h3 h4 h5
  · have h6 : X * ρ < 475 / 11 := by
      rw [lt_div_iff₀ (by positivity)] at h; linarith
    refine isLateRow2.exists_value_gt hρ ?_ ?_ (by rw [c2]; decide) (by rw [c2]; decide) hX ?_ ?_ <;>
      norm_num [lateBounds2, c2] <;> first | linarith | nlinarith
  · exact row3 (by linarith) (by linarith) h (by nlinarith)
  · have h6 : X * ρ < 89167 / 2057 := by
      rw [lt_div_iff₀ (by positivity)] at h; linarith
    by_cases h7 : ρ ≤ 4693 / 847
    · exact row3 (by linarith) (by linarith) (by nlinarith) h6
    · refine isLateRow4.exists_value_gt hρ ?_ ?_ (by rw [c4]; decide) (by rw [c4]; decide) hX ?_ ?_ <;>
        norm_num [lateBounds4, c4] <;> first | linarith | nlinarith
  · exact absurd h2.le h5
  · exact absurd h2.le h5

/-- **Theorem 1.1, the range (1.2).** A vector with `τ(v) > 5/6` and `v₅/v₁ = ρ` exists if and only if
`5 < ρ < 1235/187`. -/
theorem exists_late_iff : (∃ v : Fin 5 → ℝ, IsSpeeds v ∧ v 4 / v 0 = ρ ∧ ((5 / 6 : ℝ) : EReal) < tau v) ↔
    5 < ρ ∧ ρ < 1235 / 187 := by
  constructor
  · rintro ⟨v, hv, rfl, h⟩
    exact ratio_of_late hv h
  · rintro ⟨h1, h2⟩
    obtain ⟨w, h3, h4, h5, h6⟩ := isLateRow1.exists_ratio (by linarith)
      (by norm_num [lateBounds1]; linarith) (by norm_num [lateBounds1]; exact h2)
    refine ⟨w, h3, by rw [h4, h5, div_one], lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr ?_) h6⟩
    rw [show chainEnd lateChain1 = (0, 7) by decide +kernel, Endpoint.value, h4]
    norm_num

/-- **Theorem 1.1, the profile (1.3).** For `5 < ρ < 1235/187` the supremum of `τ(v)` over all `v` with
`v₅/v₁ = ρ` is `Φ(ρ)/6`. -/
theorem iSup_tau_eq_profile (h1 : 5 < ρ) (h2 : ρ < 1235 / 187) :
    ⨆ (v : Fin 5 → ℝ) (_ : IsSpeeds v ∧ v 4 / v 0 = ρ), tau v = ((fiveProfile ρ / 6 : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le ?_) ?_
  · rintro v ⟨hv, rfl⟩
    exact tau_le_profile hv h1
  · by_cases h : 89167 / 14399 ≤ ρ
    · obtain ⟨w, h3, h4, h5, h6⟩ := exists_profile_le_tau h h2
      exact h6.trans (le_iSup₂ (f := fun (v : Fin 5 → ℝ) (_ : IsSpeeds v ∧ v 4 / v 0 = ρ) => tau v) w
        ⟨h3, by rw [h4, h5, div_one]⟩)
    · by_contra! hlt
      obtain ⟨X, h3, h4⟩ := EReal.lt_iff_exists_real_btwn.mp hlt
      have h5 := EReal.coe_lt_coe_iff.mp h4
      have h6 := seven_le_fiveProfile (show 0 < ρ by linarith)
      obtain ⟨w, h7, h8, h9, h10⟩ := exists_lt_tau h1 (not_le.mp h) (X := max (6 * X) 1) (by positivity)
        (max_lt (by linarith) (by linarith))
      have h11 := le_iSup₂ (f := fun (v : Fin 5 → ℝ) (_ : IsSpeeds v ∧ v 4 / v 0 = ρ) => tau v) w
        ⟨h7, by rw [h8, h9, div_one]⟩
      have h12 := EReal.coe_lt_coe_iff.mp ((h10.trans_le h11).trans h3)
      linarith [le_max_left (6 * X) 1]

/-- **Theorem 1.1, attainment.** For `5 < ρ < 1235/187` the supremum `Φ(ρ)/6` is attained if and only if
`ρ ≥ 89167/14399`. -/
theorem profile_attained_iff (h1 : 5 < ρ) (h2 : ρ < 1235 / 187) :
    (∃ v : Fin 5 → ℝ, IsSpeeds v ∧ v 4 / v 0 = ρ ∧ tau v = ((fiveProfile ρ / 6 : ℝ) : EReal)) ↔
      89167 / 14399 ≤ ρ := by
  constructor
  · rintro ⟨v, hv, rfl, h⟩
    by_contra! hlt
    exact (tau_lt_profile hv h1 hlt).ne h
  · intro h
    obtain ⟨w, h3, h4, h5, h6⟩ := exists_profile_le_tau h h2
    have h7 : w 4 / w 0 = ρ := by rw [h4, h5, div_one]
    exact ⟨w, h3, h7, le_antisymm (h7 ▸ tau_le_profile h3 (h7.symm ▸ h1)) h6⟩

end Paper3
