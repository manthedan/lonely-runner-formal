module

public import Paper3RiffordArrival.Chain
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Filter.AtTopBot.Defs
import Paper3RiffordArrival.Arrival
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bonfioli's family for eight speeds

Section 6, the discussion before Problem 6.2. The first seven speeds are clear of the integers at only
four times of the first lap, and at each of them the eighth runner is at its starting point, whatever
the multiplier `j` of its speed. After the first lap the seven runners are clear again on the interval
`[328000, 331250] / 289251`, which gives the exact first arrival for every `j ≥ 1`.
-/

@[expose] public section
noncomputable section

namespace Paper3

/-- The first seven speeds. -/
def slow7 : Fin 7 → ℕ := ![100000, 283329, 369499, 462079, 514224, 642780, 803475]

/-- Bonfioli's family `v(j)`. -/
def bonfioli (j : ℕ) : Fin 8 → ℕ :=
  ![100000, 283329, 369499, 462079, 514224, 642780, 803475, 5785020 * j]

theorem slow7_pos : ∀ i, 0 < slow7 i := by decide +kernel

/-! ### The first seven runners -/

/-- A chain whose first jump is allowed to start at the left end of the next interval. It bounds every
clear time that is strictly after its first endpoint. -/
theorem chain_le_of_lt {t : ℝ} (hc : Clear (1 / ((9 : ℕ) : ℝ)) (fun i => (slow7 i : ℝ)) t)
    {p q : Endpoint 7} (l : List (Endpoint 7)) (h1 : 9 < q.2 ∧ q.2 % 9 = 1)
    (h2 : (q.2 - 2) * slow7 p.1 ≤ p.2 * slow7 q.1) (h : List.IsChain (Jump 9 slow7) (q :: l))
    (ht : p.time 9 slow7 < t) :
    ((q :: l).getLast (List.cons_ne_nil q l)).time 9 slow7 ≤ t := by
  refine chain_le (by norm_num) slow7_pos hc h
    (step (by norm_num) slow7_pos h1.1 h1.2 hc (lt_of_le_of_lt ?_ ht))
  have h4 : (0 : ℝ) < slow7 q.1 := by exact_mod_cast slow7_pos q.1
  have h5 : (0 : ℝ) < slow7 p.1 := by exact_mod_cast slow7_pos p.1
  have h6 : ((q.2 - 2 : ℕ) : ℝ) * slow7 p.1 ≤ p.2 * slow7 q.1 := by exact_mod_cast h2
  rw [Endpoint.time, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The first seven runners are clear only at four times before `328000 / 289251` laps. -/
theorem slow7_times {t : ℝ} (ht : 0 < t) (hc : Clear (1 / 9) (fun i => (slow7 i : ℝ)) t) :
    100000 * t = 40000 / 289251 ∨ 100000 * t = 50000 / 289251 ∨
      100000 * t = 140000 / 289251 ∨ 100000 * t = 175000 / 289251 ∨
      328000 / 289251 ≤ 100000 * t := by
  have hc' : Clear (1 / ((9 : ℕ) : ℝ)) (fun i => (slow7 i : ℝ)) t := by simpa using hc
  have e1 : Endpoint.time 9 slow7 (6, 10) = 10 / ((9 : ℕ) * (803475 : ℕ)) := rfl
  have e2 : Endpoint.time 9 slow7 (5, 10) = 10 / ((9 : ℕ) * (642780 : ℕ)) := rfl
  have e3 : Endpoint.time 9 slow7 (5, 28) = 28 / ((9 : ℕ) * (642780 : ℕ)) := rfl
  have e4 : Endpoint.time 9 slow7 (4, 28) = 28 / ((9 : ℕ) * (514224 : ℕ)) := rfl
  have e5 : Endpoint.time 9 slow7 (6, 82) = 82 / ((9 : ℕ) * (803475 : ℕ)) := rfl
  have h1 : Endpoint.time 9 slow7 (6, 10) ≤ t :=
    chain_le (l := [(6, 10)]) (by norm_num) slow7_pos hc' (by decide +kernel)
      (first_endpoint (by norm_num) slow7_pos 0 ht hc')
  rcases h1.eq_or_lt with h1 | h1
  · left; rw [← h1, e1]; norm_num
  have h2 := chain_le_of_lt hc' (q := (5, 10)) [] (by decide) (by decide +kernel)
    (by decide +kernel) h1
  rcases h2.eq_or_lt with h2 | h2
  · right; left; rw [← h2, List.getLast_singleton, e2]; norm_num
  have h3 := chain_le_of_lt hc' (q := (4, 10))
    [(3, 10), (6, 19), (2, 10), (5, 19), (1, 10), (4, 19), (3, 19), (5, 28)] (by decide)
    (by decide +kernel) (by decide +kernel) h2
  replace h3 : Endpoint.time 9 slow7 (5, 28) ≤ t := h3
  rcases h3.eq_or_lt with h3 | h3
  · right; right; left; rw [← h3, e3]; norm_num
  have h4 := chain_le_of_lt hc' (q := (6, 37)) [(2, 19), (4, 28)] (by decide)
    (by decide +kernel) (by decide +kernel) h3
  replace h4 : Endpoint.time 9 slow7 (4, 28) ≤ t := h4
  rcases h4.eq_or_lt with h4 | h4
  · right; right; right; left; rw [← h4, e4]; norm_num
  have h5 := chain_le_of_lt hc' (q := (5, 37))
    [(3, 28), (1, 19), (6, 55), (4, 37), (2, 28), (3, 37), (0, 10), (6, 82)] (by decide)
    (by decide +kernel) (by decide +kernel) h4
  replace h5 : Endpoint.time 9 slow7 (6, 82) ≤ t := h5
  right; right; right; right
  rw [e5] at h5
  norm_num at h5 ⊢
  linarith

/-- **The good times of the first seven runners in the first lap** are exactly `n / 289251` laps with
`n ∈ {40000, 50000, 140000, 175000}`. -/
theorem slow7_first_lap :
    {x : ℝ | ∃ t, 0 < t ∧ Clear (1 / 9) (fun i => (slow7 i : ℝ)) t ∧ x = 100000 * t ∧ x ≤ 8 / 9} =
      {40000 / 289251, 50000 / 289251, 140000 / 289251, 175000 / 289251} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨t, ht, hc, rfl, hx⟩
    rcases slow7_times ht hc with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · norm_num at h; linarith
  · have key (p : Endpoint 7) (m : Fin 7 → ℕ) (h : EndGood 9 slow7 p m) :
        Clear (1 / 9) (fun i => (slow7 i : ℝ)) (p.time 9 slow7) := by
      simpa using h.clear (by norm_num) slow7_pos
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, by norm_num [Endpoint.time, slow7], key (6, 10) ![0, 0, 0, 0, 0, 0, 1] (by decide +kernel),
        by norm_num [Endpoint.time, slow7], by norm_num⟩
    · exact ⟨_, by norm_num [Endpoint.time, slow7], key (5, 10) ![0, 0, 0, 0, 0, 1, 1] (by decide +kernel),
        by norm_num [Endpoint.time, slow7], by norm_num⟩
    · exact ⟨_, by norm_num [Endpoint.time, slow7], key (5, 28) ![0, 1, 1, 2, 2, 3, 3] (by decide +kernel),
        by norm_num [Endpoint.time, slow7], by norm_num⟩
    · exact ⟨_, by norm_num [Endpoint.time, slow7], key (4, 28) ![0, 1, 2, 2, 3, 3, 4] (by decide +kernel),
        by norm_num [Endpoint.time, slow7], by norm_num⟩

/-- The first interval of positive length on which the first seven runners are clear. -/
theorem slow7_clear {x : ℝ} (h : 328000 / 289251 ≤ x) (h' : x ≤ 331250 / 289251) :
    Clear (1 / 9) (fun i => (slow7 i : ℝ)) (x / 100000) := by
  have key (i : Fin 7) (m : ℕ)
      (h1 : (m + 1 / 9 : ℝ) ≤ slow7 i * (328000 / 289251 / 100000))
      (h2 : slow7 i * (331250 / 289251 / 100000) ≤ (m + 1 - 1 / 9 : ℝ)) :
      1 / 9 ≤ ‖((slow7 i * (x / 100000) : ℝ) : UnitAddCircle)‖ := by
    have h0 : (0 : ℝ) ≤ slow7 i := Nat.cast_nonneg _
    refine le_norm_coe m ?_ ?_
    · have : (slow7 i : ℝ) * (328000 / 289251 / 100000) ≤ slow7 i * (x / 100000) := by gcongr
      push_cast; linarith
    · have : (slow7 i : ℝ) * (x / 100000) ≤ slow7 i * (331250 / 289251 / 100000) := by gcongr
      push_cast; linarith
  intro i
  fin_cases i
  · exact key 0 1 (by norm_num [slow7]) (by norm_num [slow7])
  · exact key 1 3 (by norm_num [slow7]) (by norm_num [slow7])
  · exact key 2 4 (by norm_num [slow7]) (by norm_num [slow7])
  · exact key 3 5 (by norm_num [slow7]) (by norm_num [slow7])
  · exact key 4 5 (by norm_num [slow7]) (by norm_num [slow7])
  · exact key 5 7 (by norm_num [slow7]) (by norm_num [slow7])
  · exact key 6 9 (by norm_num [slow7]) (by norm_num [slow7])

/-! ### All eight runners -/

theorem bonfioli_castSucc (j : ℕ) (i : Fin 7) : bonfioli j i.castSucc = slow7 i := by
  fin_cases i <;> rfl

theorem clear_bonfioli {j : ℕ} {t : ℝ} : Clear (1 / 9) (fun i => (bonfioli j i : ℝ)) t ↔
    Clear (1 / 9) (fun i => (slow7 i : ℝ)) t ∧
      1 / 9 ≤ ‖((5785020 * j * t : ℝ) : UnitAddCircle)‖ := by
  have h7 : (bonfioli j (Fin.last 7) : ℝ) = 5785020 * j := by
    rw [show bonfioli j (Fin.last 7) = 5785020 * j from rfl]; push_cast; rfl
  simp only [Clear, Fin.forall_fin_succ' (n := 7), bonfioli_castSucc, h7]

theorem isGood_bonfioli {j : ℕ} {t : ℝ} : IsGood (fun i => (bonfioli j i : ℝ)) t ↔ 0 < t ∧
    Clear (1 / 9) (fun i => (slow7 i : ℝ)) t ∧
      1 / 9 ≤ ‖((5785020 * j * t : ℝ) : UnitAddCircle)‖ := by
  rw [IsGood, show (1 / (((8 : ℕ) : ℝ) + 1)) = 1 / 9 by norm_num, clear_bonfioli]

theorem isSpeeds_bonfioli {j : ℕ} (hj : 1 ≤ j) : IsSpeeds fun i => (bonfioli j i : ℝ) := by
  have h : StrictMono (bonfioli j) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    exacts [show 100000 < 283329 by decide, show 283329 < 369499 by decide,
      show 369499 < 462079 by decide, show 462079 < 514224 by decide,
      show 514224 < 642780 by decide, show 642780 < 803475 by decide,
      show 803475 < 5785020 * j by omega]
  exact ⟨by norm_num [bonfioli], fun a b hab => Nat.cast_lt.mpr (h hab)⟩

/-- `v₈(j) / v₁(j) = 57.8502 j`. -/
theorem bonfioli_ratio (j : ℕ) : (bonfioli j 7 : ℝ) / bonfioli j 0 = 578502 / 10000 * j := by
  rw [show bonfioli j 7 = 5785020 * j from rfl, show bonfioli j 0 = 100000 from rfl]
  push_cast; ring

theorem tendsto_bonfioli_ratio :
    Filter.Tendsto (fun j => (bonfioli j 7 : ℝ) / bonfioli j 0) Filter.atTop Filter.atTop := by
  simp only [bonfioli_ratio]
  exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)

/-- A runner of integer phase is not clear. -/
theorem not_clear_of_int {x : ℝ} (n : ℕ) (h : x = n) :
    ¬ (1 / 9 : ℝ) ≤ ‖(x : UnitAddCircle)‖ := by
  rw [not_le]
  exact norm_coe_lt n (by push_cast; linarith) (by push_cast; linarith)

/-- **No good time in the first lap, for every `j`.** Every good time of `v(j)` is at least
`328000 / 289251 ≈ 1.13396` laps of the slowest runner. -/
theorem bonfioli_arrival_ge {j : ℕ} {x : ℝ} (hx : x ∈ arrivals fun i => (bonfioli j i : ℝ)) :
    328000 / 289251 ≤ x := by
  obtain ⟨t, ht, rfl⟩ := hx
  obtain ⟨h0, h1, h2⟩ := isGood_bonfioli.mp ht
  have e0 : ((bonfioli j 0 : ℕ) : ℝ) = 100000 := by
    rw [show bonfioli j 0 = 100000 from rfl]; norm_num
  have e8 : (5785020 * j * t : ℝ) = 578502 / 10000 * j * (100000 * t) := by ring
  rw [e8] at h2
  simp only [e0]
  rcases slow7_times h0 h1 with h | h | h | h | h
  · rw [h] at h2
    exact absurd h2 (not_clear_of_int (8 * j) (by push_cast; ring))
  · rw [h] at h2
    exact absurd h2 (not_clear_of_int (10 * j) (by push_cast; ring))
  · rw [h] at h2
    exact absurd h2 (not_clear_of_int (28 * j) (by push_cast; ring))
  · rw [h] at h2
    exact absurd h2 (not_clear_of_int (35 * j) (by push_cast; ring))
  · exact h

/-- The exact first arrival of `v(j)`, in laps of the slowest runner. -/
def bonfioliTime (j : ℕ) : ℝ :=
  if 5 ∣ j then 1000 * (2952 * j + 5) / (2603259 * j) else 328000 / 289251

/-- **The exact first arrival of Bonfioli's family, for every `j ≥ 1`.** -/
theorem isLeast_bonfioli {j : ℕ} (hj : 1 ≤ j) :
    IsLeast (arrivals fun i => (bonfioli j i : ℝ)) (bonfioliTime j) := by
  have e0 : ((bonfioli j 0 : ℕ) : ℝ) = 100000 := by
    rw [show bonfioli j 0 = 100000 from rfl]; norm_num
  have hj0 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have good {x : ℝ} (h : 328000 / 289251 ≤ x) (h' : x ≤ 331250 / 289251)
      (h8 : 1 / 9 ≤ ‖((578502 / 10000 * j * x : ℝ) : UnitAddCircle)‖) :
      x ∈ arrivals fun i => (bonfioli j i : ℝ) := by
    refine ⟨x / 100000, isGood_bonfioli.mpr ⟨?_, slow7_clear h h', ?_⟩, ?_⟩
    · have : (0 : ℝ) < x := lt_of_lt_of_le (by norm_num) h
      positivity
    · rwa [show (5785020 * j * (x / 100000) : ℝ) = 578502 / 10000 * j * x by ring]
    · simp only [e0]; ring
  unfold bonfioliTime
  split_ifs with h5
  · -- the eighth runner is at its starting point at `328000 / 289251` and leaves with phase `1 / 9`
    obtain ⟨a, rfl⟩ := h5
    have ha : (0 : ℝ) < a := by push_cast at hj0; linarith
    push_cast at hj0 ⊢
    have e : (578502 / 10000 * (5 * a) * (1000 * (2952 * (5 * a) + 5) / (2603259 * (5 * a))) : ℝ)
        = 328 * a + 1 / 9 := by
      field_simp; ring
    constructor
    · refine good ?_ ?_ ?_
      · rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      · push_cast
        rw [e]
        exact le_norm_coe (328 * a) (by push_cast; linarith) (by push_cast; linarith)
    · intro x hx
      have hx' := bonfioli_arrival_ge hx
      obtain ⟨t, ht, rfl⟩ := hx
      have h8 := (isGood_bonfioli.mp ht).2.2
      simp only [e0] at hx' ⊢
      have h := phase_ge (D := 9) (328 * a) (by simpa using h8) (by
        push_cast
        nlinarith [mul_le_mul_of_nonneg_left hx' ha.le])
      push_cast at h
      rw [div_le_iff₀ (by positivity)]
      linarith
  · refine ⟨good le_rfl (by norm_num) ?_, fun x hx => bonfioli_arrival_ge hx⟩
    -- the phase of the eighth runner is `328 j / 5`
    rw [show (578502 / 10000 * j * (328000 / 289251) : ℝ) = 328 * j / 5 by ring]
    have h1 : 5 * (328 * j / 5) + 1 ≤ 328 * j := by omega
    have h2 : 328 * j ≤ 5 * (328 * j / 5) + 4 := by omega
    have h1' : (5 * (328 * j / 5 : ℕ) + 1 : ℝ) ≤ 328 * j := by exact_mod_cast h1
    have h2' : (328 * j : ℝ) ≤ 5 * (328 * j / 5 : ℕ) + 4 := by exact_mod_cast h2
    generalize 328 * j / 5 = m at h1' h2'
    exact le_norm_coe m (by push_cast; linarith) (by push_cast; linarith)

theorem tau_bonfioli {j : ℕ} (hj : 1 ≤ j) :
    tau (fun i => (bonfioli j i : ℝ)) = (bonfioliTime j : EReal) :=
  tau_eq_of_isLeast (isLeast_bonfioli hj)

/-- `τ(v(1)) = 328000 / 289251`. -/
theorem tau_bonfioli_one :
    tau (fun i => (bonfioli 1 i : ℝ)) = ((328000 / 289251 : ℝ) : EReal) := by
  rw [tau_bonfioli le_rfl, bonfioliTime, ite_eq_right (by decide)]

/-- All these first arrivals lie between `1.1339` and `1.1344`. -/
theorem bonfioliTime_bounds {j : ℕ} (hj : 1 ≤ j) :
    328000 / 289251 ≤ bonfioliTime j ∧ bonfioliTime j ≤ 2953000 / 2603259 := by
  refine ⟨bonfioli_arrival_ge (isLeast_bonfioli hj).1, ?_⟩
  unfold bonfioliTime
  split_ifs with h5
  · have h : (5 : ℝ) ≤ j := by exact_mod_cast Nat.le_of_dvd hj h5
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · norm_num

/-- **Every member of Bonfioli's family is late**: `τ(v(j)) ≥ 328000 / 289251 > 1.13 > 8 / 9`. -/
theorem bonfioli_late (j : ℕ) :
    ((328000 / 289251 : ℝ) : EReal) ≤ tau fun i => (bonfioli j i : ℝ) :=
  le_tau fun _ => bonfioli_arrival_ge

/-- **For `k = 8` there is no ratio cutoff**: there are late vectors, with a finite first arrival, whose
ratio `v₈ / v₁` exceeds any given number. -/
theorem no_ratio_cutoff_eight (Λ : ℝ) : ∃ v : Fin 8 → ℕ, IsSpeeds (fun i => (v i : ℝ)) ∧
    Λ < (v 7 : ℝ) / v 0 ∧ ((8 / 9 : ℝ) : EReal) < tau (fun i => (v i : ℝ)) ∧
    tau (fun i => (v i : ℝ)) < ⊤ := by
  obtain ⟨j, h1, h2⟩ := ((tendsto_bonfioli_ratio.eventually_gt_atTop Λ).and
    (Filter.eventually_ge_atTop 1)).exists
  refine ⟨bonfioli j, isSpeeds_bonfioli h2, h1, lt_of_lt_of_le ?_ (bonfioli_late j), ?_⟩
  · exact EReal.coe_lt_coe_iff.mpr (by norm_num)
  · rw [tau_bonfioli h2]; exact EReal.coe_lt_top _

end Paper3
