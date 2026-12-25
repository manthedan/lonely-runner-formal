module

public import Paper3RiffordArrival.RealChain
public import Paper3RiffordArrival.FourSpeeds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Paper3RiffordArrival.Arrival
import Paper3RiffordArrival.Dispersion
import Paper3RiffordArrival.Families
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Consequences and remarks

The first good time never comes before `1 / (k + 1)` of a lap, with equality if `v_k ≤ k v₁`. Up to four
speeds no vector is late, and `S₄ < S₃`. Then the two parts of Remark 2.11, the example after Lemma 4.7
which shows that three budgets do not suffice, and the consequence of Theorem 4.8 for geometric growth.
-/

@[expose] public section
noncomputable section

namespace Paper3

/-! ### The smallest first arrival -/

/-- If `v_k ≤ k v₁`, the first good time comes after `1 / (k + 1)` of a lap. By `le_of_mem_arrivals` no
good time comes earlier, for any speeds. -/
theorem isLeast_of_ratio_le {k : ℕ} [NeZero k] {v : Fin k → ℝ} (hv : IsSpeeds v)
    (h : ∀ i, v i ≤ k * v 0) : IsLeast (arrivals v) (1 / (k + 1)) := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  refine ⟨⟨1 / ((k + 1) * v 0), ⟨one_div_pos.mpr (mul_pos h1 hv.1), fun i => ?_⟩, ?_⟩,
    fun x hx => le_of_mem_arrivals hv.1 hx⟩
  · have h2 : v 0 ≤ v i := hv.2.monotone (Fin.zero_le i)
    have h3 := hv.1
    refine le_norm_coe 0 ?_ ?_
    · rw [Int.cast_zero, zero_add, mul_one_div, div_le_div_iff₀ h1 (mul_pos h1 h3)]
      nlinarith
    · rw [Int.cast_zero, zero_add, mul_one_div, one_sub_div h1.ne', add_sub_cancel_right,
        div_le_div_iff₀ (mul_pos h1 h3) h1]
      nlinarith [h i]
  · have := hv.1.ne'
    field_simp

/-! ### At most four speeds -/

/-- For at most four speeds the first good time comes within `k / (k + 1)` laps, so no vector is late. -/
theorem not_late_of_le_four {k : ℕ} [NeZero k] (hk : k ≤ 4) {v : Fin k → ℝ} (hv : IsSpeeds v) :
    tau v ≤ ((k / (k + 1) : ℝ) : EReal) := by
  have h0 : k ≠ 0 := NeZero.ne k
  obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · rw [tau_one hv.1, EReal.coe_le_coe_iff]; norm_num
  · refine (tau_two_lt hv).le.trans (EReal.coe_le_coe_iff.mpr ?_); norm_num
  · refine (tau_three_lt hv).le.trans (EReal.coe_le_coe_iff.mpr ?_); norm_num
  · refine (tau_four_lt hv).le.trans (EReal.coe_le_coe_iff.mpr ?_); norm_num

/-- For at most four speeds there is a good time. -/
theorem exists_isGood_of_le_four {k : ℕ} [NeZero k] (hk : k ≤ 4) {v : Fin k → ℝ}
    (hv : IsSpeeds v) : ∃ t, IsGood v t := by
  by_contra! h
  have h1 := not_late_of_le_four hk hv
  have h2 : arrivals v = ∅ := by
    ext x
    simp [arrivals, h]
  simp [tau, h2] at h1

/-- `S_k` is not monotone: `S₄ < S₃`. -/
theorem S_four_lt_S_three : S 4 < S 3 := by
  rw [S_four, S_three, EReal.coe_lt_coe_iff]; norm_num

theorem S_four_lt_S_five : S 4 < S 5 := by
  rw [S_four]
  exact (EReal.coe_lt_coe_iff.mpr (by norm_num)).trans_le S_five_ge

/-! ### Remark 2.11 -/

/-- **Remark 2.11(i).** The runner of speed `N + j` starts at `j / k`, `0 ≤ j < k`. If `N > 2k(k + 1)R`,
there is no good time during the first `R` laps of the slowest runner. -/
theorem shifted_progression {k : ℕ} (hk : 2 ≤ k) {N R t : ℝ} (hN : 0 < N)
    (hR : 2 * k * (k + 1) * R < N) (ht : 0 ≤ t) (ht' : N * t ≤ R) :
    ∃ j : Fin k, ‖(((N + j) * t + j / k : ℝ) : UnitAddCircle)‖ < 1 / ((k : ℝ) + 1) := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkz : (0 : ℤ) < k := by omega
  obtain ⟨n, hn⟩ : ∃ n, n = round (k * (N * t)) := ⟨_, rfl⟩
  have h1 : |k * (N * t) - n| ≤ 1 / 2 := hn ▸ abs_sub_round _
  have h2 := Int.emod_nonneg (-n) hkz.ne'
  have h3 := Int.emod_lt_of_pos (-n) hkz
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (-n) % k = j := ⟨((-n) % k).toNat, by omega⟩
  have hjk : j < k := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, n + j = k * m :=
    ⟨-((-n) / k), by have := Int.mul_ediv_add_emod (-n) k; rw [hj] at this; linarith⟩
  refine ⟨⟨j, hjk⟩, (norm_le_abs_sub _ m).trans_lt ?_⟩
  have hm' : (n : ℝ) + j = k * m := by exact_mod_cast hm
  have hj1 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have h4 : (N + j) * t + j / k - m = (k * (N * t) - n) / k + j * t := by
    field_simp
    linear_combination hm'
  have h5 : |(N + j) * t + j / k - m| ≤ 1 / 2 / k + (k - 1) * t := by
    rw [h4]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hk0]
      exact div_le_div_of_nonneg_right h1 hk0.le
    · rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right (by linarith) ht
  have h6 : 2 * k * (k + 1) * t < 1 := by
    have : 2 * k * (k + 1) * (N * t) < N :=
      (mul_le_mul_of_nonneg_left ht' (by positivity)).trans_lt hR
    by_contra! hc
    nlinarith
  refine h5.trans_lt ?_
  rw [div_div, div_add' _ _ _ (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The bound of Remark 2.11(ii): `((k + 2) / k)^(k - 1) < k` for `k ≥ 6`. -/
theorem first_intervals_bound {k : ℕ} (hk : 6 ≤ k) : (((k : ℝ) + 2) / k) ^ (k - 1) < k := by
  obtain rfl | rfl | hk8 : k = 6 ∨ k = 7 ∨ 8 ≤ k := by omega
  · norm_num
  · norm_num
  have hk0 : (0 : ℝ) < k := by positivity
  have hk8' : (8 : ℝ) ≤ k := by exact_mod_cast hk8
  have h1 : ((k : ℝ) + 2) / k ≤ Real.exp (2 / k) := by
    rw [add_div, div_self hk0.ne', add_comm]
    exact Real.add_one_le_exp _
  calc (((k : ℝ) + 2) / k) ^ (k - 1) ≤ (((k : ℝ) + 2) / k) ^ k :=
        pow_le_pow_right₀ (by rw [le_div_iff₀ hk0]; linarith) (Nat.sub_le k 1)
    _ ≤ Real.exp (2 / k) ^ k := pow_le_pow_left₀ (by positivity) h1 k
    _ = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1
        field_simp
        norm_num
    _ < 8 := by nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    _ ≤ k := hk8'

/-- **Remark 2.11(ii).** For `k ≥ 6` a chain that uses only first intervals, with endpoints `(j, k + 2)`,
never leaves `[1, k]`. Late arrivals need repeated visits. -/
theorem first_intervals {k : ℕ} [NeZero k] (hk : 6 ≤ k) {v : Fin k → ℝ} (hv : IsSpeeds v)
    (h0 : v 0 = 1) {l : List (Endpoint k)} (hl : IsRealChain v l) (hu : ∀ q ∈ l, q.2 = k + 2) :
    (chainEnd l).value v < k := by
  have hk0 : (0 : ℝ) < k := by positivity
  have hB : 1 ≤ ((k : ℝ) + 2) / k := by rw [le_div_iff₀ hk0]; linarith
  suffices (chainEnd l).value v < k ∧ (chainEnd l).value v ≤ (((k : ℝ) + 2) / k) ^ l.length ∧
      (∀ q ∈ l, q.1 ≠ 0 ∧ q.value v ≤ (chainEnd l).value v) ∧ (l.map Prod.fst).Nodup from this.1
  induction l using List.reverseRecOn with
  | nil =>
    have : (6 : ℝ) ≤ k := by exact_mod_cast hk
    have e : (chainEnd ([] : List (Endpoint k))).value v = 1 := by
      simp [chainEnd, Endpoint.value, h0]
    rw [e]
    exact ⟨by linarith, by simp, by simp, by simp⟩
  | append_singleton l q ih =>
    rw [isRealChain_append_iff, List.isChain_pair] at hl
    obtain ⟨h1, h2, h3, h4⟩ := ih hl.1 fun x hx => hu x (List.mem_append_left _ hx)
    have hq : q.2 = k + 2 := hu q (by simp)
    obtain ⟨-, -, hj1, hj2⟩ := hl.2
    have hq' : (q.2 : ℝ) = k + 2 := by rw [hq]; push_cast; rfl
    rw [hq', add_sub_cancel_right] at hj1
    have hvq := hv.pos q.1
    have hq0 : q.1 ≠ 0 := by
      intro h
      rw [h, h0, div_one] at hj1
      linarith
    have hnd : ((l ++ [q]).map Prod.fst).Nodup := by
      rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨h4, List.nodup_singleton _, fun a ha b hb hab => ?_⟩
      rw [List.mem_singleton] at hb
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      have hpq : p = q :=
        Prod.ext (hab.trans hb) ((hu p (List.mem_append_left _ hp)).trans hq.symm)
      exact absurd (h3 p hp).2 (not_le.mpr (hpq ▸ hj2))
    have hlen : (l ++ [q]).length ≤ k - 1 := by
      have h5 : (0 :: (l ++ [q]).map Prod.fst).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h => ?_, hnd⟩
        obtain ⟨p, hp, hp0⟩ := List.mem_map.mp h
        rcases List.mem_append.mp hp with h6 | h6
        · exact (h3 p h6).1 hp0
        · rw [List.mem_singleton] at h6
          exact hq0 (h6 ▸ hp0)
      have h6 := h5.length_le_card
      rw [List.length_cons, List.length_map, Fintype.card_fin] at h6
      omega
    have hval : q.value v ≤ (((k : ℝ) + 2) / k) ^ (l ++ [q]).length := by
      rw [List.length_append, List.length_singleton, pow_succ]
      calc q.value v = (k / v q.1) * ((k + 2) / k) := by
            rw [Endpoint.value, hq']; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hj1.le.trans h2) (by linarith)
    rw [chainEnd_append]
    refine ⟨(hval.trans (pow_le_pow_right₀ hB hlen)).trans_lt (first_intervals_bound hk), hval,
      fun p hp => ?_, hnd⟩
    rcases List.mem_append.mp hp with h6 | h6
    · exact ⟨(h3 p h6).1, (h3 p h6).2.trans hj2.le⟩
    · rw [List.mem_singleton] at h6
      subst h6
      exact ⟨hq0, le_rfl⟩

/-! ### After Lemma 4.7 -/

/-- The fractions `(1, 3, 8, 8, 10) / 10`. -/
def fraction5 (j : ℤ) : ℝ :=
  if j = 0 then 1 / 10 else if j = 1 then 3 / 10 else if j = 2 then 8 / 10 else
    if j = 3 then 8 / 10 else if j = 4 then 1 else 0

/-- Lemma 4.7 is false for three consecutive budgets instead of four. -/
theorem three_budgets_fail : ∃ a p : ℤ → ℝ, (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ 1) ∧ (∀ j < 0, a j = 0) ∧
    (∀ j, a j * (1 - a (j - 1)) ≤ p j) ∧ (∃ J, a J = 1) ∧ ∀ i, p i + p (i + 1) + p (i + 2) < 1 := by
  refine ⟨fraction5, fun j => fraction5 j * (1 - fraction5 (j - 1)), fun j => ?_, fun j => ?_,
    fun j hj => ?_, fun j => le_rfl, ⟨4, by norm_num [fraction5]⟩, fun i => ?_⟩
  · unfold fraction5; split_ifs <;> norm_num
  · unfold fraction5; split_ifs <;> norm_num
  · unfold fraction5
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]
  · have h0 : ∀ j : ℤ, j < 0 ∨ 4 < j → fraction5 j = 0 := fun j hj => by
      unfold fraction5
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases lt_or_ge i (-2) with h | h
    · simp only [h0 i (by omega), h0 (i + 1) (by omega), h0 (i + 2) (by omega)]; norm_num
    rcases lt_or_ge 4 i with h' | h'
    · simp only [h0 i (by omega), h0 (i + 1) (by omega), h0 (i + 2) (by omega)]; norm_num
    interval_cases i <;> norm_num [fraction5]

/-! ### After Theorem 4.8 -/

/-- If consecutive ratios are at least `L`, then `Lʲ⁻ⁱ vᵢ ≤ vⱼ`. -/
theorem pow_mul_le_of_ratio {k : ℕ} {v : Fin k → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i j : Fin k, (j : ℕ) = i + 1 → L * v i ≤ v j) (i : Fin k) :
    ∀ (n : ℕ) (hn : i + n < k), L ^ n * v i ≤ v ⟨i + n, hn⟩
  | 0, _ => by simp
  | n + 1, hn => by
    have h1 := pow_mul_le_of_ratio hL h i n (by omega)
    calc L ^ (n + 1) * v i = L * (L ^ n * v i) := by ring
      _ ≤ L * v ⟨i + n, by omega⟩ := mul_le_mul_of_nonneg_left h1 hL
      _ ≤ _ := h _ _ (by simp only; omega)

/-- **Geometric growth**, the example after Theorem 4.8. Fix `ε > 0`. If all consecutive ratios of the
speeds are at least `k ^ ((8 + ε) / k)`, then `τ(v) = O_ε(1 / k)`. -/
theorem geometric_growth {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∃ K : ℕ, ∀ (k : ℕ) [NeZero k], K ≤ k →
    ∀ v : Fin k → ℝ, IsSpeeds v →
      (∀ i j : Fin k, (j : ℕ) = i + 1 → (k : ℝ) ^ ((8 + ε) / k) * v i ≤ v j) →
      tau v < ((C / k : ℝ) : EReal) := by
  obtain ⟨g, hg⟩ : ∃ g, g = 8 + ε := ⟨_, rfl⟩
  have hg8 : 8 < g := by linarith
  have hg0 : 0 < g := by linarith
  have h4g : 4 / g < 1 / 2 := by rw [div_lt_div_iff₀ hg0 two_pos]; linarith
  have h4g0 : 0 < 4 / g := by positivity
  obtain ⟨d, hd⟩ : ∃ d, d = (1 / 2 - 4 / g) / 2 := ⟨_, rfl⟩
  have hd0 : 0 < d := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = 4 / g + d := ⟨_, rfl⟩
  have hc0 : 0 < c := by linarith
  have hc2 : c < 1 / 2 := by linarith
  have hc' : 0 < 1 - 2 * c := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 12800 ^ 2 / (1 - 2 * c) ^ 4 * 16 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; positivity
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (Real.log A / (g * (d / 2)))
  have hlin := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / (d / 2))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
    ((hlog.and hlin).and (Filter.eventually_ge_atTop 7))
  refine ⟨32 / (1 - 2 * c), K, fun k _ hk v hv h => ?_⟩
  obtain ⟨⟨h1, h2⟩, h7⟩ := hK k hk
  rw [Function.comp_apply, div_le_iff₀ (by positivity)] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  have hk7 : (7 : ℝ) ≤ k := by exact_mod_cast h7
  have hk0 : (0 : ℝ) < k := by linarith
  have hlogk : 0 < Real.log k := Real.log_pos (by linarith)
  refine (early_of_dispersed hc0 hc2 h7 hv fun a ha => ?_).trans ?_
  · obtain ⟨F, hF⟩ : ∃ F, F = Finset.univ.filter fun i => a ≤ v i ∧
        v i ≤ 12800 ^ 2 / (1 - 2 * c) ^ 4 * ((k : ℝ) + 1) ^ 4 * a := ⟨_, rfl⟩
    rw [← hF]
    rcases F.eq_empty_or_nonempty with h0 | hne
    · rw [h0]; simp only [Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨i, hi⟩ : ∃ i, i = F.min' hne := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = F.max' hne := ⟨_, rfl⟩
    have hiF : i ∈ F := hi ▸ F.min'_mem hne
    have hjF : j ∈ F := hj ▸ F.max'_mem hne
    have hij : i ≤ j := hi ▸ F.min'_le j hjF
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (j : ℕ) = i + n := ⟨j - i, by have := Fin.le_def.mp hij; omega⟩
    have hcard : F.card ≤ n + 1 := by
      refine (Finset.card_le_card (t := Finset.Icc i j) fun x hx =>
        Finset.mem_Icc.mpr ⟨hi ▸ F.min'_le x hx, hj ▸ F.le_max' x hx⟩).trans ?_
      rw [Fin.card_Icc]
      omega
    rw [hF, Finset.mem_filter] at hiF hjF
    have hvi : 0 < v i := ha.trans_le hiF.2.1
    have h3 : ((k : ℝ) ^ (g / k)) ^ n * v i ≤ v j := by
      have := pow_mul_le_of_ratio (Real.rpow_nonneg hk0.le _) h i n (hn ▸ j.isLt)
      rw [hg]
      convert this using 2
      exact Fin.ext hn
    have h4 : ((k : ℝ) ^ (g / k)) ^ n ≤ A * (k : ℝ) ^ 4 := by
      have h5 : ((k : ℝ) + 1) ^ 4 ≤ 16 * (k : ℝ) ^ 4 := by
        calc ((k : ℝ) + 1) ^ 4 ≤ (2 * k) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
          _ = _ := by ring
      refine le_of_mul_le_mul_right (h3.trans (hjF.2.2.trans ?_)) hvi
      refine mul_le_mul ?_ hiF.2.1 ha.le (by positivity)
      calc _ ≤ 12800 ^ 2 / (1 - 2 * c) ^ 4 * (16 * (k : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = _ := by rw [hA]; ring
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_pow, Real.log_rpow hk0, Real.log_mul hA0.ne' (by positivity), Real.log_pow] at h5
    have h6 : n * (g / k) ≤ g * (d / 2) + 4 := by
      refine le_of_mul_le_mul_right ?_ hlogk
      push_cast at h5
      nlinarith
    have h8 : (n : ℝ) ≤ (d / 2 + 4 / g) * k := by
      rw [mul_div_assoc', div_le_iff₀ hk0] at h6
      refine le_of_mul_le_mul_right ?_ hg0
      calc (n : ℝ) * g ≤ (g * (d / 2) + 4) * k := h6
        _ = _ := by field_simp
    calc (F.card : ℝ) ≤ n + 1 := by exact_mod_cast hcard
      _ ≤ (d / 2 + 4 / g) * k + k * (d / 2) := add_le_add h8 h2
      _ = c * k := by rw [hc]; ring
  · rw [EReal.coe_lt_coe_iff, div_div]
    exact div_lt_div_of_pos_left (by norm_num) (by positivity)
      (mul_lt_mul_of_pos_left (by linarith) hc')

end Paper3
