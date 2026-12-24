module

public import Paper2UniformShift.Step
public import Paper2UniformShift.GridLower
public import Paper2UniformShift.RealSpeeds
import Mathlib.Tactic

/-! # Uniform separation

Theorem 1.1: `a_k ≥ 1 + 10⁻⁶⁰⁰ / 2` for every `k ≥ 3`. If all gaps are at most `(2 + 10⁻⁶⁰⁰) / k` at all
times, two steps from the set of the fastest runners give a set of runners that pass a frozen pair of
neighbours, which is impossible. -/

@[expose] public section
noncomputable section

namespace Paper2

open MeasureTheory Set ENNReal

variable {k : ℕ} {v : Fin k → ℤ} {α : Fin k → ℝ}

theorem lt_of_sl_pos {i m : Fin k} (h : 0 < sl v i m) : v i < v m := by
  have h2 := pos_of_mul_pos_right h (card_pos_of i).le
  exact_mod_cast sub_pos.1 h2

/-- The `n` fastest runners. -/
theorem exists_top (v : Fin k → ℤ) (n : ℕ) (hn : n ≤ k) :
    ∃ S : Finset (Fin k), S.card = n ∧ ∀ i ∈ S, ∀ m, v i < v m → m ∈ S := by
  classical
  induction n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS, hup⟩ := ih (by omega)
    obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image Sᶜ v (by
      rw [← Finset.card_pos, Finset.card_compl, Fintype.card_fin]; omega)
    have hp' := Finset.mem_compl.1 hp
    refine ⟨insert p S, by rw [Finset.card_insert_of_notMem hp', hS], fun i hi m him => ?_⟩
    rw [Finset.mem_insert] at hi ⊢
    rcases hi with rfl | hi
    · right
      by_contra hm
      exact absurd (hmax m (Finset.mem_compl.2 hm)) (not_le.2 him)
    · exact .inr (hup i hi m him)

/-- Neighbours with labels in given sets are rare. -/
theorem prob_neighbour_le (hv : Function.Injective v) {ρ : ℝ} (hρ : ρ ≤ 1) (hT : Tight v α ρ)
    (S S' : Finset (Fin k)) :
    prob (fun i t => i ∈ S ∧ ∃ m ∈ S', m ≠ i ∧ (Succ v α i m t ∨ Succ v α m i t)) ≤
      ENNReal.ofReal (6 * (S.card / k * (S'.card / k))) := by
  calc _ ≤ prob (fun i t => (i ∈ S ∧ ∃ m ∈ S', m ≠ i ∧ gp v α i m t ∈ Icc 0 3) ∨
        (i ∈ S ∧ ∃ m ∈ S', m ≠ i ∧ gp v α m i t ∈ Icc 0 3)) := by
        refine prob_mono (.of_forall fun t i ⟨hi, m, hm, hmi, h⟩ => ?_)
        rcases h with h | h
        · exact .inl ⟨hi, m, hm, hmi, gp_nonneg _ _ _, by linarith [hT i m t hmi.symm h]⟩
        · exact .inr ⟨hi, m, hm, hmi, gp_nonneg _ _ _, by linarith [hT m i t hmi h]⟩
    _ ≤ _ := (prob_or_le _ _).trans (add_le_add (prob_near_le hv _ _ _ _) (prob_near_le' hv _ _ _ _))
    _ = _ := by
        rw [← ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- For a large bound all neighbours are slow in the sense of `Slow`. -/
theorem exists_slow (hv : Function.Injective v) (hk : 3 ≤ k) (S : Finset (Fin k)) :
    ∃ n : ℕ, prob (fun i _ => i ∈ S) ≤ prob (Slow v α S (2 ^ n * k)) := by
  have hk0 : (0 : ℝ) < k := card_pos_of (⟨0, by omega⟩ : Fin k)
  obtain ⟨B, hB⟩ := (Set.finite_range fun p : Fin k × Fin k => sl v p.1 p.2).bddAbove
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (B / k) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ hk0] at hn
  refine ⟨n, prob_mono ((ae_reg (α := α) hv 0).mono fun t ht i hi => ?_)⟩
  obtain ⟨m, hm⟩ := exists_ne_of_two_le (by omega : 2 ≤ k) i
  obtain ⟨L, hL, hLs, -⟩ := exists_succ ht hm
  exact ⟨hi, L, hL, .inl hLs, (hB ⟨(L, i), rfl⟩).trans_lt hn⟩

/-- **The final contradiction.** The runners of `U₂` are much faster than a frozen pair next to a runner
of `S`, and one of them is always close behind. -/
theorem prob_slow_le (hv : Function.Injective v) (hk : 3 ≤ k) {S U₁ U₂ : Finset (Fin k)}
    {ε P κ β₀ β₁ β₂ L : ℝ} (hP : P = S.card / k) (hP0 : 0 < P) (hP1 : P ≤ 1 / 1000) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hT : Tight v α (κ ^ 6))
    (hMP : 2 * (κ ^ 6 + 230 * κ / ε) ≤ P ^ 2 / 10 ^ 6) (hS : ∀ i ∈ S, ∀ m, v i < v m → m ∈ S)
    (hU₁ : ∀ i ∈ S, ∀ m, β₁ ≤ sl v i m → m ∈ U₁) (hU₁' : ∀ m ∈ U₁, ∃ i ∈ S, β₁ ≤ sl v i m)
    (hU₂ : ∀ m ∈ U₂, ∃ i ∈ U₁, β₂ ≤ sl v i m) (h21 : U₂ ⊆ U₁) (hc : U₂.card ≤ S.card)
    (hc0 : 0 < U₂.card) (hβ₀ : 0 < β₀) (h01 : 2 * β₀ ≤ β₁) (hβ₂ : 0 < β₂)
    (hL : L = 45000 * k / U₂.card) (hLβ : 4 * (β₀ * (L + 2)) ≤ β₂ / 1000)
    (hLε : 4 * (ε * (L + 2)) ≤ 1 / 1000) :
    prob (Slow v α S (2 * β₀)) ≤ ENNReal.ofReal (P / 10) := by
  have hk0 : (0 : ℝ) < k := card_pos_of (⟨0, by omega⟩ : Fin k)
  have hM : 0 ≤ 2 * (κ ^ 6 + 230 * κ / ε) := by positivity
  have hκ6 : κ ^ 6 ≤ 1 := pow_le_one₀ hκ.le hκ1
  have h1 : prob (Slow v α S (2 * β₀)) ≤ prob (fun i t =>
      ((i ∈ S ∧ ∃ m ∈ S, m ≠ i ∧ (Succ v α i m t ∨ Succ v α m i t)) ∨ ¬Fine v α ε i t) ∨
      ((i ∈ S ∧ Edge v α (1 / 1000) i t) ∨
        (i ∈ S ∧ ∀ h ∈ U₂, 45000 * k / U₂.card < gp v α h i t))) := by
    refine prob_mono ((ae_reg (α := α) hv 0).mono fun t ht i ⟨hi, m, hmi, hs, hsl⟩ => ?_)
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hcon
    obtain ⟨h, hh, hhi⟩ := h4 hi
    rw [← hL] at hhi
    have hmS : m ∉ S := fun hm => hs.elim (h1 hi m hm hmi).1 (h1 hi m hm hmi).2
    have hvm : v m < v i := by
      rcases lt_trichotomy (v m) (v i) with h5 | h5 | h5
      · exact h5
      · exact absurd (hv h5) hmi
      · exact absurd (hS i hi m h5) hmS
    have hvm' : (v m : ℝ) < v i := by exact_mod_cast hvm
    have hsl0 : 0 < sl v m i := mul_pos hk0 (by linarith)
    have hiU : i ∉ U₁ := by
      intro hiU
      obtain ⟨j, hj, hji⟩ := hU₁' i hiU
      refine hmS (hS j hj m (lt_of_sl_pos (v := v) ?_))
      have := sl_add (v := v) j m i
      linarith
    obtain ⟨j, hj, hjh⟩ := hU₂ h hh
    have hij : v i < v j := by
      by_contra h5
      rcases (not_lt.1 h5).lt_or_eq with h6 | h6
      · obtain ⟨l, hl, hlj⟩ := hU₁' j hj
        have h7 : (0 : ℝ) < sl v j i := mul_pos hk0 (by
          have : (v j : ℝ) < v i := by exact_mod_cast h6
          linarith)
        have h8 := sl_add (v := v) l j i
        exact hiU (hU₁ l hl i (by linarith))
      · exact hiU (hv h6 ▸ hj)
    have h9 : 0 < sl v i j := mul_pos hk0 (by
      have : (v i : ℝ) < v j := by exact_mod_cast hij
      linarith)
    have h10 : β₂ ≤ sl v i h := by linarith [sl_add (v := v) i j h]
    have h11 : β₂ ≤ sl v m h := by linarith [sl_add (v := v) m i h]
    have hhi' : h ≠ i := fun e => hiU (e ▸ h21 hh)
    have h12 := gp_nonneg (v := v) (α := α) h i t
    have h13 : 0 ≤ β₀ * (L + 2) := by linarith [mul_nonneg hβ₀.le (by linarith : 0 ≤ L + 2)]
    obtain ⟨⟨J, hJ, hJs, hJ2, hJB⟩, M, hM', hMs, hM2, hMB⟩ := h2
    rcases hs with hs | hs
    · obtain rfl := hs.unique hMs hmi hM'
      have h14 := gp_nonneg (v := v) (α := α) i m t
      have h15 : 1 / 1000 ≤ gp v α i m t := by
        by_contra h; exact h3 hi ⟨m, hmi, .inl (.inl ⟨h14, (not_le.1 h).le⟩)⟩
      have h16 : gp v α i m t ≤ 2 - 1 / 1000 := by
        by_contra h; exact h3 hi ⟨m, hmi, .inl (.inr ⟨(not_le.1 h).le, hM2.le⟩)⟩
      refine frozen_pair hv hk hε hmi.symm hMB rfl ((lift_gp h i t).add (lift_gp i m t))
        (by linarith) (M := L + 2) (by linarith) (a := 1 / 1000) (by norm_num) h15 h16 rfl
        (σ := 2 * β₀) ?_ ?_ (hβ₂.trans_le h11) hLε (by linarith)
      · rw [sl_neg m i, abs_neg, abs_of_pos hsl0]; exact hsl.le
      · linarith
    · obtain rfl := hs.unique' hJs hmi hJ
      have h14 := gp_nonneg (v := v) (α := α) m i t
      have h15 : 1 / 1000 ≤ gp v α m i t := by
        by_contra h; exact h3 hi ⟨m, hmi, .inr (.inl ⟨h14, (not_le.1 h).le⟩)⟩
      have h16 : gp v α m i t ≤ 2 - 1 / 1000 := by
        by_contra h; exact h3 hi ⟨m, hmi, .inr (.inr ⟨(not_le.1 h).le, hJ2.le⟩)⟩
      have h17 : 0 < gp v α h i t := lt_of_le_of_ne h12 (gp_ne_zero (ht h i hhi').1).symm
      refine frozen_pair hv hk hε hmi hJB rfl (lift_gp h i t)
        (by by_contra h; exact hs.false_of_lift' (lift_gp _ i t) h17 (not_le.1 h))
        (M := L + 2) (by linarith) (a := 1 / 1000) (by norm_num) h15 h16 rfl
        (σ := 2 * β₀) ?_ ?_ (hβ₂.trans_le h10) hLε (by linarith)
      · rw [abs_of_pos hsl0]; exact hsl.le
      · linarith
  refine h1.trans (((prob_or_le _ _).trans (add_le_add
    ((prob_or_le _ _).trans (add_le_add (prob_neighbour_le hv hκ6 hT S S)
      (prob_not_fine_le hv hk hκ hκ1 hε (by linarith) hT)))
    ((prob_or_le _ _).trans (add_le_add (prob_edge_le hv S (by norm_num)) (prob_far_le hv hc hc0))))).trans
      ?_)
  rw [← hP]
  simp (disch := positivity) only [← ofReal_add]
  refine ofReal_le_ofReal ?_
  generalize 2 * (κ ^ 6 + 230 * κ / ε) = M at *
  nlinarith

/-- The constant `κ`. The gaps are compared with `2 + κ ^ 6 = 2 + 10⁻⁶⁰⁰`. -/
def kap : ℝ := 1 / 10 ^ 100

/-- The constant `ε`. -/
def eps : ℝ := 1 / 10 ^ 40

theorem kap_pos : 0 < kap := by unfold kap; positivity
theorem kap_le : kap ≤ 1 := by unfold kap; norm_num
theorem eps_pos : 0 < eps := by unfold eps; positivity

theorem eps_le {P : ℝ} (hP : 1 / 10 ^ 25 ≤ P) : eps ≤ P / 10 ^ 7 := by
  calc eps ≤ 1 / 10 ^ 25 / 10 ^ 7 := by unfold eps; norm_num
    _ ≤ _ := by gcongr

theorem const_le {P : ℝ} (hP : 1 / 10 ^ 25 ≤ P) :
    2 * (kap ^ 6 + 230 * kap / eps) ≤ P ^ 2 / 10 ^ 6 := by
  calc 2 * (kap ^ 6 + 230 * kap / eps) ≤ (1 / 10 ^ 25) ^ 2 / 10 ^ 6 := by unfold kap eps; norm_num
    _ ≤ _ := by gcongr

/-- **The gaps are not always at most `(2 + 10⁻⁶⁰⁰) / k`.** -/
theorem not_tight (hv : Function.Injective v) (hk : 3 ≤ k) : ¬Tight v α (kap ^ 6) := by
  classical
  intro hT
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  -- few runners
  rcases le_or_gt (k : ℝ) (10 ^ 20) with hsmall | hbig
  · have h1 : (1 : ℝ) / 10 ^ 25 ≤ 1 / k :=
      one_div_le_one_div_of_le hk0 (hsmall.trans (by norm_num))
    exact step_one hv hk rfl kap_pos kap_le eps_pos hT (eps_le h1) (const_le h1)
  -- the fastest runners
  obtain ⟨S, hSc, hS⟩ := exists_top v ⌈(k : ℝ) / 10 ^ 20⌉₊ (by
    rw [Nat.ceil_le]; exact div_le_self hk0.le (by norm_num))
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = S.card / k := ⟨_, rfl⟩
  have hPl : 1 / 10 ^ 20 ≤ P := by
    rw [hP, hSc, le_div_iff₀ hk0]
    calc _ = (k : ℝ) / 10 ^ 20 := by ring
      _ ≤ _ := Nat.le_ceil _
  have hPu : P ≤ 2 / 10 ^ 20 := by
    rw [hP, hSc, div_le_iff₀ hk0]
    calc _ ≤ (k : ℝ) / 10 ^ 20 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (k : ℝ) / 10 ^ 20 + k / 10 ^ 20 := by
          gcongr; rw [le_div_iff₀ (by positivity)]; linarith
      _ = _ := by ring
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hPl
  have hP1 : P ≤ 1 / 1000 := hPu.trans (by norm_num)
  have hκ6 : kap ^ 6 ≤ 1 := pow_le_one₀ kap_pos.le kap_le
  -- the threshold
  have hex : ∃ n : ℕ, ENNReal.ofReal (P / 10) < prob (Slow v α S (2 ^ n * k)) := by
    obtain ⟨n, hn⟩ := exists_slow (α := α) hv hk S
    refine ⟨n, lt_of_lt_of_le ?_ hn⟩
    rw [prob_const, ← hP, ofReal_lt_ofReal_iff hP0]; linarith
  have h0 : prob (Slow v α S (2 ^ 0 * k)) ≤ ENNReal.ofReal (P / 10) := by
    calc _ ≤ prob (fun i t => i ∈ S ∧ ∃ m ∈ S, m ≠ i ∧ (Succ v α i m t ∨ Succ v α m i t)) := by
          refine prob_mono (.of_forall fun t i ⟨hi, m, hm, hs, h⟩ => ⟨hi, m, ?_, hm, hs⟩)
          refine hS i hi m (lt_of_le_of_ne (not_lt.1 fun h1 => ?_) (hv.ne hm.symm))
          have h2 : (v m : ℝ) + 1 ≤ v i := by exact_mod_cast h1
          have h3 : (k : ℝ) * 1 ≤ sl v m i := mul_le_mul_of_nonneg_left (by linarith) hk0.le
          linarith
      _ ≤ _ := prob_neighbour_le hv hκ6 hT S S
      _ ≤ _ := by rw [← hP]; exact ofReal_le_ofReal (by nlinarith)
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => by
    have := Nat.find_spec hex
    rw [h] at this
    exact this.not_ge h0
  obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℝ, β₀ = 2 ^ n * k := ⟨_, rfl⟩
  have h1 : prob (Slow v α S β₀) ≤ ENNReal.ofReal (P / 10) := by
    rw [hβ₀]; exact not_lt.1 (Nat.find_min hex (by omega))
  have h2 : ENNReal.ofReal (P / 10) < prob (Slow v α S (2 * β₀)) := by
    have := Nat.find_spec hex
    rwa [hn, pow_succ', mul_assoc, ← hβ₀] at this
  have hβ₀0 : 0 < β₀ := by rw [hβ₀]; positivity
  -- the first step
  obtain ⟨β₁, hβ₁⟩ : ∃ β₁, β₁ = β₀ / (1000 * P) := ⟨_, rfl⟩
  have hβ₁0 : 0 < β₁ := by rw [hβ₁]; positivity
  obtain ⟨U₁, hU₁⟩ : ∃ U₁ : Finset (Fin k), ∀ m, m ∈ U₁ ↔ ∃ i ∈ S, β₁ ≤ sl v i m :=
    ⟨Finset.univ.filter fun m => ∃ i ∈ S, β₁ ≤ sl v i m, by simp⟩
  have hU₁S : U₁ ⊆ S := fun m hm => by
    obtain ⟨i, hi, h⟩ := (hU₁ m).1 hm
    exact hS i hi m (lt_of_sl_pos (hβ₁0.trans_le h))
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℝ, P₁ = U₁.card / k := ⟨_, rfl⟩
  have h3 : P / 10 ^ 5 ≤ P₁ := by
    have h4 : (1 : ℝ) / 10 ^ 25 ≤ P := le_trans (by norm_num) hPl
    rw [hP₁]
    exact step hv hk hP hP0 hP1 kap_pos kap_le eps_pos hT (eps_le h4) (const_le h4) hβ₀0 hS
      (fun i hi m hm => (hU₁ m).2 ⟨i, hi, hβ₁ ▸ hm⟩) h1
  have hP₁0 : 0 < P₁ := lt_of_lt_of_le (by positivity) h3
  have hP₁P : P₁ ≤ P := by
    rw [hP₁, hP]
    have : (U₁.card : ℝ) ≤ S.card := by exact_mod_cast Finset.card_le_card hU₁S
    gcongr
  have hP₁l : 1 / 10 ^ 25 ≤ P₁ := le_trans (by linarith) h3
  -- the second step
  obtain ⟨β₂, hβ₂⟩ : ∃ β₂, β₂ = β₁ / (1000 * P₁) := ⟨_, rfl⟩
  have hβ₂0 : 0 < β₂ := by rw [hβ₂]; positivity
  obtain ⟨U₂, hU₂⟩ : ∃ U₂ : Finset (Fin k), ∀ m, m ∈ U₂ ↔ ∃ i ∈ U₁, β₂ ≤ sl v i m :=
    ⟨Finset.univ.filter fun m => ∃ i ∈ U₁, β₂ ≤ sl v i m, by simp⟩
  have hup : ∀ i ∈ U₁, ∀ m, v i < v m → m ∈ U₁ := fun i hi m him => by
    obtain ⟨j, hj, h⟩ := (hU₁ i).1 hi
    refine (hU₁ m).2 ⟨j, hj, ?_⟩
    have h4 : 0 < sl v i m := mul_pos hk0 (by
      have : (v i : ℝ) < v m := by exact_mod_cast him
      linarith)
    linarith [sl_add (v := v) j i m]
  have hU₂U : U₂ ⊆ U₁ := fun m hm => by
    obtain ⟨i, hi, h⟩ := (hU₂ m).1 hm
    exact hup i hi m (lt_of_sl_pos (hβ₂0.trans_le h))
  have h4 : prob (Slow v α U₁ β₁) ≤ ENNReal.ofReal (P₁ / 10) := by
    calc _ ≤ prob (fun i t => i ∈ U₁ ∧ ∃ m ∈ S, m ≠ i ∧ (Succ v α i m t ∨ Succ v α m i t)) := by
          refine prob_mono (.of_forall fun t i ⟨hi, m, hm, hs, h⟩ => ⟨hi, m, ?_, hm, hs⟩)
          obtain ⟨j, hj, hji⟩ := (hU₁ i).1 hi
          exact hS j hj m (lt_of_sl_pos (v := v) (by linarith [sl_add (v := v) j m i]))
      _ ≤ _ := prob_neighbour_le hv hκ6 hT U₁ S
      _ ≤ _ := by rw [← hP, ← hP₁]; exact ofReal_le_ofReal (by nlinarith)
  obtain ⟨P₂, hP₂⟩ : ∃ P₂ : ℝ, P₂ = U₂.card / k := ⟨_, rfl⟩
  have h5 : P₁ / 10 ^ 5 ≤ P₂ := by
    rw [hP₂]
    exact step hv hk hP₁ hP₁0 (hP₁P.trans hP1) kap_pos kap_le eps_pos hT (eps_le hP₁l)
      (const_le hP₁l) hβ₁0 hup (fun i hi m hm => (hU₂ m).2 ⟨i, hi, hβ₂ ▸ hm⟩) h4
  have hP₂0 : 0 < P₂ := lt_of_lt_of_le (by positivity) h5
  -- the contradiction
  have hc0 : (0 : ℝ) < U₂.card := by
    rw [hP₂] at hP₂0
    exact (div_pos_iff_of_pos_right hk0).1 hP₂0
  have hL : 45000 * (k : ℝ) / U₂.card = 45000 / P₂ := by rw [hP₂]; field_simp
  have hL1 : 45000 / P₂ + 2 ≤ 45 * 10 ^ 8 / P₁ + 2 := by
    have : 45000 / P₂ ≤ 45000 / (P₁ / 10 ^ 5) := by gcongr
    calc _ ≤ 45000 / (P₁ / 10 ^ 5) + 2 := by gcongr
      _ = _ := by field_simp; ring
  have hL2 : 45 * 10 ^ 8 / P₁ + 2 ≤ 46 * 10 ^ 8 / P₁ := by
    have : 2 ≤ 10 ^ 8 / P₁ := by rw [le_div_iff₀ hP₁0]; linarith
    calc _ ≤ 45 * 10 ^ 8 / P₁ + 10 ^ 8 / P₁ := by gcongr
      _ = _ := by ring
  have hL3 := hL1.trans hL2
  refine h2.not_ge (prob_slow_le hv hk hP hP0 hP1 kap_pos kap_le eps_pos (by unfold eps; norm_num) hT
    (const_le (le_trans (by norm_num) hPl)) hS (fun i hi m hm => (hU₁ m).2 ⟨i, hi, hm⟩)
    (fun m => (hU₁ m).1) (fun m => (hU₂ m).1) hU₂U (Finset.card_le_card (hU₂U.trans hU₁S))
    (by exact_mod_cast hc0) hβ₀0 ?_ hβ₂0 rfl ?_ ?_)
  · rw [hβ₁, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hL, hβ₂, hβ₁]
    calc _ ≤ 4 * (β₀ * (46 * 10 ^ 8 / P₁)) := by gcongr
      _ = β₀ / P₁ * (184 * 10 ^ 8) := by ring
      _ ≤ β₀ / P₁ * (1 / (10 ^ 9 * P)) := by
          gcongr
          rw [le_div_iff₀ (by positivity)]
          linarith
      _ = _ := by field_simp; ring
  · rw [hL]
    calc _ ≤ 4 * (eps * (46 * 10 ^ 8 / (1 / 10 ^ 25))) := by
          have := eps_pos
          gcongr
          refine hL3.trans ?_
          gcongr
      _ ≤ _ := by unfold eps; norm_num

/-! ### Theorem 1.1 -/

theorem kap_pow : kap ^ 6 = 1 / 10 ^ 600 := by
  rw [kap, div_pow, one_pow, ← pow_mul]

/-- **At some time some arc of length more than `(2 + 10⁻⁶⁰⁰) / k` contains no runner**: the arc between
two consecutive runners `i` and `j`. -/
theorem exists_large_gap (hv : Function.Injective v) (hk : 3 ≤ k) (α : Fin k → ℝ) :
    ∃ i j t, i ≠ j ∧ Succ v α i j t ∧ (2 + 1 / 10 ^ 600) / k < disp v α i j t := by
  have h := not_tight (α := α) hv hk
  unfold Tight at h
  push Not at h
  obtain ⟨i, j, t, h1, h2, h3⟩ := h
  refine ⟨i, j, t, h1, h2, ?_⟩
  rw [div_lt_iff₀ (card_pos_of i), mul_comm, ← kap_pow]
  exact h3

/-- Theorem 1.1 for the free-shift separation of a family of distinct integer speeds. -/
theorem separation_family (hv : Function.Injective v) (hk : 3 ≤ k) :
    (1 + 1 / (2 * 10 ^ 600)) / k ≤ freeSep fun (i : Fin k) (t : Circ) => v i • t := by
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  by_contra hcon
  obtain ⟨α, hα⟩ := exists_lt_of_freeSep_lt (not_le.1 hcon)
  choose a ha using fun i => QuotientAddGroup.mk_surjective (α i)
  obtain ⟨i, j, t, -, hs, hlt⟩ := exists_large_gap hv hk a
  refine absurd (disp_le_of_cover (ℓ := (1 + 1 / (2 * 10 ^ 600)) / k) (fun z => ?_) hs)
    (not_le.2 (lt_of_eq_of_lt ?_ hlt))
  · obtain ⟨m, hm⟩ := hα ((-z : ℝ) : Circ) ((t : ℝ) : Circ)
    refine ⟨m, ?_⟩
    have h1 : ((-z : ℝ) : Circ) + α m + v m • ((t : ℝ) : Circ)
        = -((z - pos v a m t : ℝ) : Circ) := by
      rw [← ha m, ← AddCircle.coe_neg, ← AddCircle.coe_zsmul]
      change ((-z : ℝ) : Circ) + ((a m : ℝ) : Circ) + _ = _
      rw [← AddCircle.coe_add, ← AddCircle.coe_add]
      congr 1
      rw [pos, zsmul_eq_mul]; ring
    rw [h1, norm_neg] at hm
    exact hm.le
  · generalize (10 : ℝ) ^ 600 = N
    ring

/-- **Theorem 1.1, for one set of speeds.** `k Γ(V) ≥ 1 + 10⁻⁶⁰⁰ / 2` for every set `V` of `k ≥ 3`
integers. -/
theorem separation (V : Finset ℤ) (hV : 3 ≤ V.card) :
    1 + 1 / (2 * 10 ^ 600) ≤ V.card * Gamma V := by
  have e : Fin V.card ≃ V := (Finset.equivFinOfCardEq rfl).symm
  have h := separation_family (v := fun i => (e i).1) (Subtype.val_injective.comp e.injective) hV
  have h1 : Gamma V = freeSep fun (i : Fin V.card) (t : Circ) => (e i).1 • t := by
    unfold Gamma freeSep
    refine (Equiv.iInf_congr (Equiv.arrowCongr e.symm (Equiv.refl Circ)) fun α => ?_)
    refine iSup_congr fun p => ?_
    refine e.iInf_congr fun i => ?_
    simp
  rw [h1, ← div_le_iff₀' (by exact_mod_cast (by omega : 0 < V.card))]
  exact h

/-- **Theorem 1.1 (uniform separation), with the constant `10⁻⁶⁰⁰ / 2`.** -/
theorem uniform_separation (hk : 3 ≤ k) : 1 + 1 / (2 * 10 ^ 600) ≤ aConst k := by
  have : Nonempty {V : Finset ℤ // V.card = k} :=
    ⟨⟨(Finset.range k).map ⟨Nat.cast, Nat.cast_injective⟩, by simp⟩⟩
  refine le_ciInf fun ⟨V, hV⟩ => ?_
  have h := separation V (hV ▸ hk)
  rwa [hV] at h

/-- The weaker bound `a_k ≥ 1 + 10⁻³⁰⁰⁰⁰⁰⁰⁰⁰ / 2` of an earlier draft of the paper, for every `k ≥ 3`. -/
theorem uniform_separation_paper (hk : 3 ≤ k) :
    1 + 1 / 2 * (10 : ℝ) ^ (-300000000 : ℤ) ≤ aConst k := by
  refine le_trans ?_ (uniform_separation hk)
  have h1 : (10 : ℝ) ^ (-300000000 : ℤ) ≤ 10 ^ (-600 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2 : (10 : ℝ) ^ (-600 : ℤ) = 1 / 10 ^ 600 := by
    rw [zpow_neg, one_div, zpow_ofNat]
  rw [h2] at h1
  generalize (10 : ℝ) ^ (-300000000 : ℤ) = M at *
  generalize (10 : ℝ) ^ 600 = N at *
  calc 1 + 1 / 2 * M ≤ 1 + 1 / 2 * (1 / N) := by linarith
    _ = _ := by ring

/-- **Theorem 1.1, first sentence**: `inf_{k ≥ 3} a_k > 1`. -/
theorem one_lt_iInf_aConst : 1 < ⨅ k : {k : ℕ // 3 ≤ k}, aConst k := by
  have : Nonempty {k : ℕ // 3 ≤ k} := ⟨⟨3, le_rfl⟩⟩
  refine lt_of_lt_of_le ?_ (le_ciInf fun k => uniform_separation k.2)
  exact lt_add_of_pos_right 1 (by positivity)

/-- The uniform separation in every rank. -/
theorem uniform_separation_rank {r : ℕ} (V : Finset (Fin r → ℤ)) (hV : 3 ≤ V.card) :
    1 + 1 / (2 * 10 ^ 600) ≤ V.card * GammaRank V :=
  (uniform_separation hV).trans (aConst_le_rank V)

/-- The uniform separation for distinct real speeds and real time. -/
theorem uniform_separation_real (hk : 3 ≤ k) {v : Fin k → ℝ} (hv : Function.Injective v) :
    1 + 1 / (2 * 10 ^ 600) ≤ k * freeSep fun (i : Fin k) (t : ℝ) => ((v i * t : ℝ) : Circ) :=
  (uniform_separation hk).trans ((isGLB_real (by omega)).1 ⟨v, hv, rfl⟩)

end Paper2
