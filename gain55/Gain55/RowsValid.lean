module

public import Gain55.RowsData

@[expose] public section

/-!
The conditions (27) on every row of the parameter file, at every prime, and the comparisons at
2048 of Section 8, "Primes above 2048". The kernel checks them in ℚ. Logarithms are bounded by
comparing powers with powers of two.
-/

noncomputable section
namespace LonelyRunner.Gain55

/-! ### Logarithms -/

/-- x^m ≤ 2^k gives an upper bound on log x. -/
theorem rows_log_le {x : ℝ} {m k : ℕ} (hx : 0 < x) (hm : 0 < m) (h : x^m ≤ 2^k) :
    Real.log x ≤ k/m*0.6931471808 := by
  have h₁ := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h₁
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₂ := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm']
  linarith

/-- 2^k ≤ x^m gives a lower bound on log x. -/
theorem rows_le_log {x : ℝ} {m k : ℕ} (hm : 0 < m) (h : 2^k ≤ x^m) :
    k/m*0.6931471803 ≤ Real.log x := by
  have h₁ := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at h₁
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have h₂ := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  rw [div_mul_eq_mul_div, div_le_iff₀ hm']
  linarith

private theorem cast_le {a b : ℚ} (h : a ≤ b) : (a:ℝ) ≤ b := by exact_mod_cast h
private theorem cast_lt {a b : ℚ} (h : a < b) : (a:ℝ) < b := by exact_mod_cast h

/-! ### The caps above 7 -/

theorem largeEnd_ge (p : ℕ) : 0.1136 ≤ largeEnd p := by
  unfold largeEnd
  split <;> norm_num

theorem largeEnd_far {p : ℕ} (hp : 53 ≤ p) : largeEnd p = 0.1136 + 1/p := by
  unfold largeEnd
  split <;> first | rfl | omega

theorem largeEnd_le {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : largeEnd p ≤ 0.148848 := by
  by_cases h : 53 ≤ p
  · rw [largeEnd_far h]
    have : 1/(p:ℝ) ≤ 1/53 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast h)
    linarith
  · push Not at h
    interval_cases p <;> first | (exact absurd hp (by decide)) | norm_num [largeEnd]

theorem largeCap_nonneg {p : ℕ} (hp : 7 < p) {J : ℝ} (hJ : 0 ≤ J) : 0 ≤ largeCap p J := by
  have h := largeEnd_ge p
  have hp' : (0:ℝ) < p - 1 := by
    have : (7:ℝ) < p := by exact_mod_cast hp
    linarith
  have : 0 ≤ (p:ℝ)/(4*((p:ℝ)-1))*largeEnd p := by positivity
  exact le_min (by linarith) (by linarith)

theorem largeCap_le {p : ℕ} (hp : p.Prime) (h7 : 7 < p) (J : ℝ) :
    largeCap p J ≤ 0.093848 + J :=
  (min_le_left _ _).trans (by linarith [largeEnd_le hp h7])

/-- The cap (19) decreases in p from 53 on. -/
theorem largeCap_anti {p q : ℕ} (hq : 53 ≤ q) (h : q ≤ p) (J : ℝ) :
    largeCap p J ≤ largeCap q J := by
  have hq' : (53:ℝ) ≤ q := by exact_mod_cast hq
  have h' : (q:ℝ) ≤ p := by exact_mod_cast h
  have h₁ : largeEnd p ≤ largeEnd q := by
    rw [largeEnd_far hq, largeEnd_far (hq.trans h)]
    have := one_div_le_one_div_of_le (by linarith) h'
    linarith
  have h₂ : (p:ℝ)/(4*((p:ℝ)-1)) ≤ q/(4*((q:ℝ)-1)) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h₃ := mul_le_mul h₂ h₁ (by linarith [largeEnd_ge p])
    (div_nonneg (by linarith) (by linarith))
  exact min_le_min (by linarith) (by linarith)

/-! ### The check on one row -/

namespace BoxRow
variable (r : BoxRow)

/-- ℓ₀. -/
def ellQ : ℚ := r.ellLo/1000000

/-- ρ. -/
def reserveQ : ℚ := 4/(3*((min r.Ps (19*r.Y/20) : ℕ)+1))

/-- λ + B(x₀). -/
def denQ : ℚ :=
  r.lam/1000 + max (10000/3734*max 0 (30/100*r.ellQ - (18/10*r.ellQ + 80/100)/(19/10*r.Y)) : ℚ)
    (4/10*max 0 (r.ellQ - r.reserveQ) : ℚ)

/-- γ = d₀/(λ+B(x₀)), exactly. -/
def gamQ : ℚ := r.d0/100/r.denQ

/-- 64 log₂ Y, rounded down. -/
def logY : ℕ := Nat.log2 (r.Y^64)

/-- An upper bound on G(P₀) = T + γ log(2048/Y). -/
def priceQ : ℚ := r.T + r.gamQ*((11 - r.logY/64)*(6931471808/10000000000))

/-- The cap at 2048. -/
def tailCapQ : ℚ :=
  min (1136/10000 + 1/2048 - 55/1000 + r.jHi/1000000 : ℚ)
    (1136/10000 + 1/2048 - 2*(55/1000) + 2*(r.jHi/1000000) +
      2048/(4*(2048-1))*(1136/10000 + 1/2048) : ℚ)

/-- 4 log₂(2048c/1.016), rounded down. -/
def logCap : ℕ := Nat.log2 ⌊(2048*r.tailCapQ/(1016/1000))^4⌋.toNat

end BoxRow

/-- The ranges of the parameters and (27), with rational bounds on the logarithms. -/
def RowValidOK (r : BoxRow) : Prop :=
  (0 < r.lam ∧ r.lam ≤ 700 ∧ 0 < r.T ∧ 100 < r.d0 ∧ r.xi ≤ 500) ∧
  (64 ≤ r.Y ∧ r.Y ≤ 1024 ∧ 11 ≤ r.Ps ∧ r.Ps ≤ 300) ∧
  (2^r.logY ≤ r.Y^64 ∧ r.Y^64 ≤ 2^(r.logY+1) ∧ r.logY ≤ 704) ∧
  r.gamQ*(((r.logY+1 : ℕ):ℚ)/64*(6931471808/10000000000)) ≤ r.T ∧
  732/1000*(1 + r.gamQ/r.T*(29/27*(6931471808/10000000000))) ≤ 1 ∧
  (∀ p ∈ [2,3,5,7], r.gamQ*(smallCap r.jLo p/1000000) < 1) ∧
  r.gamQ*(93848/1000000 + r.jHi/1000000) < 1

/-- The comparisons of Section 8 at 2048. -/
def RowTailOK (r : BoxRow) : Prop :=
  r.gamQ*r.tailCapQ ≤ 42/100 ∧
  r.priceQ ≤ 72/10*(11*(6931471803/10000000000)) ∧
  4 ≤ 2048*r.tailCapQ ∧
  4*r.priceQ/2048 + 1 < 19/10*(6931471803/10000000000) ∧
  2^r.logCap ≤ (2048*r.tailCapQ/(1016/1000))^4 ∧
  r.tailCapQ*r.priceQ + 1 < r.logCap/4*(6931471803/10000000000) ∧
  8*r.priceQ/2048 < 22/100

instance (r : BoxRow) : Decidable (RowValidOK r) := by unfold RowValidOK; infer_instance
instance (r : BoxRow) : Decidable (RowTailOK r) := by unfold RowTailOK; infer_instance

/-- The kernel check of (27) on all 472 rows. -/
theorem boxRows_valid : ∀ r ∈ boxRows, RowValidOK r := by decide +kernel

/-- The kernel check of the comparisons at 2048 on all 472 rows. -/
theorem boxRows_tail : ∀ r ∈ boxRows, RowTailOK r := by decide +kernel

/-! ### Soundness -/

namespace BoxRow
variable {r : BoxRow}

/-- γ of the row is the rational number gamQ. -/
theorem gam_eq (hr : r ∈ boxRows) : r.params.gam = (r.gamQ : ℝ) := by
  have hY : (64:ℝ) ≤ r.Y := by exact_mod_cast (boxRows_valid r hr).2.1.1
  have h2 : 2 ≤ r.params.x0 := by
    simp only [EulerParams.x0, params]; linarith
  unfold EulerParams.gam EulerParams.B selectionProfile
  rw [ite_eq_left h2]
  simp only [EulerParams.x0, EulerParams.reserve, params, gamQ, denQ, ellQ, reserveQ]
  push_cast
  norm_num

/-- γ and its denominator λ + B(x₀) are positive. -/
theorem gamQ_pos (hr : r ∈ boxRows) :
    (0:ℝ) < r.gamQ ∧ 0 < r.params.lam + r.params.B r.params.x0 := by
  obtain ⟨⟨h₁, -, -, h₂, -⟩, ⟨hY, -⟩, -⟩ := boxRows_valid r hr
  have hl : 0 < r.params.lam := by
    have : (0:ℝ) < r.lam := by exact_mod_cast h₁
    simp only [params]; positivity
  have hB : 0 ≤ r.params.B r.params.x0 := le_max_of_le_left (by positivity)
  have hd : 0 < r.params.d0 := by
    have : (100:ℝ) < r.d0 := by exact_mod_cast h₂
    simp only [params]; positivity
  refine ⟨?_, by linarith⟩
  rw [← gam_eq hr]
  exact div_pos hd (by linarith)

/-- Upper bounds on log Y and log(2048/Y). -/
theorem log_Y (hr : r ∈ boxRows) :
    Real.log r.Y ≤ ((r.logY+1 : ℕ):ℝ)/64*0.6931471808 ∧
      Real.log (2048/r.Y) ≤ (11 - r.logY/64)*0.6931471808 := by
  obtain ⟨-, ⟨hY, -⟩, ⟨h₁, h₂, h₃⟩, -⟩ := boxRows_valid r hr
  have hY' : (0:ℝ) < r.Y := by exact_mod_cast (by omega : 0 < r.Y)
  constructor
  · exact_mod_cast rows_log_le (m := 64) hY' (by norm_num) (by exact_mod_cast h₂)
  · have h := Real.log_le_log (by positivity) (show (2:ℝ)^r.logY ≤ (r.Y:ℝ)^64 by exact_mod_cast h₁)
    rw [Real.log_pow, Real.log_pow] at h
    push_cast at h
    rw [Real.log_div (by norm_num) hY'.ne', EulerProduct.log_2048]
    have h₃' : (r.logY:ℝ) ≤ 704 := by exact_mod_cast h₃
    have := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show (0:ℝ) ≤ 11 - r.logY/64 by linarith)
    linarith

/-- Display (27) on every row and at every prime, with the caps of the strip. -/
theorem valid (hr : r ∈ boxRows) : r.params.Valid r.cap := by
  obtain ⟨⟨a₁, a₂, a₃, a₄, a₅⟩, ⟨b₁, b₂, b₃, b₄⟩, -, c₁, c₂, c₃, c₄⟩ := boxRows_valid r hr
  obtain ⟨g₀, gd⟩ := gamQ_pos hr
  have hT : (0:ℝ) < r.T := by exact_mod_cast a₃
  have c₁' := cast_le c₁
  have c₂' := cast_le c₂
  have c₄' := cast_lt c₄
  push_cast at c₁' c₂' c₄'
  refine ⟨?_, hT, ?_, ?_, ?_, ⟨b₁, b₂⟩, ⟨b₃, b₄⟩, gd, ?_, ?_, ?_, ?_⟩
  · have : (r.lam:ℝ) ≤ 700 := by exact_mod_cast a₂
    exact ⟨by simp only [params]; positivity, by simp only [params]; linarith⟩
  · have : (100:ℝ) < r.d0 := by exact_mod_cast a₄
    simp only [params]; linarith
  · have : (r.xi:ℝ) ≤ 500 := by exact_mod_cast a₅
    exact ⟨by simp only [params]; positivity, by simp only [params]; linarith⟩
  · simp only [params]; positivity
  · have h := mul_le_mul_of_nonneg_left (log_Y hr).1 g₀.le
    unfold EulerParams.base
    rw [gam_eq hr]
    simp only [params]
    norm_num at h c₁' ⊢
    linarith
  · have h : Real.log (4/1.9) ≤ (29:ℕ)/(27:ℕ)*0.6931471808 :=
      rows_log_le (by norm_num) (by norm_num) (by norm_num)
    have h' := mul_le_mul_of_nonneg_left h (div_pos g₀ hT).le
    rw [gam_eq hr]
    simp only [params]
    norm_num at h' c₂' ⊢
    linarith
  · intro p hp
    unfold cap stripCap
    split_ifs with h7
    · positivity
    · exact largeCap_nonneg (not_le.mp h7) (by positivity)
  · intro p hp
    rw [gam_eq hr]
    unfold cap stripCap
    split_ifs with h7
    · have hm : p ∈ [2,3,5,7] := by
        interval_cases p <;> first | decide | exact absurd hp (by decide)
      have h := cast_lt (c₃ p hm)
      push_cast at h
      exact h
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (largeCap_le hp (not_le.mp h7) _) g₀.le) ?_
      norm_num at c₄' ⊢
      exact c₄'

theorem tailCap_eq (r : BoxRow) : r.tailCap = (r.tailCapQ : ℝ) := by
  unfold tailCap largeCap tailCapQ
  rw [largeEnd_far (by norm_num)]
  push_cast
  norm_num

/-- The caps above 2048 are at most the cap at 2048. -/
theorem cap_le_tailCap (r : BoxRow) {p : ℕ} (hp : 2048 < p) : r.cap p ≤ r.tailCap := by
  unfold cap stripCap
  rw [ite_eq_right (by omega)]
  exact largeCap_anti (by norm_num) hp.le _

theorem tailPrice_le (hr : r ∈ boxRows) : r.params.tailPrice ≤ (r.priceQ : ℝ) := by
  have h := mul_le_mul_of_nonneg_left (log_Y hr).2 (gamQ_pos hr).1.le
  unfold EulerParams.tailPrice priceQ
  rw [gam_eq hr]
  simp only [params]
  push_cast
  norm_num at h ⊢
  linarith

/-- The comparisons at 2048 on every row, for the common cap c = α at 2048. -/
theorem tailOK (hr : r ∈ boxRows) : EulerTailOK r.params r.tailCap := by
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := boxRows_tail r hr
  have hG := tailPrice_le hr
  have b₁ := cast_le a₁
  have b₂ := cast_le a₂
  have b₃ := cast_le a₃
  have b₄ := cast_lt a₄
  have b₅ := cast_le a₅
  have b₆ := cast_lt a₆
  have b₇ := cast_lt a₇
  push_cast at b₁ b₂ b₃ b₄ b₅ b₆ b₇
  rw [tailCap_eq]
  have hc : (0:ℝ) ≤ r.tailCapQ := by linarith
  constructor
  · rw [gam_eq hr]; linarith
  · rw [EulerProduct.log_2048]; linarith [Real.log_two_gt_d9]
  · exact b₃
  · have h : ((19:ℕ):ℝ)/(10:ℕ)*0.6931471803 ≤ Real.log (4/1.016) :=
      rows_le_log (by norm_num) (by norm_num)
    push_cast at h
    linarith
  · have h := rows_le_log (by norm_num) b₅
    have e : 2048*(r.tailCapQ:ℝ)/(1016/1000) = 2048*r.tailCapQ/1.016 := by norm_num
    rw [e] at h
    push_cast at h
    linarith [mul_le_mul_of_nonneg_left hG hc]
  · linarith

end BoxRow
end LonelyRunner.Gain55
