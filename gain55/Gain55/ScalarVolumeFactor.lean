module

public import Gain55.ScalarVolumeExp
public import Gain55.EulerProductLocal

@[expose] public section

/-!
The step function that bounds one factor V_p(x), p ≤ P_s, and the residual term at p: soundness
of `svLevels` and `svPrime`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open EulerProduct

variable {E : EulerParams} {a : ℕ → ℝ} {p : ℕ}

/-! ### A finite bound for the series -/

private theorem full_add (hE : E.Valid a) (p J i : ℕ) :
    E.full p (J+i) ≤ E.full p J + i*(E.gam*Real.log p) := by
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) (gam_log_nonneg hE p)
  have h₁ : E.T ≤ E.full p J := le_max_left _ _
  have h₂ : E.base + E.gam*(J*Real.log p) ≤ E.full p J := le_max_right _ _
  refine max_le (by linarith) ?_
  push_cast
  linarith

/-- V_p(x) with the series cut at the level J. The later terms use the full price, and the last
subtracted term is D_J. -/
theorem sv_smallFactor_le (hE : E.Valid a) (hp : p.Prime) (θ : ℝ) (J : ℕ) (x : ℝ) :
    E.smallFactor θ (a p) p x ≤ 1 - 1/p + Real.exp θ*(
      (∑ i ∈ range J, Real.exp (a p*(E.small p (i+1) x - E.low1 p))/(p:ℝ)^(i+1)) +
      Real.exp (a p*(E.full p J - E.low1 p))*(p:ℝ)^(E.gam*a p)/
        ((p:ℝ)^J*(p - (p:ℝ)^(E.gam*a p))) -
      ∑ i ∈ range J, Real.exp (a p*(E.low p (i+1) - E.low1 p))/(p:ℝ)^(i+2)) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have ha := hE.cap_nonneg p hp
  set u := (p:ℝ)^(E.gam*a p) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hp0 _
  have hr := rpow_ratio_lt_one hE hp
  rw [Real.rpow_sub_one hp0.ne', ← hu] at hr
  have hup : u < p := (div_lt_one hp0).mp hr
  set c : ℕ → ℝ := fun j => Real.exp (a p*(E.small p (j+1) x - E.low1 p))/(p:ℝ)^(j+1) with hc
  set f : ℕ → ℝ := fun j => E.floorPrev (a p) p j/(p:ℝ)^(j+1) with hf
  set K := Real.exp (a p*(E.full p J - E.low1 p))/(p:ℝ)^J with hK
  have hf0 : ∀ j, 0 ≤ f j := fun j => div_nonneg (by
    cases j with
    | zero => exact le_rfl
    | succ j => exact (Real.exp_pos _).le) (by positivity)
  have hc0 : ∀ j, 0 ≤ c j := fun j => by positivity
  have hcJ : ∀ i, c (i+J) ≤ K*(u/p)^(i+1) := fun i => by
    have h₁ := small_le_full hE hp.pos (j := i+J+1) (by omega) x
    have h₂ := full_add hE p J (i+1)
    rw [show J+(i+1) = i+J+1 by ring] at h₂
    have h₃ : a p*(E.small p (i+J+1) x - E.low1 p) ≤
        a p*(E.full p J - E.low1 p) + a p*((i+1:ℕ)*(E.gam*Real.log p)) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith) ha
    have h₄ := Real.exp_le_exp.mpr h₃
    rw [Real.exp_add, exp_cap_mul hp.pos, ← hu] at h₄
    calc c (i+J) ≤ Real.exp (a p*(E.full p J - E.low1 p))*u^(i+1)/(p:ℝ)^(i+J+1) :=
          div_le_div_of_nonneg_right h₄ (by positivity)
      _ = _ := by rw [hK, div_pow, div_mul_div_comm, ← pow_add, show i+J+1 = J+(i+1) by ring]
  have hg : HasSum (fun i : ℕ => K*(u/p)^(i+1)) (K*(u/(p-u))) := by
    have h := ((hasSum_geometric_of_lt_one (div_pos hu0 hp0).le hr).mul_left (u/p)).mul_left K
    convert h using 1
    · funext i; rw [pow_succ']
    · have : (p:ℝ) - u ≠ 0 := by linarith
      field_simp
  have hcs' : Summable fun i => c (i+J) :=
    hg.summable.of_nonneg_of_le (fun i => hc0 _) hcJ
  have hcs : Summable c := (summable_nat_add_iff J).1 hcs'
  have hs := summable_small hE hp x
  have hsub : (fun j => (Real.exp (a p*(E.small p (j+1) x - E.low1 p)) -
      E.floorPrev (a p) p j)/(p:ℝ)^(j+1)) = fun j => c j - f j := by
    funext j; rw [hc, hf, sub_div]
  rw [hsub] at hs
  have hfs : Summable f := by
    have := hcs.sub hs
    simpa using this
  have h₁ : ∑' j, c j ≤ (∑ i ∈ range J, c i) + K*(u/(p-u)) := by
    rw [← hcs.sum_add_tsum_nat_add J]
    exact add_le_add le_rfl (hasSum_le hcJ hcs'.hasSum hg)
  have h₂ : ∑ i ∈ range J, Real.exp (a p*(E.low p (i+1) - E.low1 p))/(p:ℝ)^(i+2) ≤ ∑' j, f j := by
    refine le_trans (le_of_eq ?_) (hfs.sum_le_tsum (range (J+1)) fun j _ => hf0 j)
    rw [sum_range_succ']
    simp [hf, EulerParams.floorPrev]
  unfold EulerParams.smallFactor
  rw [hsub, hcs.tsum_sub hfs]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  have e : Real.exp (a p*(E.full p J - E.low1 p))*u/((p:ℝ)^J*(p-u)) = K*(u/(p-u)) := by
    rw [hK, mul_div_mul_comm]
  rw [e]
  linarith

/-! ### Bounds on the prices -/

/-- What the checker knows about a row: bounds in units of 1/Q. -/
structure SvBase (E : EulerParams) (TQ TH X b₀ b₁ h₀ h₁ κ gl gh : ℕ) : Prop where
  T : (TQ:ℝ) = 10^9*E.T
  TH : (TH:ℝ) = 10^9*(E.T/2)
  X : (X:ℝ) = 10^9*(E.xi*E.T)
  base_ge : (b₀:ℝ) ≤ 10^9*E.base
  base_le : 10^9*E.base ≤ b₁
  half_ge : (h₀:ℝ) ≤ 10^9*(E.base/2)
  half_le : 10^9*(E.base/2) ≤ h₁
  kap : 10^9*(E.gam*Real.log (4/1.9)) ≤ κ
  gam_ge : (gl:ℝ) ≤ 10^9*E.gam
  gam_le : 10^9*E.gam ≤ gh

/-- The same for one prime. -/
structure SvPrice (E : EulerParams) (p : ℕ) (α : ℝ) (g₀ g₁ u₀ u₁ al ah : ℕ) : Prop where
  g_ge : (g₀:ℝ) ≤ 10^9*(E.gam*Real.log p)
  g_le : 10^9*(E.gam*Real.log p) ≤ g₁
  u_ge : (u₀:ℝ) ≤ 10^9*E.low1 p
  u_le : 10^9*E.low1 p ≤ u₁
  a_ge : (al:ℝ) ≤ 10^9*α
  a_le : 10^9*α ≤ ah
  a_nonneg : 0 ≤ α

variable {TQ TH X b₀ b₁ h₀ h₁ κ gl gh g₀ g₁ u₀ u₁ al ah : ℕ} {α : ℝ}

private theorem scale_max (x y : ℝ) : (10:ℝ)^9*max x y = max (10^9*x) (10^9*y) :=
  mul_max_of_nonneg _ _ (by norm_num)

private theorem full_le (hB : SvBase E TQ TH X b₀ b₁ h₀ h₁ κ gl gh)
    (hP : SvPrice E p α g₀ g₁ u₀ u₁ al ah) (j : ℕ) :
    10^9*E.full p j ≤ ((max TQ (b₁+j*g₁) : ℕ) : ℝ) := by
  have h := mul_le_mul_of_nonneg_left hP.g_le (Nat.cast_nonneg (α := ℝ) j)
  rw [EulerParams.full, scale_max, Nat.cast_max]
  refine max_le_max hB.T.ge ?_
  push_cast
  linarith [hB.base_le]

private theorem low_le (hB : SvBase E TQ TH X b₀ b₁ h₀ h₁ κ gl gh)
    (hP : SvPrice E p α g₀ g₁ u₀ u₁ al ah) (j : ℕ) :
    10^9*E.low p j ≤ ((max u₁ (j*g₁+h₁) : ℕ) : ℝ) := by
  have h := mul_le_mul_of_nonneg_left hP.g_le (Nat.cast_nonneg (α := ℝ) j)
  rw [EulerParams.low, scale_max, Nat.cast_max]
  refine max_le_max hP.u_le ?_
  push_cast
  linarith [hB.half_le]

private theorem le_low (hB : SvBase E TQ TH X b₀ b₁ h₀ h₁ κ gl gh)
    (hP : SvPrice E p α g₀ g₁ u₀ u₁ al ah) (j : ℕ) :
    ((max u₀ (j*g₀+h₀) : ℕ) : ℝ) ≤ 10^9*E.low p j := by
  have h := mul_le_mul_of_nonneg_left hP.g_ge (Nat.cast_nonneg (α := ℝ) j)
  rw [EulerParams.low, scale_max, Nat.cast_max]
  refine max_le_max hP.u_ge ?_
  push_cast
  linarith [hB.half_ge]

private theorem mid_le (hE : E.Valid a) (hp : 0 < p)
    (hB : SvBase E TQ TH X b₀ b₁ h₀ h₁ κ gl gh)
    (hP : SvPrice E p α g₀ g₁ u₀ u₁ al ah) (j : ℕ) :
    10^9*E.mid p j ≤ ((max (max u₁ (j*g₁+h₁))
      (732*max TQ (b₁+j*g₁+κ)/1000+1) : ℕ) : ℝ) := by
  have hY := Y_pos hE
  have hpj : (0:ℝ) < (p:ℝ)^j := by positivity
  have h := mul_le_mul_of_nonneg_left hP.g_le (Nat.cast_nonneg (α := ℝ) j)
  rw [EulerParams.mid, scale_max, Nat.cast_max]
  refine max_le_max (low_le hB hP j) (le_trans ?_ (sv_le_div _ _))
  have e : E.T + E.gam*Real.posLog (4*(p:ℝ)^j/E.x0) =
      max E.T (E.base + E.gam*(j*Real.log p) + E.gam*Real.log (4/1.9)) := by
    have e₁ : 4*(p:ℝ)^j/E.x0 = (4/1.9)*((p:ℝ)^j/E.Y) := by
      unfold EulerParams.x0; field_simp
    have e₂ : Real.log (4*(p:ℝ)^j/E.x0) = Real.log (4/1.9) + (j*Real.log p - Real.log E.Y) := by
      rw [e₁, Real.log_mul (by norm_num) (by positivity), Real.log_div hpj.ne' hY.ne',
        Real.log_pow]
    rw [Real.posLog, e₂, mul_max_of_nonneg _ _ (gam_pos hE).le, mul_zero, ← max_add_add_left,
      add_zero, EulerParams.base]
    congr 1
    ring
  have h₁ : 10^9*(E.T + E.gam*Real.posLog (4*(p:ℝ)^j/E.x0)) ≤
      ((max TQ (b₁+j*g₁+κ) : ℕ) : ℝ) := by
    rw [e, scale_max, Nat.cast_max]
    refine max_le_max hB.T.ge ?_
    push_cast
    linarith [hB.base_le, hB.kap]
  rw [Nat.cast_mul]
  push_cast at h₁ ⊢
  linarith

/-- `svCost` bounds Q exp(α(F - A)). -/
private theorem svCost_ge {A F : ℝ} {u h : ℕ} (ha : 0 ≤ α) (hah : 10^9*α ≤ ah)
    (hu : (u:ℝ) ≤ 10^9*A) (hh : 10^9*F ≤ h) : 10^9*Real.exp (α*(F-A)) ≤ svCost ah u h := by
  have h₁ := sv_le_sub h u
  have h₂ := sv_le_div (ah*(h-u)) 1000000000
  have h₃ : α*(F-A) ≤ ((ah*(h-u)/1000000000+1 : ℕ) : ℝ)/10^9 := by
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans ?_ h₂
    have h₄ : 10^9*(F-A) ≤ ((h-u : ℕ) : ℝ) := by linarith
    have h₅ := mul_le_mul_of_nonneg_left h₄ ha
    have h₆ := mul_le_mul_of_nonneg_right hah (Nat.cast_nonneg (α := ℝ) (h-u))
    push_cast at h₆ ⊢
    rw [le_div_iff₀ (by norm_num)]
    linarith
  have := sv_exp_le h₃
  rw [le_div_iff₀ (by norm_num)] at this
  rw [mul_comm]
  exact this

/-! ### Jumps -/

/-- The sum of the jumps that are not below x. Positions are in tenths. -/
def svHeight (x : ℝ) : SvJumps → ℝ
  | .nil => 0
  | .cons n d l => (if 10*x ≤ n then (d:ℝ) else 0) + svHeight x l

/-- The sum of all jumps. -/
def svSum : SvJumps → ℕ
  | .nil => 0
  | .cons _ d l => d + svSum l

private theorem svPush_eq (n d : ℕ) (L : SvJumps) : svSum (svPush n d L) = d + svSum L ∧
    ∀ x, svHeight x (svPush n d L) = (if 10*x ≤ n then (d:ℝ) else 0) + svHeight x L := by
  cases L with
  | nil => exact ⟨rfl, fun x => rfl⟩
  | cons m c l =>
    have : svPush n d (.cons m c l) =
      svIf (Nat.ble m n) (.cons m c (.cons n d l)) (.cons n d (.cons m c l)) := rfl
    rw [this, svIf_eq]
    split_ifs
    · refine ⟨by simp only [svSum]; omega, fun x => by simp only [svHeight]; ring⟩
    · exact ⟨rfl, fun x => rfl⟩

/-- The value at the level j: the small price at x costs at most the sum of the jumps beyond x. -/
private theorem small_exp_le (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j)
    {F M U : ℕ} (hF : 10^9*Real.exp (α*(E.full p j - E.low1 p)) ≤ F)
    (hM : 10^9*Real.exp (α*(E.mid p j - E.low1 p)) ≤ M)
    (hU : 10^9*Real.exp (α*(E.low p j - E.low1 p)) ≤ U) (x : ℝ) :
    10^9*Real.exp (α*(E.small p j x - E.low1 p)) ≤
      U + (if 10*x ≤ ((19*p^j : ℕ):ℝ) then ((F-M : ℕ):ℝ) else 0) +
        (if 10*x ≤ ((40*p^j : ℕ):ℝ) then ((M-U : ℕ):ℝ) else 0) := by
  have h₁ := sv_le_sub F M
  have h₂ := sv_le_sub M U
  have h₃ : (0:ℝ) ≤ ((F-M : ℕ):ℝ) := Nat.cast_nonneg _
  have h₄ : (0:ℝ) ≤ ((M-U : ℕ):ℝ) := Nat.cast_nonneg _
  have hpj : (0:ℝ) < (p:ℝ)^j := by positivity
  rw [small_of_pos hj]
  push_cast
  by_cases c₁ : x ≤ 1.9*(p:ℝ)^j
  · rw [ite_eq_left c₁, ite_eq_left (by linarith), ite_eq_left (by linarith)]
    linarith
  · have c₁' : ¬ 10*x ≤ 19*(p:ℝ)^j := fun h => c₁ (by linarith)
    rw [ite_eq_right c₁, ite_eq_right c₁']
    by_cases c₂ : x ≤ 4*(p:ℝ)^j
    · rw [ite_eq_left c₂, ite_eq_left (by linarith)]
      linarith
    · rw [ite_eq_right c₂, ite_eq_right fun h => c₂ (by linarith)]
      linarith

/-! ### The levels -/

/-- The sum of the terms with the prices F_{pj}(x), up to the level n. -/
private def upper (E : EulerParams) (p : ℕ) (α x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, Real.exp (α*(E.small p (i+1) x - E.low1 p))/(p:ℝ)^(i+1)

/-- The sum of the subtracted terms, up to the level n. -/
private def lower (E : EulerParams) (p : ℕ) (α : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, Real.exp (α*(E.low p (i+1) - E.low1 p))/(p:ℝ)^(i+2)

private theorem svLevels_sound (hE : E.Valid a) (hp : 0 < p)
    (hB : SvBase E TQ TH X b₀ b₁ h₀ h₁ κ gl gh) (hP : SvPrice E p α g₀ g₁ u₀ u₁ al ah)
    {θ : ℝ} {et : ℕ} (het : 10^9*Real.exp θ ≤ et) {k : ℕ → ℕ → ℕ → SvJumps → Bool} (n : ℕ) :
    ∀ (A B S : ℕ) (L : SvJumps), S = svSum L →
      svLevels TQ b₁ h₀ h₁ κ p g₀ g₁ u₀ u₁ al ah et k n A B S L = true →
      ∃ A' B' L', k A' B' (svSum L') L' = true ∧ (B':ℝ) ≤ B + 10^9*lower E p α n ∧
        ∀ x, Real.exp θ*(10^9*upper E p α x n + A) + svHeight x L ≤
          Real.exp θ*A' + svHeight x L' := by
  induction n with
  | zero =>
    intro A B S L hS h
    subst hS
    exact ⟨A, B, L, h, by simp [lower], fun x => by simp [upper]⟩
  | succ n ih =>
    intro A B S L hS h
    set q := p^(n+1) with hq
    set F := svCost ah u₀ (max TQ (b₁+(n+1)*g₁)) with hF
    set M := svCost ah u₀ (max (max u₁ ((n+1)*g₁+h₁))
      (732*max TQ (b₁+(n+1)*g₁+κ)/1000+1)) with hM
    set U := svCost ah u₀ (max u₁ ((n+1)*g₁+h₁)) with hU
    set D := svLo (al*(max u₀ ((n+1)*g₀+h₀)-u₁)/1000000000) with hD
    set d₁ := et*(F-M)/(1000000000*q)+1 with hd₁
    set d₂ := et*(M-U)/(1000000000*q)+1 with hd₂
    have h' : svLevels TQ b₁ h₀ h₁ κ p g₀ g₁ u₀ u₁ al ah et k n (A+(U/q+1)) (B+D/(q*p))
        (S+(d₁+d₂)) (.cons (19*q) d₁ (svPush (40*q) d₂ L)) = true := by
      rw [← h]
      symm
      unfold svLevels
      simp only [svForce_eq, svMax_eq]
      rfl
    have hL := svPush_eq (40*q) d₂ L
    obtain ⟨A', B', L', hk, hB', hA'⟩ := ih _ _ _ _ (by rw [svSum, hL.1, hS]; omega) h'
    have hj : 1 ≤ n+1 := by omega
    have hα := hP.a_nonneg
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp
    have hqr : (q:ℝ) = (p:ℝ)^(n+1) := by rw [hq]; push_cast; rfl
    have hq0 : (0:ℝ) < q := by rw [hqr]; positivity
    refine ⟨A', B', L', hk, ?_, fun x => ?_⟩
    · have h₁ := (sv_div_le (al*(max u₀ ((n+1)*g₀+h₀)-u₁)) 1000000000)
      have h₂ : ((al*(max u₀ ((n+1)*g₀+h₀)-u₁)/1000000000 : ℕ) : ℝ)/10^9 ≤
          α*(E.low p (n+1) - E.low1 p) := by
        have h₃ := le_low hB hP (n+1)
        have h₄ : ((max u₀ ((n+1)*g₀+h₀)-u₁ : ℕ) : ℝ) ≤ 10^9*(E.low p (n+1) - E.low1 p) := by
          rcases le_total u₁ (max u₀ ((n+1)*g₀+h₀)) with c|c
          · rw [Nat.cast_sub c]; linarith [hP.u_le]
          · rw [Nat.sub_eq_zero_of_le c]
            have := low1_le_low (E := E) p (n+1)
            push_cast; linarith
        have h₅ : (0:ℝ) ≤ 10^9*(E.low p (n+1) - E.low1 p) := (Nat.cast_nonneg _).trans h₄
        have h₆ := mul_le_mul hP.a_ge h₄ (Nat.cast_nonneg _) (by positivity)
        rw [div_le_iff₀ (by norm_num)]
        refine h₁.trans ?_
        rw [Nat.cast_mul, div_le_iff₀ (by norm_num)]
        push_cast at h₆ ⊢
        linarith
      have h₃ := sv_le_exp h₂
      rw [← hD, div_le_iff₀ (by norm_num)] at h₃
      have h₄ := sv_div_le D (q*p)
      have h₅ : (D:ℝ)/((q*p : ℕ):ℝ) ≤
          10^9*(Real.exp (α*(E.low p (n+1) - E.low1 p))/(p:ℝ)^(n+2)) := by
        rw [Nat.cast_mul, hqr, ← pow_succ, ← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      rw [lower, sum_range_succ, ← lower, mul_add]
      rw [Nat.cast_add] at hB'
      linarith
    · have h₁ := small_exp_le hp hj (α := α) (svCost_ge (A := E.low1 p) hα hP.a_le hP.u_ge
        (full_le hB hP (n+1))) (svCost_ge (A := E.low1 p) hα hP.a_le hP.u_ge
        (mid_le hE hp hB hP (n+1))) (svCost_ge (A := E.low1 p) hα hP.a_le hP.u_ge
        (low_le hB hP (n+1))) x
      rw [← hF, ← hM, ← hU, ← hq] at h₁
      have hx := hA' x
      rw [svHeight, hL.2 x] at hx
      have key : ∀ m : ℕ, Real.exp θ*((m:ℝ)/q) ≤ ((et*m/(1000000000*q)+1 : ℕ) : ℝ) := by
        intro m
        refine le_trans ?_ (sv_le_div _ _)
        rw [← mul_div_assoc, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat, ← div_div]
        refine div_le_div_of_nonneg_right ?_ hq0.le
        rw [le_div_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right het (Nat.cast_nonneg (α := ℝ) m)
        linarith
      have k₁ := key (F-M)
      have k₂ := key (M-U)
      rw [← hd₁] at k₁
      rw [← hd₂] at k₂
      have k₃ := mul_le_mul_of_nonneg_left (sv_le_div U q) (Real.exp_pos θ).le
      have h₂ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₁ hq0.le)
        (Real.exp_pos θ).le
      rw [add_div, add_div, mul_add, mul_add] at h₂
      have k₄ : Real.exp θ*((if 10*x ≤ ((19*q : ℕ):ℝ) then ((F-M : ℕ):ℝ) else 0)/q) ≤
          if 10*x ≤ ((19*q : ℕ):ℝ) then (d₁:ℝ) else 0 := by
        split_ifs
        · exact k₁
        · simp
      have k₅ : Real.exp θ*((if 10*x ≤ ((40*q : ℕ):ℝ) then ((M-U : ℕ):ℝ) else 0)/q) ≤
          if 10*x ≤ ((40*q : ℕ):ℝ) then (d₂:ℝ) else 0 := by
        split_ifs
        · exact k₂
        · simp
      rw [Nat.cast_add A, mul_add, mul_add] at hx
      rw [upper, sum_range_succ, ← upper, ← hqr, mul_add, mul_add, mul_add, ← mul_div_assoc]
      linarith

/-! ### One prime -/

private theorem svPrice_of (hE : E.Valid a) (hB : SvBase E TQ TH X b₀ b₁ h₀ h₁ κ gl gh)
    {L : ℕ} (hL : (L:ℝ) ≤ 10^9*Real.log p) (hL' : 10^9*Real.log p ≤ L+300)
    (hal : (al:ℝ) ≤ 10^9*α) (hah : 10^9*α ≤ ah) (hα : 0 ≤ α) (hg₀ : g₀ = gl*L/1000000000)
    (hg₁ : g₁ = gh*(L+300)/1000000000+1) :
    SvPrice E p α g₀ g₁ (max (max (max TQ (b₀+g₀)-X) TH) (g₀+h₀))
      (max (max (max TQ (b₁+g₁)-X) TH) (g₁+h₁)) al ah := by
  have hg := (gam_pos hE).le
  have hlog : 0 ≤ Real.log p := Real.log_natCast_nonneg p
  have e₀ : (g₀:ℝ) ≤ 10^9*(E.gam*Real.log p) := by
    rw [hg₀]
    refine (sv_div_le _ _).trans ?_
    rw [Nat.cast_mul, div_le_iff₀ (by norm_num)]
    have := mul_le_mul hB.gam_ge hL (Nat.cast_nonneg _) (by positivity)
    push_cast
    linarith
  have e₁ : 10^9*(E.gam*Real.log p) ≤ g₁ := by
    rw [hg₁]
    refine le_trans ?_ (sv_le_div _ _)
    rw [Nat.cast_mul, le_div_iff₀ (by norm_num)]
    have := mul_le_mul hB.gam_le hL' (by positivity) (Nat.cast_nonneg _)
    push_cast
    linarith
  have f₁ : E.full p 1 = max E.T (E.base + E.gam*Real.log p) := by
    rw [EulerParams.full, Nat.cast_one, one_mul]
  refine ⟨e₀, e₁, ?_, ?_, hal, hah, hα⟩
  · rw [EulerParams.low1, scale_max, scale_max, Nat.cast_max, Nat.cast_max]
    refine max_le_max (max_le_max ?_ hB.TH.le) ?_
    · have h₁ : ((max TQ (b₀+g₀) : ℕ) : ℝ) ≤ 10^9*E.full p 1 := by
        rw [f₁, scale_max, Nat.cast_max]
        refine max_le_max hB.T.le ?_
        push_cast
        linarith [hB.base_ge]
      rcases le_total X (max TQ (b₀+g₀)) with c|c
      · rw [Nat.cast_sub c, hB.X]; linarith
      · rw [Nat.sub_eq_zero_of_le c]
        have h₂ : E.T ≤ E.full p 1 := le_max_left _ _
        have h₃ := mul_le_mul_of_nonneg_right hE.xi_mem.2 hE.T_pos.le
        have := hE.T_pos
        push_cast
        refine mul_nonneg (by norm_num) (by linarith)
    · push_cast
      linarith [hB.half_ge]
  · rw [EulerParams.low1, scale_max, scale_max, Nat.cast_max, Nat.cast_max]
    refine max_le_max (max_le_max ?_ hB.TH.ge) ?_
    · have h₁ : 10^9*E.full p 1 ≤ ((max TQ (b₁+g₁) : ℕ) : ℝ) := by
        rw [f₁, scale_max, Nat.cast_max]
        refine max_le_max hB.T.ge ?_
        push_cast
        linarith [hB.base_le]
      have h₂ := sv_le_sub (max TQ (b₁+g₁)) X
      rw [hB.X] at h₂
      linarith
    · push_cast
      linarith [hB.half_le]

/-- Soundness of `svPrime`: the continuation holds for a step function above Q V_p and a bound on
the residual term. -/
theorem svPrime_sound (hE : E.Valid a) (hp : p.Prime)
    (hB : SvBase E TQ TH X b₀ b₁ h₀ h₁ κ gl gh) {C L t : ℕ} {k : ℕ → SvJumps → ℕ → Bool}
    (hL : (L:ℝ) ≤ 10^9*Real.log p) (hL' : 10^9*Real.log p ≤ L+300)
    (hal : (al:ℝ) ≤ 10^9*a p) (hah : 10^9*a p ≤ ah)
    (h : svPrime TQ TH X b₀ b₁ h₀ h₁ κ gl gh C p L t al ah k = true) :
    ∃ V L' R, k (svSum L' + V) L' R = true ∧
      (∀ x, 10^9*E.smallFactor (t/1000) (a p) p x ≤ V + svHeight x L') ∧
      10^27*E.residual (t/1000) (a p) p ≤ R := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hα := hE.cap_nonneg p hp
  obtain ⟨g₀, hg₀⟩ : ∃ n, n = gl*L/1000000000 := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁⟩ : ∃ n, n = gh*(L+300)/1000000000+1 := ⟨_, rfl⟩
  obtain ⟨u₀, hu₀⟩ : ∃ n, n = max (max (max TQ (b₀+g₀)-X) TH) (g₀+h₀) := ⟨_, rfl⟩
  obtain ⟨u₁, hu₁⟩ : ∃ n, n = max (max (max TQ (b₁+g₁)-X) TH) (g₁+h₁) := ⟨_, rfl⟩
  obtain ⟨et, het⟩ : ∃ n, n = svUp (t*1000000) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ n, n = svUp (ah*g₁/1000000000+1) := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ n, n = C*10000000/(L-ah*g₁/1000000000)+1 := ⟨_, rfl⟩
  have hP := svPrice_of hE hB hL hL' hal hah hα hg₀ hg₁
  rw [← hu₀, ← hu₁] at hP
  have h' : svIf (Nat.ble (p*1000000000) u) false (svLevels TQ b₁ h₀ h₁ κ p g₀ g₁ u₀ u₁ al ah et
      (fun A B S L => k (S + (((p-1)*1000000000/p+1) + (et*(A-B)/1000000000+1))) L
        (u₁*(ah*ah) - t*al*1000000000000000)) J
      (svCost ah u₀ (max TQ (b₁+J*g₁))*u/(p^J*(p*1000000000-u))+1) 0 0 .nil) = true := by
    rw [← h, hJ, hu, het, hu₀, hu₁, hg₁, hg₀]
    unfold svPrime
    simp only [svForce_eq, svMax_eq]
    rfl
  rw [svIf_eq, svBle_eq] at h'
  split_ifs at h' with c
  rw [decide_eq_true_eq, not_le] at c
  have hθ : 10^9*Real.exp ((t:ℝ)/1000) ≤ et := by
    have : (t:ℝ)/1000 ≤ ((t*1000000 : ℕ):ℝ)/10^9 := by
      push_cast; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
    have := sv_exp_le this
    rwa [le_div_iff₀ (by norm_num), mul_comm, ← het] at this
  obtain ⟨A', B', L', hk, hB', hA'⟩ := svLevels_sound hE hp.pos hB hP hθ J _ 0 0 .nil rfl h'
  refine ⟨_, L', _, hk, fun x => ?_, ?_⟩
  · have h₁ := sv_smallFactor_le hE hp ((t:ℝ)/1000) J x
    have h₂ := hA' x
    set w := (p:ℝ)^(E.gam*a p) with hw
    have hw0 : 0 < w := Real.rpow_pos_of_pos hp0 _
    have hwu : 10^9*w ≤ u := by
      have e₁ : Real.log p*(E.gam*a p) ≤ ((ah*g₁/1000000000+1 : ℕ):ℝ)/10^9 := by
        rw [le_div_iff₀ (by norm_num)]
        refine le_trans ?_ (sv_le_div _ _)
        rw [Nat.cast_mul, le_div_iff₀ (by norm_num)]
        have := mul_le_mul hah hP.g_le
          (mul_nonneg (by norm_num) (gam_log_nonneg hE p)) (Nat.cast_nonneg _)
        push_cast
        linarith
      have := sv_exp_le e₁
      rwa [le_div_iff₀ (by norm_num), mul_comm, ← hu, ← Real.rpow_def_of_pos hp0] at this
    have c' : (u:ℝ) < p*10^9 := by exact_mod_cast c
    have hpw : 0 < p - w := by linarith
    have hcost := svCost_ge (A := E.low1 p) hα hP.a_le hP.u_ge (full_le hB hP J)
    have hT : 10^9*(Real.exp (a p*(E.full p J - E.low1 p))*w/((p:ℝ)^J*(p - w))) ≤
        ((svCost ah u₀ (max TQ (b₁+J*g₁))*u/(p^J*(p*1000000000-u))+1 : ℕ) : ℝ) := by
      refine le_trans ?_ (sv_le_div _ _)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub c.le, Nat.cast_pow, Nat.cast_mul,
        Nat.cast_ofNat, mul_div_mul_comm, mul_div_mul_comm (Nat.cast (svCost _ _ _) : ℝ),
        ← mul_assoc, ← mul_div_assoc (10^9:ℝ)]
      have e₁ : w/(p-w) ≤ u/(p*1000000000-u) := by
        rw [div_le_div_iff₀ hpw (by linarith)]
        nlinarith
      exact mul_le_mul (div_le_div_of_nonneg_right hcost (by positivity)) e₁
        (div_nonneg hw0.le hpw.le) (by positivity)
    have hθ0 := Real.exp_pos ((t:ℝ)/1000)
    have h₃ := mul_le_mul_of_nonneg_left hT hθ0.le
    have h₄ := mul_le_mul_of_nonneg_left hB' hθ0.le
    have h₅ : Real.exp ((t:ℝ)/1000)*(A'-B') ≤ ((et*(A'-B')/1000000000+1 : ℕ) : ℝ) := by
      refine le_trans ?_ (sv_le_div _ _)
      rw [le_div_iff₀ (by norm_num), Nat.cast_mul]
      have e₁ := mul_le_mul_of_nonneg_left (sv_le_sub A' B') hθ0.le
      have e₂ := mul_le_mul_of_nonneg_right hθ (Nat.cast_nonneg (α := ℝ) (A'-B'))
      push_cast
      linarith
    have h₆ : 10^9*(1 - 1/(p:ℝ)) ≤ (((p-1)*1000000000/p+1 : ℕ) : ℝ) := by
      refine le_trans (le_of_eq ?_) (sv_le_div _ _)
      rw [Nat.cast_mul, Nat.cast_sub hp.one_le]
      push_cast
      field_simp
      ring
    rw [svHeight, add_zero, mul_add] at h₂
    rw [Nat.cast_zero, zero_add] at h₄
    rw [Nat.cast_add]
    unfold upper lower at *
    linarith
  · have h₁ := sv_le_sub (u₁*(ah*ah)) (t*al*1000000000000000)
    have ht : (0:ℝ) ≤ t := Nat.cast_nonneg t
    have h₂ := mul_le_mul_of_nonneg_left hal ht
    have h₃ := mul_le_mul hP.u_le (mul_le_mul hah hah (by positivity) (Nat.cast_nonneg _))
      (by positivity) (Nat.cast_nonneg _)
    unfold EulerParams.residual
    rw [mul_max_of_nonneg _ _ (by norm_num), mul_zero]
    refine max_le (Nat.cast_nonneg _) (le_trans ?_ h₁)
    push_cast
    nlinarith

end LonelyRunner.Gain55
