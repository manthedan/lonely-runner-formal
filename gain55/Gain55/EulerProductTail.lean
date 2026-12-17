module

public import Gain55.EulerProductLocal
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
The primes above 2048, display (35). First the local bound
Ω_p(s) ≤ 10 log p/p² + 1.02 p^(-1.58) from the comparisons at P₀ = 2048 in Section 8, then
the sum over any finite set of such primes, in blocks of 30 integers starting at 2040.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-- G(P₀) = T + γ log(P₀/Y) at P₀ = 2048. -/
def EulerParams.tailPrice (E : EulerParams) : ℝ := E.T + E.gam*Real.log (2048/E.Y)

/-- The comparisons of Section 8, "Primes above 2048", for the common cap c. -/
structure EulerTailOK (E : EulerParams) (c : ℝ) : Prop where
  gam_cap : E.gam*c ≤ 0.42
  price_log : E.tailPrice ≤ 7.2*Real.log 2048
  cap_ge : 4 ≤ 2048*c
  left : 4*E.tailPrice/2048 + 1 < Real.log (4/1.016)
  right : c*E.tailPrice + 1 < Real.log (2048*c/1.016)
  tilt : 8*E.tailPrice/2048 < 0.22

namespace EulerProduct

variable {E : EulerParams} {a : ℕ → ℝ} {p : ℕ}

/-- Raising the cap, the mass s or the value ω weakens the bound on Ω_p. -/
theorem omegaLe_mono (hg : 0 ≤ E.gam) (hp : p.Prime) {c c' s s' ω ω' : ℝ} (hc : 0 ≤ c)
    (hcc : c ≤ c') (hc1 : E.gam*c' < 1) (hs : 0 ≤ s) (hss : s ≤ s') (hω : ω ≤ ω')
    (h : E.OmegaLe c' s' p ω) : E.OmegaLe c s p ω' := by
  intro q hq
  obtain ⟨t,ht,hb⟩ := h q ⟨hq.1,hq.2.trans hcc⟩
  refine ⟨t,ht,le_trans ?_ (hb.trans hω)⟩
  have hc2 : E.gam*c < 1 := (mul_le_mul_of_nonneg_left hcc hg).trans_lt hc1
  have h1 := one_le_largeFactor hg hp ht hc hc2
  have h2 := largeFactor_le t (largeBase_mono hg hp hc hcc hc1)
  have h3 := Real.log_le_log (by linarith) h2
  have h4 := mul_le_mul hss h3 (Real.log_nonneg h1) (hs.trans hss)
  linarith

/-! ### Numerical facts -/

theorem rpow_2010 : (82:ℝ) < (2010:ℝ)^(0.58:ℝ) := by
  have h : ((82:ℝ)^50)^((1:ℝ)/50) < ((2010:ℝ)^29)^((1:ℝ)/50) :=
    Real.rpow_lt_rpow (by positivity) (by norm_num) (by norm_num)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num)] at h
  norm_num at h ⊢
  exact h

theorem rpow_neg_le {x : ℝ} (hx : 2010 ≤ x) : x^(-0.58:ℝ) ≤ 1/82 := by
  have h1 : (2010:ℝ)^(0.58:ℝ) ≤ x^(0.58:ℝ) :=
    Real.rpow_le_rpow (by norm_num) hx (by norm_num)
  rw [Real.rpow_neg (by linarith), ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (rpow_2010.le.trans h1)

theorem log_2048 : Real.log 2048 = 11*Real.log 2 := by
  rw [show (2048:ℝ) = 2^11 by norm_num, Real.log_pow]; norm_num

theorem log_2010_lt : Real.log 2010 < 7.63 := by
  have h : Real.log 2010 ≤ Real.log 2048 := Real.log_le_log (by norm_num) (by norm_num)
  rw [log_2048] at h
  linarith [Real.log_two_lt_d9]

theorem exp_le_tail {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 0.22) : Real.exp t ≤ 1 + 1.13*t := by
  have h := Real.exp_bound' h0 (by linarith) (n := 3) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg h0 h0,
    mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

/-! ### The local bound -/

/-- Above Y the first price is T + γ log(p/Y) = b₀' + γ log p. -/
theorem full_one (hE : E.Valid a) (hY : E.Y ≤ p) : E.full p 1 = E.base + E.gam*Real.log p := by
  have h : Real.log E.Y ≤ Real.log p := Real.log_le_log (Y_pos hE) (by exact_mod_cast hY)
  have h2 := mul_le_mul_of_nonneg_left h (gam_pos hE).le
  rw [EulerParams.full, Nat.cast_one, one_mul]
  refine max_eq_right ?_
  unfold EulerParams.base
  linarith

theorem tailPrice_eq (hE : E.Valid a) : E.tailPrice = E.base + E.gam*Real.log 2048 := by
  rw [EulerParams.tailPrice, EulerParams.base, Real.log_div (by norm_num) (Y_pos hE).ne']
  ring

/-- B_p(c) ≤ 1 + 1.016 p^(-0.58) above 2048. -/
theorem largeBase_tail (hE : E.Valid a) {c : ℝ} (hc : 0 ≤ c) (h : E.gam*c ≤ 0.42)
    (hp : p.Prime) (hp2 : 2048 < p) : E.largeBase c p ≤ 1 + 1.016*(p:ℝ)^(-0.58:ℝ) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpr : (2048:ℝ) < p := by exact_mod_cast hp2
  have hlev : E.level p = 1 := by
    have : Nat.log p E.Y = 0 := Nat.log_eq_zero_iff.2 (Or.inl (by have := hE.Y_mem.2; omega))
    simp [EulerParams.level, this]
  have h1 := one_le_rpow_cap (gam_pos hE).le hp hc
  have h2 : (p:ℝ)^(E.gam*c-1) ≤ (p:ℝ)^(-0.58:ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h3 := rpow_neg_le (show (2010:ℝ) ≤ p by linarith)
  have h4 : ((p:ℝ)^(E.gam*c) - 1)*((p:ℝ)^1)⁻¹ ≤ (p:ℝ)^(E.gam*c-1) := by
    rw [Real.rpow_sub_one hp0.ne', pow_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hp0.le
  unfold EulerParams.largeBase
  rw [hlev]
  refine add_le_add le_rfl ((div_le_iff₀ (by linarith)).2 (h4.trans ?_))
  set δ := (p:ℝ)^(-0.58:ℝ)
  set r := (p:ℝ)^(E.gam*c-1)
  have hδ : 0 ≤ δ := by positivity
  nlinarith

/-- The factor in parentheses of Section 8 is convex in q, so it is negative between two
points where it is negative. -/
theorem tail_convex {G c x q₀ q : ℝ} (hx : 0 < x) (h0 : 0 < q₀) (hq : q ∈ Set.Icc q₀ c)
    (l1 : G*q₀ + 1 - Real.log (x*q₀/1.016) < 0) (l2 : G*c + 1 - Real.log (x*c/1.016) < 0) :
    G*q + 1 - Real.log (x*q/1.016) < 0 := by
  have hc : q₀ ≤ c := hq.1.trans hq.2
  have hq0 : 0 < q := h0.trans_le hq.1
  have e (y : ℝ) (hy : 0 < y) : Real.log (x*y/1.016) = Real.log (x/1.016) + Real.log y := by
    rw [← Real.log_mul (by positivity) hy.ne']; congr 1; ring
  rw [e _ h0] at l1
  rw [e _ (h0.trans_le hc)] at l2
  rw [e _ hq0]
  rw [← segment_eq_Icc hc] at hq
  obtain ⟨u,v,hu,hv,huv,rfl⟩ := hq
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 h0)
    (Set.mem_Ioi.2 (h0.trans_le hc)) hu hv huv
  simp only [smul_eq_mul] at hconc ⊢
  obtain rfl : v = 1 - u := by linarith
  rcases hu.eq_or_lt with rfl|hu'
  · simpa using l2
  · have h1 := mul_neg_of_pos_of_neg hu' l1
    have h2 := mul_nonpos_of_nonneg_of_nonpos hv l2.le
    linarith

/-- The range 0 ≤ q ≤ 4/p of Section 8, with θ = 2Gq. -/
theorem tail_near {G B δ x q : ℝ} (hx : 0 < x) (hG : 0 < G) (hB0 : 0 < B)
    (hB : B ≤ 1 + 1.016*δ) (hB2 : B ≤ 1.016) (hδ : 0 ≤ δ) (hlog : G ≤ 7.2*Real.log x)
    (ht0 : 0 ≤ 2*G*q) (ht : 2*G*q ≤ 0.22) :
    G*q^2 - q*(2*G*q) + (B*Real.exp (2*G*q) - 1)/x ≤
      10*Real.log x/x^2 + 1.02*(δ/x) := by
  have hB3 : B*Real.exp (2*G*q) - 1 ≤ 1.016*δ + 1.016*1.13*(2*G*q) := by
    have h1 := mul_le_mul_of_nonneg_left (exp_le_tail ht0 ht) hB0.le
    have h2 := mul_le_mul_of_nonneg_right hB2 ht0
    linarith
  have h1 := div_le_div_of_nonneg_right hB3 hx.le
  have h2 : 2*(1.016*1.13)*(q*(1/x)) ≤ q^2 + (1.016*1.13)^2*(1/x)^2 := by
    linarith [sq_nonneg (q - 1.016*1.13*(1/x))]
  have h3 := mul_le_mul_of_nonneg_left h2 hG.le
  have h4 : G*((1.016*1.13)^2*(1/x)^2) ≤ 10*Real.log x/x^2 := by
    rw [show G*((1.016*1.13)^2*(1/x)^2) = (1.016*1.13)^2*G/x^2 by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h5 : 0 ≤ δ/x := by positivity
  have e3 : (1.016*δ + 1.016*1.13*(2*G*q))/x =
      1.016*(δ/x) + G*(2*(1.016*1.13)*(q*(1/x))) := by ring
  rw [e3] at h1
  linarith

/-- The bound on Ω_p at s = 1 for a prime above 2048. -/
theorem omegaLe_tail_one (hE : E.Valid a) {c : ℝ} (h : EulerTailOK E c) (hp : p.Prime)
    (hp2 : 2048 < p) :
    E.OmegaLe c 1 p (10*Real.log p/(p:ℝ)^2 + 1.02*(p:ℝ)^(-1.58:ℝ)) := by
  have hpr : (2048:ℝ) < p := by exact_mod_cast hp2
  have hp0 : (0:ℝ) < p := by linarith
  have hg := gam_pos hE
  have hb := hE.base_nonneg
  have hc0 : 0 < c := by linarith [h.cap_ge]
  have hG := full_one hE (show E.Y ≤ p by have := hE.Y_mem.2; omega)
  have hG0 := tailPrice_eq hE
  have hl0 : 1 < Real.log 2048 := by rw [log_2048]; linarith [Real.log_two_gt_d9]
  have hl : Real.log 2048 ≤ Real.log p := Real.log_le_log (by norm_num) hpr.le
  have hlp : Real.log p = Real.log 2048 + Real.log (p/2048) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  set G := E.full p 1
  set G₀ := E.tailPrice
  have hG0pos : 0 < G₀ := by nlinarith
  have hGpos : 0 < G := by nlinarith
  -- the three comparisons persist above 2048
  have p1 : G ≤ 7.2*Real.log p := by
    have h1 := h.price_log
    have h2 : 0 ≤ 7.2 - E.gam := by
      by_contra hn
      nlinarith
    nlinarith
  have p2 : G/p ≤ G₀/2048 := by
    rw [div_le_div_iff₀ hp0 (by norm_num)]
    have h1 := Real.log_le_sub_one_of_pos (show (0:ℝ) < p/2048 by positivity)
    have h2 : E.gam ≤ G₀ := by nlinarith
    have h3 : G ≤ G₀ + E.gam*((p:ℝ)/2048 - 1) := by
      rw [hG, hG0, hlp]
      linarith [mul_le_mul_of_nonneg_left h1 hg.le]
    have h4 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ (p:ℝ)/2048 - 1 by linarith)
    linarith
  have p3 : c*G + 1 < Real.log (p*c/1.016) := by
    have h1 := h.right
    have h2 : Real.log (p*c/1.016) = Real.log (2048*c/1.016) + Real.log (p/2048) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    have h3 : 0 ≤ Real.log ((p:ℝ)/2048) := by linarith
    have h4 := h.gam_cap
    have h5 := mul_le_mul_of_nonneg_right h4 h3
    have h6 : c*G = c*G₀ + E.gam*c*Real.log (p/2048) := by rw [hG, hG0, hlp]; ring
    rw [h6, h2]
    linarith
  have hδ := rpow_neg_le (show (2010:ℝ) ≤ p by linarith)
  have hB := largeBase_tail hE hc0.le h.gam_cap hp hp2
  have hB1 := one_le_largeBase hg.le hp hc0.le (by linarith [h.gam_cap])
  have hδ0 : 0 < (p:ℝ)^(-0.58:ℝ) := by positivity
  have hpow : (p:ℝ)^(-1.58:ℝ) = (p:ℝ)^(-0.58:ℝ)/p := by
    rw [← Real.rpow_sub_one hp0.ne']; norm_num
  rw [hpow]
  set δ := (p:ℝ)^(-0.58:ℝ)
  have hω : 0 ≤ 10*Real.log p/(p:ℝ)^2 + 1.02*(δ/p) := by
    have : 0 ≤ Real.log p := by linarith
    positivity
  set B := E.largeBase c p with hBdef
  have hB2 : B ≤ 1.016 := by linarith
  have hB0 : 0 < B := by linarith
  intro q hq
  rcases le_total (4/(p:ℝ)) q with hq4|hq4
  · have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq4
    have hpq : 4 ≤ p*q := by rwa [div_le_iff₀' hp0] at hq4
    refine ⟨Real.log (p*q/B), Real.log_nonneg ((one_le_div hB0).2 (by linarith)), ?_⟩
    refine le_trans ?_ hω
    have hF : E.largeFactor (Real.log (p*q/B)) c p = 1 + (p*q-1)/p := by
      rw [EulerParams.largeFactor, Real.exp_log (by positivity), ← hBdef,
        mul_div_cancel₀ _ hB0.ne']
    have h1 : Real.log (1 + (p*q-1)/p) ≤ q := by
      have h2 : 0 < (p*q-1)/(p:ℝ) := div_pos (by linarith) hp0
      have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 + (p*q-1)/(p:ℝ) by linarith)
      have h4 : (p*q-1)/(p:ℝ) = q - 1/p := by field_simp
      have h5 : 0 < 1/(p:ℝ) := by positivity
      linarith
    have h2 : Real.log (p*q/1.016) ≤ Real.log (p*q/B) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) hB0 hB2)
    have h3 : G*q + 1 - Real.log (p*q/1.016) < 0 := by
      refine tail_convex hp0 (by positivity) ⟨hq4,hq.2⟩ ?_ (by linarith)
      have := h.left
      rw [mul_div_cancel₀ _ hp0.ne', show G*(4/p) = 4*(G/p) by ring]
      linarith
    rw [hF]
    have h4 := mul_le_mul_of_nonneg_left h2 hq0.le
    nlinarith
  · have hq0 := hq.1
    have ht0 : 0 ≤ 2*G*q := by positivity
    have ht : 2*G*q ≤ 0.22 := by
      have h1 := h.tilt
      have h2 : 2*G*q ≤ 2*G*(4/p) := mul_le_mul_of_nonneg_left hq4 (by positivity)
      have h3 : 2*G*(4/p) = 8*(G/p) := by ring
      linarith
    refine ⟨2*G*q, ht0, ?_⟩
    have hF1 : 1 ≤ E.largeFactor (2*G*q) c p :=
      one_le_largeFactor hg.le hp ht0 hc0.le (by linarith [h.gam_cap])
    have h1 : Real.log (E.largeFactor (2*G*q) c p) ≤ (B*Real.exp (2*G*q) - 1)/p := by
      refine (Real.log_le_sub_one_of_pos (by linarith)).trans (le_of_eq ?_)
      rw [EulerParams.largeFactor, add_sub_cancel_left]
    rw [one_mul]
    exact (add_le_add le_rfl h1).trans (tail_near hp0 hGpos hB0 hB hB2 hδ0.le p1 ht0 ht)

/-- The bound on Ω_p(s) of Section 8 for every prime above 2048 and 0 ≤ s ≤ 1. -/
theorem omegaLe_tail (hE : E.Valid a) {c : ℝ} (h : EulerTailOK E c) (hp : p.Prime)
    (hp2 : 2048 < p) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    E.OmegaLe c s p (10*Real.log p/(p:ℝ)^2 + 1.02*(p:ℝ)^(-1.58:ℝ)) :=
  omegaLe_mono (gam_pos hE).le hp (by linarith [h.cap_ge]) le_rfl (by linarith [h.gam_cap])
    hs.1 hs.2 le_rfl (omegaLe_tail_one hE h hp hp2)

/-- The same bound at the cap α_p of the row, when the common cap c is larger. -/
theorem omegaLe_tail_cap (hE : E.Valid a) {c : ℝ} (h : EulerTailOK E c) (hp : p.Prime)
    (hp2 : 2048 < p) (hac : a p ≤ c) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    E.OmegaLe (a p) s p (10*Real.log p/(p:ℝ)^2 + 1.02*(p:ℝ)^(-1.58:ℝ)) :=
  omegaLe_mono (gam_pos hE).le hp (hE.cap_nonneg p hp) hac (by linarith [h.gam_cap])
    hs.1 hs.2 le_rfl (omegaLe_tail_one hE h hp hp2)

/-! ### The sum over the large primes -/

/-- The bound of Section 8 on Ω_p. -/
def tailBound (x : ℝ) : ℝ := 10*Real.log x/x^2 + 1.02*x^(-1.58:ℝ)

/-- An antiderivative of `-tailBound`. -/
def tailInt (x : ℝ) : ℝ := 10*((Real.log x + 1)/x) + 1.02/0.58*x^(-0.58:ℝ)

theorem hasDerivAt_tailInt {x : ℝ} (hx : 0 < x) : HasDerivAt tailInt (-tailBound x) x := by
  have h1 := (((Real.hasDerivAt_log hx.ne').add_const 1).div (hasDerivAt_id x) hx.ne').const_mul 10
  have h2 := (Real.hasDerivAt_rpow_const (x := x) (p := -0.58) (Or.inl hx.ne')).const_mul
    (1.02/0.58)
  refine (h1.add h2).congr_deriv ?_
  rw [show (-0.58-1:ℝ) = -1.58 by norm_num, tailBound]
  simp only [id]
  field_simp
  ring

theorem tailBound_antitone : AntitoneOn tailBound (Set.Ici 2010) := by
  intro x hx y hy hxy
  rw [Set.mem_Ici] at hx hy
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have h1 := Real.log_div_self_antitoneOn (Set.mem_ofPred.2 (by linarith : Real.exp 1 ≤ x))
    (Set.mem_ofPred.2 (by linarith : Real.exp 1 ≤ y)) hxy
  have h2 : y^(-1.58:ℝ) ≤ x^(-1.58:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) hxy (by norm_num)
  have h3 : 1/y ≤ 1/x := one_div_le_one_div_of_le (by linarith) hxy
  have h4 := mul_le_mul h1 h3 (by positivity)
    (div_nonneg (Real.log_nonneg (by linarith)) (by linarith))
  have e (z : ℝ) : 10*Real.log z/z^2 = 10*(Real.log z/z*(1/z)) := by
    rw [div_mul_div_comm, mul_one, ← sq, mul_div_assoc]
  unfold tailBound
  rw [e, e]
  linarith

/-- The bound at x is at most its mean over the preceding block of length 30. -/
theorem tailBound_le {x : ℝ} (hx : 2010 ≤ x) :
    tailBound (x+30) ≤ (tailInt x - tailInt (x+30))/30 := by
  obtain ⟨y,hy,h⟩ := exists_hasDerivAt_eq_slope tailInt (fun x => -tailBound x)
    (show x < x+30 by linarith) (fun y hy =>
      (hasDerivAt_tailInt (by linarith [hy.1])).continuousAt.continuousWithinAt)
    (fun y hy => hasDerivAt_tailInt (by linarith [hy.1]))
  have h1 := tailBound_antitone (Set.mem_Ici.2 (by linarith [hy.1]))
    (Set.mem_Ici.2 (by linarith)) hy.2.le
  rw [add_sub_cancel_left] at h
  have h2 : (tailInt x - tailInt (x+30))/30 = -((tailInt (x+30) - tailInt x)/30) := by ring
  rw [h2, ← h]
  linarith

/-- At most eight primes above 30 lie in a block of 30 integers starting at a multiple of 30. -/
theorem card_block_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ 2048 < p) (k : ℕ) :
    #{p ∈ Q | (p-2040)/30 = k} ≤ 8 := by
  have h8 : #{r ∈ range 30 | r % 2 ≠ 0 ∧ r % 3 ≠ 0 ∧ r % 5 ≠ 0} = 8 := by decide
  rw [← h8]
  refine card_le_card_of_injOn (fun p => p % 30) (fun p hp => ?_) fun p hp q hq hpq => ?_
  · obtain ⟨hp1,hp2⟩ := hQ p (mem_filter.1 hp).1
    have h (d : ℕ) (hd : d ≠ 1) (hd2 : d ≤ 2048) : p % d ≠ 0 := fun h0 => by
      rcases (Nat.dvd_prime hp1).1 (Nat.dvd_of_mod_eq_zero h0) with h|h <;> omega
    have h2 := h 2 (by omega) (by omega)
    have h3 := h 3 (by omega) (by omega)
    have h5 := h 5 (by omega) (by omega)
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
    omega
  · have h1 := mem_filter.1 hp
    have h2 := mem_filter.1 hq
    have h3 := (hQ p h1.1).2
    have h4 := (hQ q h2.1).2
    have h5 := h1.2
    have h6 := h2.2
    simp only at hpq
    omega

theorem tailInt_2010 : 8/30*tailInt 2010 ≤ 0.0173 := by
  have h1 := log_2010_lt
  have h2 := rpow_neg_le (le_refl (2010:ℝ))
  unfold tailInt
  norm_num at h1 h2 ⊢
  linarith

theorem tailInt_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ tailInt x := by
  have := Real.log_nonneg hx
  unfold tailInt
  positivity

/-- Display (35): the bounds at the primes above 2048 sum to at most 0.0173. -/
theorem tail_sum_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime ∧ 2048 < p) :
    ∑ p ∈ Q, (10*Real.log p/(p:ℝ)^2 + 1.02*(p:ℝ)^(-1.58:ℝ)) ≤ 0.0173 := by
  set K := Q.sup (fun p => (p-2040)/30) + 1
  have hmaps : ∀ p ∈ Q, (p-2040)/30 ∈ range K := fun p hp =>
    mem_range.2 (Nat.lt_succ_of_le (le_sup (f := fun p => (p-2040)/30) hp))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ k ∈ range K, ∑ p ∈ Q with (p-2040)/30 = k,
      (10*Real.log p/(p:ℝ)^2 + 1.02*(p:ℝ)^(-1.58:ℝ)) ≤
      8/30*(tailInt (2010+30*k) - tailInt (2010+30*(k+1:ℕ))) := by
    intro k _
    set b : ℝ := 2010+30*k
    have hb : 2010 ≤ b := le_add_of_nonneg_right (by positivity)
    have e : (2010:ℝ)+30*(k+1:ℕ) = b+30 := by push_cast; ring
    have h1 := tailBound_le hb
    have h0 : 0 ≤ tailBound (b+30) := by
      have := Real.log_nonneg (show 1 ≤ b+30 by linarith)
      have : 0 < b + 30 := by linarith
      unfold tailBound
      positivity
    calc _ ≤ ∑ p ∈ Q with (p-2040)/30 = k, tailBound (b+30) := by
          refine sum_le_sum fun p hp => ?_
          have h2 := mem_filter.1 hp
          have h3 := (hQ p h2.1).2
          have h4 : 2010+30*k+30 ≤ p := by omega
          have h5 : ((2010+30*k+30 : ℕ):ℝ) ≤ p := Nat.cast_le.2 h4
          push_cast at h5
          exact tailBound_antitone (Set.mem_Ici.2 (by linarith)) (Set.mem_Ici.2 (by linarith)) h5
      _ ≤ 8*tailBound (b+30) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_block_le hQ k) h0
      _ ≤ _ := by rw [e]; linarith
  refine (sum_le_sum hblock).trans ?_
  rw [← mul_sum, sum_range_sub' (fun k : ℕ => tailInt (2010+30*k))]
  have h1 := tailInt_nonneg (show (1:ℝ) ≤ 2010+30*K by
    linarith [Nat.cast_nonneg (α := ℝ) K])
  have h2 := tailInt_2010
  simp only [Nat.cast_zero, mul_zero, add_zero]
  linarith

end EulerProduct
end LonelyRunner.Gain55
