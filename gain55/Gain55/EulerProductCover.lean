module

public import Gain55.EulerProductLocal

@[expose] public section

/-!
Finite upper bounds for Ω_p(s) at the primes up to 2048 (Section 8, "Finite calculation").
With the tilt θ = i/8 the expression is a convex quadratic in q, so on an interval it is
enough to check its two endpoints. A finite cover of the cap interval then bounds Ω_p.
The last part gives a checker in scaled integers, like *local_value* in scalar.py.
-/

noncomputable section
namespace LonelyRunner.Gain55

/-- The line of index i plus the quadratic term: g q² - (i/8) q + s l. -/
def tiltLine (g s l : ℝ) (i : ℕ) (q : ℝ) : ℝ := g*q^2 - i/8*q + s*l

/-- A convex quadratic is bounded on an interval by its values at the endpoints. -/
theorem tiltLine_le {g s l ω q₀ q₁ q : ℝ} {i : ℕ} (hg : 0 ≤ g) (hq : q ∈ Set.Icc q₀ q₁)
    (h0 : tiltLine g s l i q₀ ≤ ω) (h1 : tiltLine g s l i q₁ ≤ ω) : tiltLine g s l i q ≤ ω := by
  unfold tiltLine at *
  rcases (hq.1.trans hq.2).eq_or_lt with h|h
  · obtain rfl : q = q₀ := le_antisymm (h ▸ hq.2) hq.1
    exact h0
  · have hq0 := sub_nonneg.2 hq.1
    have hq1 := sub_nonneg.2 hq.2
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
    have h2 := mul_le_mul_of_nonneg_left h0 hq1
    have h3 := mul_le_mul_of_nonneg_left h1 hq0
    have h4 := mul_nonneg (mul_nonneg hg (mul_nonneg hq0 hq1)) (sub_pos.2 h).le
    linarith

namespace EulerParams
variable {E : EulerParams} {c s ω g : ℝ} {p : ℕ}

/-- Ω_p(s) ≤ ω if at each q in the cap interval some line of index i is at most ω. -/
theorem omegaLe_of_lines {l : ℕ → ℝ} (hg : E.full p 1 ≤ g) (hs : 0 ≤ s)
    (h : ∀ q ∈ Set.Icc 0 c, ∃ i : ℕ, Real.log (E.largeFactor (i/8) c p) ≤ l i ∧
      tiltLine g s (l i) i q ≤ ω) : E.OmegaLe c s p ω := by
  intro q hq
  obtain ⟨i,hl,hi⟩ := h q hq
  refine ⟨i/8, by positivity, le_trans ?_ hi⟩
  have h1 := mul_le_mul_of_nonneg_right hg (sq_nonneg q)
  have h2 := mul_le_mul_of_nonneg_left hl hs
  unfold tiltLine
  linarith

/-- The interval form. Each entry (q₀, q₁, i) of the cover uses the tilt i/8 on [q₀,q₁] and is
checked only at q₀ and q₁. The intervals need not be ordered, nor lie in the cap interval. -/
theorem omegaLe_of_cover {l : ℕ → ℝ} (cover : List (ℝ × ℝ × ℕ)) (hg0 : 0 ≤ g)
    (hg : E.full p 1 ≤ g) (hs : 0 ≤ s)
    (hcover : ∀ q ∈ Set.Icc 0 c, ∃ t ∈ cover, q ∈ Set.Icc t.1 t.2.1)
    (hl : ∀ t ∈ cover, Real.log (E.largeFactor (t.2.2/8) c p) ≤ l t.2.2)
    (h0 : ∀ t ∈ cover, g*t.1^2 - t.2.2/8*t.1 + s*l t.2.2 ≤ ω)
    (h1 : ∀ t ∈ cover, g*t.2.1^2 - t.2.2/8*t.2.1 + s*l t.2.2 ≤ ω) : E.OmegaLe c s p ω :=
  omegaLe_of_lines (l := l) hg hs fun q hq => by
    obtain ⟨t,ht,hqt⟩ := hcover q hq
    exact ⟨t.2.2, hl t ht, tiltLine_le hg0 hqt (h0 t ht) (h1 t ht)⟩

/-- The breakpoint form. The points b 0, ..., b n start at most at 0 and end at least at the
cap, and the line of index i k is used between b k and b (k+1). -/
theorem omegaLe_of_breakpoints {l : ℕ → ℝ} {n : ℕ} (b : ℕ → ℝ) (i : ℕ → ℕ) (hg0 : 0 ≤ g)
    (hg : E.full p 1 ≤ g) (hs : 0 ≤ s) (hb0 : b 0 ≤ 0) (hbn : c ≤ b n) (hc : 0 < c)
    (hl : ∀ k < n, Real.log (E.largeFactor (i k/8) c p) ≤ l (i k))
    (h : ∀ k < n, g*(b k)^2 - i k/8*b k + s*l (i k) ≤ ω ∧
      g*(b (k+1))^2 - i k/8*b (k+1) + s*l (i k) ≤ ω) : E.OmegaLe c s p ω := by
  refine omegaLe_of_lines (l := l) hg hs fun q hq => ?_
  have key : ∀ m ≤ n, 0 < m → q ≤ b m → ∃ k < n, q ∈ Set.Icc (b k) (b (k+1)) := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm _ hq1
      rcases le_total q (b m) with hqm|hqm
      · rcases Nat.eq_zero_or_pos m with rfl|hm0
        · exact ⟨0, by omega, hb0.trans hq.1, hq1⟩
        · exact ih (by omega) hm0 hqm
      · exact ⟨m, by omega, hqm, hq1⟩
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · linarith
    · exact hn
  obtain ⟨k,hk,hqk⟩ := key n le_rfl hn (hq.2.trans hbn)
  exact ⟨i k, hl k hk, tiltLine_le hg0 hqk (h k hk).1 (h k hk).2⟩

/-- The envelope form, as in scalar.py: check q = 0, the crossings 8s(l(i+1) - l i) of
consecutive lines for i < m, and the cap with the line of index m. -/
theorem omegaLe_of_envelope {l : ℕ → ℝ} (m : ℕ) (hg0 : 0 ≤ g)
    (hg : E.full p 1 ≤ g) (hs : 0 ≤ s)
    (hl : ∀ i ≤ m, Real.log (E.largeFactor (i/8) c p) ≤ l i) (h0 : s*l 0 ≤ ω)
    (hcross : ∀ i < m, g*(8*s*(l (i+1) - l i))^2 - i/8*(8*s*(l (i+1) - l i)) + s*l i ≤ ω)
    (hcap : g*c^2 - m/8*c + s*l m ≤ ω) : E.OmegaLe c s p ω := by
  have key : ∀ m : ℕ, (∀ i < m, tiltLine g s (l i) i (8*s*(l (i+1) - l i)) ≤ ω) →
      ∀ b, tiltLine g s (l m) m b ≤ ω → ∀ q ∈ Set.Icc 0 b,
        ∃ i ≤ m, tiltLine g s (l i) i q ≤ ω := by
    intro m
    induction m with
    | zero =>
      intro _ b hb q hq
      exact ⟨0, le_rfl, tiltLine_le hg0 hq (by simpa [tiltLine] using h0) hb⟩
    | succ m ih =>
      intro hc b hb q hq
      rcases le_total q (8*s*(l (m+1) - l m)) with h|h
      · obtain ⟨i,hi,h'⟩ := ih (fun i hi => hc i (by omega)) _ (hc m (by omega)) q ⟨hq.1,h⟩
        exact ⟨i, by omega, h'⟩
      · refine ⟨m+1, le_rfl, tiltLine_le hg0 ⟨h,hq.2⟩ (le_trans (le_of_eq ?_)
          (hc m (by omega))) hb⟩
        unfold tiltLine
        push_cast
        ring
  refine omegaLe_of_lines (l := l) hg hs fun q hq => ?_
  obtain ⟨i,hi,h⟩ := key m hcross c hcap q hq
  exact ⟨i, hl i hi, h⟩

/-! ### Upper bounds on the factor at a large prime -/

/-- B_p(c) from an upper bound R < p on p^(γc). -/
theorem largeBase_le (hp : p.Prime) {R : ℝ} (hR : (p:ℝ)^(E.gam*c) ≤ R) (hR1 : 1 ≤ R)
    (hRp : R < p) :
    E.largeBase c p ≤ 1 + (R-1)/((p:ℝ)^(E.level p - 1)*(p-R)) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ E.level p from le_max_left _ _)
  have h1 : (R-1)/((p:ℝ)^(E.level p - 1)*(p-R)) = (R-1)*((p:ℝ)^E.level p)⁻¹/(1-R/p) := by
    have : (p:ℝ)-R ≠ 0 := (sub_pos.2 hRp).ne'
    rw [hd, Nat.add_sub_cancel, pow_succ, one_sub_div hp0.ne']
    field_simp
  have h2 : 0 < 1 - R/p := sub_pos.2 ((div_lt_one hp0).2 hRp)
  rw [h1]
  unfold EulerParams.largeBase
  rw [Real.rpow_sub_one hp0.ne']
  refine add_le_add le_rfl (div_le_div₀ (mul_nonneg (by linarith) (by positivity))
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) h2 ?_)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hR hp0.le) 1

/-- log V_p from upper bounds on B_p(c), on the exponential and on the logarithm. -/
theorem log_largeFactor_le (hp : p.Prime) {t β e l : ℝ} (hpos : 0 < E.largeFactor t c p)
    (hβ : E.largeBase c p ≤ β) (hβ0 : 0 ≤ β) (he : Real.exp t ≤ e)
    (hl : Real.log (1 + (β*e-1)/p) ≤ l) : Real.log (E.largeFactor t c p) ≤ l := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  refine (Real.log_le_log hpos (add_le_add le_rfl ?_)).trans hl
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (mul_le_mul hβ he (Real.exp_pos t).le hβ0) 1) hp0.le

end EulerParams

/-! ### A checker in scaled integers

All quantities are integers in units of 1/D: the price G, the cap C, the mass S and the list
l of upper bounds on log V_p at θ = i/8. Values are in units of 1/(8D³). -/

/-- The line of index i at q, in units of 1/(8D³). -/
def lineInt (D G S l : ℤ) (i : ℕ) (q : ℤ) : ℤ := 8*G*q^2 - i*q*D^2 + 8*S*l*D

/-- The largest value over x, the cap and the rounded crossings in between, starting with
the line of index i. -/
def envelopeInt (D G S C : ℤ) : ℕ → ℤ → ℤ → List ℤ → ℤ
  | i, x, l, [] => max (lineInt D G S l i x) (lineInt D G S l i C)
  | i, x, l, l'::r =>
    if C ≤ 8*S*(l'-l)/D then max (lineInt D G S l i x) (lineInt D G S l i C)
    else max (max (lineInt D G S l i x) (lineInt D G S l i (8*S*(l'-l)/D)))
      (envelopeInt D G S C (i+1) (8*S*(l'-l)/D) l' r)

/-- An upper bound on Ω_p(s), in units of 1/D, from a nonempty table l :: r. -/
def localValueInt (D G S C l : ℤ) (r : List ℤ) : ℤ :=
  -(-envelopeInt D G S C 0 0 l r / (8*D^2))

theorem lineInt_cast {D : ℤ} (hD : 0 < D) (G S l : ℤ) (i : ℕ) (q : ℤ) :
    tiltLine (G/D) (S/D) (l/D) i (q/D) = lineInt D G S l i q/(8*(D:ℝ)^3) := by
  have : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold tiltLine lineInt
  push_cast
  field_simp

private theorem envelopeInt_sound {D G S C : ℤ} (hD : 0 < D) (hG : 0 ≤ G) (r : List ℤ) :
    ∀ (i : ℕ) (x l : ℤ), ∀ q ∈ Set.Icc ((x:ℝ)/D) (C/D), ∃ (j : ℕ) (hj : j < (l::r).length),
      tiltLine (G/D) (S/D) ((l::r)[j]/D) (i+j) q ≤
        envelopeInt D G S C i x l r/(8*(D:ℝ)^3) := by
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  have hg : (0:ℝ) ≤ G/D := div_nonneg (by exact_mod_cast hG) hDr.le
  have hle : ∀ {m n : ℤ}, m ≤ n → (m:ℝ)/(8*(D:ℝ)^3) ≤ n/(8*(D:ℝ)^3) := fun h =>
    div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
  have line : ∀ (i : ℕ) (x y l M : ℤ), lineInt D G S l i x ≤ M → lineInt D G S l i y ≤ M →
      ∀ q ∈ Set.Icc ((x:ℝ)/D) (y/D),
        tiltLine (G/D) (S/D) (l/D) i q ≤ M/(8*(D:ℝ)^3) := fun i x y l M hx hy q hq =>
    tiltLine_le hg hq ((lineInt_cast hD ..).trans_le (hle hx))
      ((lineInt_cast hD ..).trans_le (hle hy))
  induction r with
  | nil =>
    intro i x l q hq
    exact ⟨0, by simp, line i x C l _ (le_max_left _ _) (le_max_right _ _) q hq⟩
  | cons l' r ih =>
    intro i x l q hq
    unfold envelopeInt
    split_ifs with h
    · exact ⟨0, by simp, line i x C l _ (le_max_left _ _) (le_max_right _ _) q hq⟩
    · rcases le_total q (((8*S*(l'-l)/D : ℤ):ℝ)/D) with h1|h1
      · exact ⟨0, by simp, line i x _ l _ ((le_max_left _ _).trans (le_max_left _ _))
          ((le_max_right _ _).trans (le_max_left _ _)) q ⟨hq.1,h1⟩⟩
      · obtain ⟨j,hj,h2⟩ := ih (i+1) _ l' q ⟨h1,hq.2⟩
        refine ⟨j+1, by simpa using hj, ?_⟩
        rw [show i+(j+1) = i+1+j by omega]
        exact h2.trans (hle (le_max_right _ _))

/-- The integer checker is sound: Ω_p(s) ≤ localValueInt/D at s = S/D, for a cap c ≤ C/D. -/
theorem EulerParams.omegaLe_localValueInt {E : EulerParams} {c : ℝ} {p : ℕ}
    {D G S C l : ℤ} {r : List ℤ} (hD : 0 < D) (hG : 0 ≤ G) (hS : 0 ≤ S)
    (hg : E.full p 1 ≤ G/D) (hc : c ≤ C/D)
    (hl : ∀ (j : ℕ) (hj : j < (l::r).length),
      Real.log (E.largeFactor (j/8) c p) ≤ (l::r)[j]/D) :
    E.OmegaLe c (S/D) p (localValueInt D G S C l r/D) := by
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  refine omegaLe_of_lines (l := fun j => if hj : j < (l::r).length then (l::r)[j]/D else
    Real.log (E.largeFactor (j/8) c p)) hg (div_nonneg (by exact_mod_cast hS) hDr.le)
    fun q hq => ?_
  obtain ⟨j,hj,h⟩ := envelopeInt_sound (S := S) (C := C) hD hG r 0 0 l q
    ⟨by simpa using hq.1, hq.2.trans hc⟩
  rw [zero_add] at h
  refine ⟨j, ?_, ?_⟩
  · rw [dite_eq_left hj]; exact hl j hj
  · rw [dite_eq_left hj]
    refine h.trans ?_
    have h1 : envelopeInt D G S C 0 0 l r ≤ localValueInt D G S C l r*(8*D^2) := by
      have := Int.ediv_mul_le (-envelopeInt D G S C 0 0 l r) (show 8*D^2 ≠ 0 by positivity)
      unfold localValueInt
      linarith
    rw [div_le_div_iff₀ (by positivity) hDr]
    have h2 : (envelopeInt D G S C 0 0 l r:ℝ) ≤ localValueInt D G S C l r*(8*D^2) := by
      exact_mod_cast h1
    calc _ ≤ localValueInt D G S C l r*(8*(D:ℝ)^2)*D := mul_le_mul_of_nonneg_right h2 hDr.le
      _ = _ := by ring

end LonelyRunner.Gain55
