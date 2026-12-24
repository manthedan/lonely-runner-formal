module

public import Paper1FourierCertificates.Monomials
public import Paper1FourierCertificates.Taper
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Proposition 5.3: the harmonic taper

For radii `r : Fin m → ℝ` and integers `D, M ≥ 1`, `B`, this file builds the square-minus-majorant
test of Section 5.1 on Mathlib's torus and proves Proposition 5.3. In the notation of the manuscript
the test is

`P(x) = T(x)² - ∑ᵢ W_M(xᵢ) Rᵢ(x) / ϖᵢ`,

where `T` is the tapered sum (5.2), `Rᵢ` is the slab majorant (5.5), which does not depend on `xᵢ`,
and `W_M = K_M / M` is the normalized Fejér kernel. With `Taper.admissible_226` this gives
`d*(226, 1/227) ≤ 111`. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

variable {m : ℕ}

/-! ### Square-minus-majorant tests -/

/-- Equation (1.5): `(A, Q₁, …, Q_m)` is a square-minus-majorant test for the radii `r` whose cost
`max(2 deg A, deg Q₁, …, deg Q_m)` is at most `d`. -/
structure IsSqm (d : ℕ) (r : Fin m → ℝ) (A : UnitAddTorus (Fin m) → ℂ)
    (Q : Fin m → UnitAddTorus (Fin m) → ℝ) : Prop where
  normalized : ∫ x, ‖A x‖ ^ 2 ∂haar m = 1
  trig_square : ∃ e, 2 * e ≤ d ∧ A ∈ trigSpan m e
  trig_majorant : ∀ i, IsTrigPoly d (Q i)
  nonneg : ∀ i x, 0 ≤ Q i x
  majorant : ∀ i x, ‖x i‖ ≤ r i → ‖A x‖ ^ 2 ≤ Q i x
  gap : 0 < ∫ x, (‖A x‖ ^ 2 - ∑ i, Q i x) ∂haar m

/-- The least cost of a square-minus-majorant test (`⊤` if there is none). -/
def sqm (m : ℕ) (r : Fin m → ℝ) : ℕ∞ :=
  ⨅ (d : ℕ) (_ : ∃ A Q, IsSqm d r A Q), (d : ℕ∞)

theorem l1_neg (n : Fin m → ℤ) : l1 (-n) = l1 n := by simp [l1]

theorem conj_mem {d : ℕ} {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ trigSpan m d) :
    (fun x => (starRingEnd ℂ) (F x)) ∈ trigSpan m d := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    simp only [← mFourier_neg]
    exact char_mem_span ((l1_neg n).trans_le hn)
  | zero => simp only [Pi.zero_apply, map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ =>
    simp only [Pi.add_apply, map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ h

theorem IsTrigPoly.mono {d e : ℕ} (h : d ≤ e) {P : UnitAddTorus (Fin m) → ℝ}
    (hP : IsTrigPoly d P) : IsTrigPoly e P := trigSpan_mono h hP

theorem IsTrigPoly.sum {ι : Type*} {d : ℕ} (s : Finset ι) {P : ι → UnitAddTorus (Fin m) → ℝ}
    (hP : ∀ i ∈ s, IsTrigPoly d (P i)) : IsTrigPoly d fun x => ∑ i ∈ s, P i x := by
  have : (fun x => ((∑ i ∈ s, P i x : ℝ) : ℂ)) = ∑ i ∈ s, fun x => (P i x : ℂ) := by
    ext x; simp
  rw [IsTrigPoly, this]
  exact Submodule.sum_mem _ hP

theorem IsTrigPoly.integrable {d : ℕ} {P : UnitAddTorus (Fin m) → ℝ} (hP : IsTrigPoly d P) :
    Integrable P (haar m) :=
  (integrable_of_continuous (continuous_of_mem (trigSpan_le _ hP))).re

/-- `P = |A|² - ∑ᵢ Qᵢ` is a test. -/
theorem IsSqm.isTest {d : ℕ} {r : Fin m → ℝ} {A : UnitAddTorus (Fin m) → ℂ}
    {Q : Fin m → UnitAddTorus (Fin m) → ℝ} (h : IsSqm d r A Q) :
    IsTrigPoly d (fun x => ‖A x‖ ^ 2 - ∑ i, Q i x) ∧ IsTest r fun x => ‖A x‖ ^ 2 - ∑ i, Q i x := by
  refine ⟨?_, h.gap, ?_⟩
  · obtain ⟨e, he, hA⟩ := h.trig_square
    refine IsTrigPoly.sub (IsTrigPoly.mono (two_mul e ▸ he) ?_)
      (IsTrigPoly.sum _ fun i _ => h.trig_majorant i)
    have : (fun x => ((‖A x‖ ^ 2 : ℝ) : ℂ)) = (fun x => (starRingEnd ℂ) (A x)) * A := by
      ext x; rw [Pi.mul_apply, Complex.conj_mul']; push_cast; rfl
    rw [IsTrigPoly, this]
    exact mul_mem (conj_mem hA) hA
  · rintro x ⟨i, hi⟩
    have h₁ := h.majorant i x hi
    have h₂ := Finset.single_le_sum (fun j _ => h.nonneg j x) (Finset.mem_univ i)
    linarith

/-- `d*(m, r)` is at most the least cost of a square-minus-majorant test. -/
theorem dStar_le_sqm (m : ℕ) (r : Fin m → ℝ) : dStar m r ≤ sqm m r :=
  le_iInf₂ fun _ ⟨_, _, h⟩ => dStar_le_iff.mpr ⟨_, h.isTest⟩

theorem IsSqm.mono {d e : ℕ} (hde : d ≤ e) {r : Fin m → ℝ} {A : UnitAddTorus (Fin m) → ℂ}
    {Q : Fin m → UnitAddTorus (Fin m) → ℝ} (h : IsSqm d r A Q) : IsSqm e r A Q where
  normalized := h.normalized
  trig_square := h.trig_square.imp fun _ h => ⟨h.1.trans hde, h.2⟩
  trig_majorant i := (h.trig_majorant i).mono hde
  nonneg := h.nonneg
  majorant := h.majorant
  gap := h.gap

/-- `sqm m r ≤ d` means exactly that a square-minus-majorant test of cost at most `d` exists. -/
theorem sqm_le_iff {r : Fin m → ℝ} {d : ℕ} : sqm m r ≤ d ↔ ∃ A Q, IsSqm d r A Q := by
  refine ⟨fun h => ?_, fun h => iInf₂_le d h⟩
  by_contra hno
  have : ((d + 1 : ℕ) : ℕ∞) ≤ sqm m r := le_iInf₂ fun e ⟨A, Q, hQ⟩ => by
    by_contra hlt
    have : e < d + 1 := by exact_mod_cast not_le.mp hlt
    exact hno ⟨A, Q, hQ.mono (by omega)⟩
  have : d + 1 ≤ d := by exact_mod_cast this.trans h
  omega

namespace Taper

/-! ### Real trigonometric sums -/

/-- `∑_{n ∈ N} c(n) Re e(n · x)`. -/
def trigSum (N : Finset (Fin m → ℤ)) (c : (Fin m → ℤ) → ℝ) (x : UnitAddTorus (Fin m)) : ℝ :=
  ∑ n ∈ N, c n * (mFourier n x).re

/-- A symmetric set of frequencies. -/
def Sym (N : Finset (Fin m → ℤ)) : Prop := ∀ n ∈ N, -n ∈ N

variable {N : Finset (Fin m → ℤ)} {c : (Fin m → ℤ) → ℝ}

theorem trigSum_ofReal (hN : Sym N) (hc : ∀ n, c (-n) = c n) (x : UnitAddTorus (Fin m)) :
    (trigSum N c x : ℂ) = ∑ n ∈ N, (c n : ℂ) * mFourier n x := by
  have h : (starRingEnd ℂ) (∑ n ∈ N, (c n : ℂ) * mFourier n x) =
      ∑ n ∈ N, (c n : ℂ) * mFourier n x := by
    rw [map_sum]
    refine Finset.sum_nbij' (fun n => -n) (fun n => -n) hN hN (fun n _ => neg_neg n)
      (fun n _ => neg_neg n) fun n _ => ?_
    rw [map_mul, Complex.conj_ofReal, hc, mFourier_neg]
  rw [← Complex.conj_eq_iff_re.mp h, trigSum, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

theorem trigSum_trig (hN : Sym N) (hc : ∀ n, c (-n) = c n) {d : ℕ}
    (hd : ∀ n ∈ N, c n ≠ 0 → l1 n ≤ d) : IsTrigPoly d (trigSum N c) := by
  have : (fun x => (trigSum N c x : ℂ)) = ∑ n ∈ N, (c n : ℂ) • ⇑(mFourier n) := by
    ext x; rw [trigSum_ofReal hN hc, Finset.sum_apply]; rfl
  rw [IsTrigPoly, this]
  refine Submodule.sum_mem _ fun n hn => ?_
  by_cases h : c n = 0
  · rw [h, Complex.ofReal_zero, zero_smul]; exact Submodule.zero_mem _
  · exact Submodule.smul_mem _ _ (char_mem_span (hd n hn h))

/-- Parseval's identity (5.4). -/
theorem trigSum_integral_sq (hN : Sym N) (hc : ∀ n, c (-n) = c n) :
    ∫ x, trigSum N c x ^ 2 ∂haar m = ∑ n ∈ N, c n ^ 2 := by
  have h : ∫ x, ((trigSum N c x ^ 2 : ℝ) : ℂ) ∂haar m = ((∑ n ∈ N, c n ^ 2 : ℝ) : ℂ) := by
    have e (x : UnitAddTorus (Fin m)) : ((trigSum N c x ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ N, ∑ l ∈ N, ((c n : ℂ) * c l) * mFourier (n + l) x := by
      rw [Complex.ofReal_pow, trigSum_ofReal hN hc, _root_.sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun l _ => ?_
      rw [mFourier_add]; ring
    have hi (n l : Fin m → ℤ) :
        Integrable (fun x => ((c n : ℂ) * c l) * mFourier (n + l) x) (haar m) :=
      integrable_of_continuous (continuous_const.mul (mFourier _).continuous)
    simp only [e]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun l _ => hi n l]
    push_cast
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_finsetSum _ fun l _ => hi n l, Finset.sum_eq_single (-n)]
    · rw [integral_const_mul, integral_char, ite_eq_left (add_neg_cancel n), hc]; ring
    · intro l _ hl
      rw [integral_const_mul, integral_char, ite_eq_right, mul_zero]
      exact fun h => hl (neg_eq_of_add_eq_zero_right h).symm
    · exact fun h => absurd (hN n hn) h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-! ### The taper -/

/-- The weights `ω₀ = 1`, `ω_{±j} = -p_j / 2` of (5.1), used for `|ℓ| ≤ D` only. -/
def omega (D : ℕ) (l : ℤ) : ℝ := if l = 0 then 1 else -(p D l.natAbs : ℝ) / 2

/-- `ω_n = ∏ᵢ ω_{nᵢ}`. -/
def omegaProd (D : ℕ) (n : Fin m → ℤ) : ℝ := ∏ i, omega D (n i)

/-- The coefficient `(y - |n|₁)₊ ω_n` of (5.2). -/
def coef (D : ℕ) (y : ℝ) (n : Fin m → ℤ) : ℝ := max (y - l1 n) 0 * omegaProd D n

/-- The frequencies with `|nᵢ| ≤ D` for all `i`. -/
def box (m D : ℕ) : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Icc (-(D : ℤ)) D

/-- The frequencies of `box m D` with `nᵢ = 0`. -/
def slice (D : ℕ) (i : Fin m) : Finset (Fin m → ℤ) :=
  Fintype.piFinset fun k => if k = i then {0} else Icc (-(D : ℤ)) D

/-- The taper `T = T_{[m], B}` of (5.2). -/
def T (D B : ℕ) : UnitAddTorus (Fin m) → ℝ := trigSum (box m D) (coef D B)

/-- `U_j = T_{[m] \ {i}, B - j}`, as a function on `𝕋ᵐ` that does not depend on `xᵢ`. -/
def U (D B : ℕ) (i : Fin m) (j : ℕ) : UnitAddTorus (Fin m) → ℝ :=
  trigSum (slice D i) (coef D ((B : ℝ) - j))

/-- `V_j = U_0 - U_j`. -/
def V (D B : ℕ) (i : Fin m) (j : ℕ) (x : UnitAddTorus (Fin m)) : ℝ := U D B i 0 x - U D B i j x

/-- `𝔠ᵢ = ∑_{j ≤ D} p_j (j + 20 B j² rᵢ²)` for a real radius. -/
def slabCR (D B : ℕ) (r : ℝ) : ℝ := ∑ j ∈ Icc 1 D, (p D j : ℝ) * (j + B * (20 * j ^ 2 * r ^ 2))

/-- `ϖᵢ = 1 - 4 (M² - 1) rᵢ²` for a real radius. -/
def slabMinR (M : ℕ) (r : ℝ) : ℝ := 1 - 4 * ((M : ℝ) ^ 2 - 1) * r ^ 2

/-- The slab majorant `Rᵢ` of (5.5). -/
def R (D B : ℕ) (r : ℝ) (i : Fin m) (x : UnitAddTorus (Fin m)) : ℝ :=
  slabCR D B r * ∑ j ∈ Icc 1 D,
    (p D j : ℝ) * (V D B i j x ^ 2 / j + 20 * j ^ 2 * r ^ 2 / B * U D B i j x ^ 2)

/-- The normalized Fejér kernel `W_M(x) = |∑_{a < M} e(ax)|² / M²`. -/
def W (M : ℕ) (x : UnitAddCircle) : ℝ := ‖∑ a ∈ range M, AddCircle.fourier (a : ℤ) x‖ ^ 2 / M ^ 2

/-- The majorant `Qᵢ = W_M(xᵢ) Rᵢ / ϖᵢ`. -/
def Q (D B M : ℕ) (r : Fin m → ℝ) (i : Fin m) (x : UnitAddTorus (Fin m)) : ℝ :=
  W M (x i) * R D B (r i) i x / slabMinR M (r i)

/-- The test polynomial `P = T² - ∑ᵢ Qᵢ` of Proposition 5.3. -/
def test (D B M : ℕ) (r : Fin m → ℝ) (x : UnitAddTorus (Fin m)) : ℝ :=
  T D B x ^ 2 - ∑ i, Q D B M r i x

/-! ### Sums of the weights -/

theorem p_nonneg (D j : ℕ) : 0 ≤ p D j := by
  rw [p, H]; positivity

theorem H_pos {D : ℕ} (hD : 1 ≤ D) : 0 < H D :=
  Finset.sum_pos (fun j hj => by have := (Finset.mem_Icc.mp hj).1; positivity) ⟨1, by simp [hD]⟩

theorem Omega_pos (D : ℕ) : 0 < Omega D := by
  rw [Omega]; positivity

/-- `∑_j p_j = 1`. -/
theorem sum_p {D : ℕ} (hD : 1 ≤ D) : ∑ j ∈ Icc 1 D, p D j = 1 := by
  have : ∑ j ∈ Icc 1 D, p D j = H D / H D := by
    conv_rhs => rw [H, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [p, div_div, H]
  rw [this, div_self (H_pos hD).ne']

theorem omega_zero (D : ℕ) : omega D 0 = 1 := by simp [omega]

theorem omega_neg (D : ℕ) (l : ℤ) : omega D (-l) = omega D l := by simp [omega]

theorem omega_nat (D : ℕ) {j : ℕ} (hj : 1 ≤ j) : omega D j = -(p D j : ℝ) / 2 := by
  rw [omega, ite_eq_right (by omega)]; simp

theorem sum_Icc_symm (g : ℤ → ℝ) (D : ℕ) :
    ∑ l ∈ Icc (-(D : ℤ)) D, g l = g 0 + ∑ j ∈ Icc 1 D, (g j + g (-j)) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have : Icc (-((D + 1 : ℕ) : ℤ)) (D + 1 : ℕ) =
        insert (-((D + 1 : ℕ) : ℤ)) (insert ((D + 1 : ℕ) : ℤ) (Icc (-(D : ℤ)) D)) := by
      ext l; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [this, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
      Finset.sum_Icc_succ_top (by omega)]
    ring

/-- `∑_ℓ ω_ℓ² = Ω`. -/
theorem sum_omega_sq (D : ℕ) : ∑ l ∈ Icc (-(D : ℤ)) D, omega D l ^ 2 = Omega D := by
  rw [sum_Icc_symm, omega_zero, Omega]
  push_cast
  rw [one_pow, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [omega_neg, omega_nat D (Finset.mem_Icc.mp hj).1]; ring

/-- `∑_ℓ |ℓ| ω_ℓ² = 1 / (2 H_D)`. -/
theorem sum_abs_omega_sq {D : ℕ} (hD : 1 ≤ D) :
    ∑ l ∈ Icc (-(D : ℤ)) D, (l.natAbs : ℝ) * omega D l ^ 2 = 1 / (2 * H D) := by
  have hH : (H D : ℝ) ≠ 0 := by exact_mod_cast (H_pos hD).ne'
  have h1 : ∑ j ∈ Icc 1 D, (p D j : ℝ) = 1 := by exact_mod_cast sum_p hD
  rw [sum_Icc_symm]
  have (j : ℕ) (hj : j ∈ Icc 1 D) : ((j : ℤ).natAbs : ℝ) * omega D j ^ 2 +
      ((-(j : ℤ)).natAbs : ℝ) * omega D (-j) ^ 2 = 1 / (2 * H D) * p D j := by
    have h := (Finset.mem_Icc.mp hj).1
    have hj0 : (j : ℝ) ≠ 0 := by positivity
    rw [omega_neg, omega_nat D h, Int.natAbs_neg, Int.natAbs_natCast, p]
    push_cast
    field_simp
    ring
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, h1]
  simp

theorem box_sym (m D : ℕ) : Sym (box m D) := fun n hn => by
  simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.neg_apply] at hn ⊢
  exact fun i => by have := hn i; omega

theorem mem_slice {D : ℕ} {i : Fin m} {n : Fin m → ℤ} :
    n ∈ slice D i ↔ n i = 0 ∧ ∀ k, k ≠ i → n k ∈ Icc (-(D : ℤ)) D := by
  simp only [slice, Fintype.mem_piFinset]
  refine ⟨fun h => ⟨by simpa using h i, fun k hk => by simpa [hk] using h k⟩, fun h k => ?_⟩
  by_cases hk : k = i
  · subst hk; simpa using h.1
  · simpa [hk] using h.2 k hk

theorem slice_sym (D : ℕ) (i : Fin m) : Sym (slice D i) := fun n hn => by
  simp only [mem_slice, Finset.mem_Icc, Pi.neg_apply] at hn ⊢
  exact ⟨by rw [hn.1, neg_zero], fun k hk => by have := hn.2 k hk; omega⟩

theorem coef_neg (D : ℕ) (y : ℝ) (n : Fin m → ℤ) : coef D y (-n) = coef D y n := by
  simp only [coef, l1_neg, omegaProd, Pi.neg_apply, omega_neg]

/-- `∑_{n ∈ box} ω_n² = Ωᵐ`. -/
theorem sum_box (m D : ℕ) : ∑ n ∈ box m D, omegaProd D n ^ 2 = (Omega D : ℝ) ^ m := by
  simp only [omegaProd, ← Finset.prod_pow]
  rw [box, ← Finset.prod_univ_sum (fun _ => Icc (-(D : ℤ)) D) fun _ l => omega D l ^ 2]
  simp [sum_omega_sq]

/-- `∑_{n ∈ slice} ω_n² = Ωᵐ⁻¹`. -/
theorem sum_slice (D : ℕ) (i : Fin m) :
    ∑ n ∈ slice D i, omegaProd D n ^ 2 = (Omega D : ℝ) ^ (m - 1) := by
  simp only [omegaProd, ← Finset.prod_pow]
  rw [slice, ← Finset.prod_univ_sum (fun k => if k = i then {0} else Icc (-(D : ℤ)) D)
    fun _ l => omega D l ^ 2, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Finset.prod_congr rfl (g := fun _ => (Omega D : ℝ))]
  · simp [omega_zero]
  · intro k hk
    rw [ite_eq_right (Finset.ne_of_mem_erase hk), sum_omega_sq]

/-- `∑_{n ∈ box} |n|₁ ω_n² = m Ωᵐ⁻¹ / (2 H_D)`, the first moment in (5.3). -/
theorem sum_box_l1 (m : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    ∑ n ∈ box m D, (l1 n : ℝ) * omegaProd D n ^ 2 =
      m * ((Omega D : ℝ) ^ (m - 1) * (1 / (2 * H D))) := by
  have h (i : Fin m) : ∑ n ∈ box m D, ((n i).natAbs : ℝ) * omegaProd D n ^ 2 =
      (Omega D : ℝ) ^ (m - 1) * (1 / (2 * H D)) := by
    have e (n : Fin m → ℤ) : ((n i).natAbs : ℝ) * omegaProd D n ^ 2 =
        ∏ k, (if k = i then ((n k).natAbs : ℝ) else 1) * omega D (n k) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ i, ite_eq_left (Finset.mem_univ i),
        omegaProd, Finset.prod_pow]
    simp only [e]
    rw [box, ← Finset.prod_univ_sum (fun _ => Icc (-(D : ℤ)) D)
      fun k l => (if k = i then (l.natAbs : ℝ) else 1) * omega D l ^ 2,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Finset.prod_congr rfl (g := fun _ => (Omega D : ℝ))]
    · simp only [ite_true]
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, mul_comm]
      congr 1
      simpa using sum_abs_omega_sq hD
    · intro k hk
      simp [Finset.ne_of_mem_erase hk, sum_omega_sq]
  have e (n : Fin m → ℤ) : (l1 n : ℝ) * omegaProd D n ^ 2 =
      ∑ i, ((n i).natAbs : ℝ) * omegaProd D n ^ 2 := by
    rw [l1, Nat.cast_sum, Finset.sum_mul]
  simp only [e]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun i _ => h i]
  simp

/-! ### Lemma 5.1 -/

/-- Lemma 5.1 (i): `∫ T² ≥ Ωᵐ Γ²` when `Γ > 0`. -/
theorem integral_T_sq {D B : ℕ} (hD : 1 ≤ D) (hG : 0 < Gam m D B) :
    (Omega D : ℝ) ^ m * (Gam m D B : ℝ) ^ 2 ≤
      ∫ x, (T D B : UnitAddTorus (Fin m) → ℝ) x ^ 2 ∂haar m := by
  have hG' : (0 : ℝ) < Gam m D B := by exact_mod_cast hG
  rw [T, trigSum_integral_sq (box_sym m D) (coef_neg D _)]
  have key (n : Fin m → ℤ) : (2 * Gam m D B * B - (Gam m D B : ℝ) ^ 2) * omegaProd D n ^ 2 -
      2 * Gam m D B * ((l1 n : ℝ) * omegaProd D n ^ 2) ≤ coef D B n ^ 2 := by
    have h : 2 * (Gam m D B : ℝ) * (B - l1 n) - (Gam m D B : ℝ) ^ 2 ≤
        max ((B : ℝ) - l1 n) 0 ^ 2 := by
      rcases le_total 0 ((B : ℝ) - l1 n) with h0 | h0
      · rw [max_eq_left h0]; nlinarith [sq_nonneg ((B : ℝ) - l1 n - Gam m D B)]
      · rw [max_eq_right h0]; nlinarith
    rw [coef, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg (omegaProd D n))]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun n _ => key n)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_box, sum_box_l1 m hD]
  have hO : (Omega D : ℝ) ≠ 0 := by exact_mod_cast (Omega_pos D).ne'
  have hH : (H D : ℝ) ≠ 0 := by exact_mod_cast (H_pos hD).ne'
  have hm : (m : ℝ) * ((Omega D : ℝ) ^ (m - 1) * (1 / (2 * H D))) =
      (Omega D : ℝ) ^ m * (B - Gam m D B) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [Gam]
    · rw [← Nat.sub_add_cancel hm, Nat.add_sub_cancel, pow_succ, Gam]
      push_cast
      field_simp
      ring
  rw [hm]; ring

theorem U_trig {D B : ℕ} (i : Fin m) (j : ℕ) : IsTrigPoly (B - 1) (U D B i j) := by
  refine trigSum_trig (slice_sym D i) (coef_neg D _) fun n _ h => ?_
  by_contra hn
  refine h ?_
  have : (B : ℝ) ≤ l1 n := by exact_mod_cast (by omega : B ≤ l1 n)
  rw [coef, max_eq_right (by have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith), zero_mul]

theorem T_trig {D B : ℕ} : IsTrigPoly (B - 1) (T D B : UnitAddTorus (Fin m) → ℝ) := by
  refine trigSum_trig (box_sym m D) (coef_neg D _) fun n _ h => ?_
  by_contra hn
  refine h ?_
  have : (B : ℝ) ≤ l1 n := by exact_mod_cast (by omega : B ≤ l1 n)
  rw [coef, max_eq_right (by linarith), zero_mul]

theorem V_eq (D B : ℕ) (i : Fin m) (j : ℕ) :
    V D B i j =
      trigSum (slice D i) fun n => coef D ((B : ℝ) - (0 : ℕ)) n - coef D ((B : ℝ) - j) n := by
  ext x
  simp only [V, U, trigSum, sub_mul, Finset.sum_sub_distrib]

/-- Lemma 5.1 (ii): `∫ U_j² ≤ B² Ωᵐ⁻¹`. -/
theorem integral_U_sq (D B : ℕ) (i : Fin m) (j : ℕ) :
    ∫ x, U D B i j x ^ 2 ∂haar m ≤ (B : ℝ) ^ 2 * (Omega D : ℝ) ^ (m - 1) := by
  rw [U, trigSum_integral_sq (slice_sym D i) (coef_neg D _), ← sum_slice D i, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coef, mul_pow]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) ?_ 2) (sq_nonneg _)
  have h₁ : (0 : ℝ) ≤ j := j.cast_nonneg
  have h₂ : (0 : ℝ) ≤ l1 n := (l1 n).cast_nonneg
  exact max_le (by linarith) B.cast_nonneg

/-- Lemma 5.1 (ii): `∫ V_j² ≤ j² Ωᵐ⁻¹`. -/
theorem integral_V_sq (D B : ℕ) (i : Fin m) (j : ℕ) :
    ∫ x, V D B i j x ^ 2 ∂haar m ≤ (j : ℝ) ^ 2 * (Omega D : ℝ) ^ (m - 1) := by
  rw [V_eq, trigSum_integral_sq (slice_sym D i) fun n => by simp only [coef_neg], ← sum_slice D i,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [coef, coef, ← sub_mul, mul_pow]
  have h₁ : (0 : ℝ) ≤ j := j.cast_nonneg
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) (sq_nonneg _)
  · rw [sub_nonneg]; exact max_le_max (by push_cast; linarith) le_rfl
  · rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg h₁ (le_max_right _ _))
    have := le_max_left ((B : ℝ) - j - l1 n) 0
    push_cast; linarith

/-! ### Lemma 5.2: the slab majorant -/

/-- `n` with `nᵢ` replaced by `l`, for `nᵢ = 0`: the length. -/
theorem l1_update {n : Fin m → ℤ} {i : Fin m} (hn : n i = 0) (l : ℤ) :
    l1 (Function.update n i l) = l.natAbs + l1 n := by
  rw [l1, l1, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase univ (fun k => (n k).natAbs) (Finset.mem_univ i), hn,
    Function.update_self, Int.natAbs_zero, zero_add]
  congr 1
  exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem prod_update {R : Type*} [CommMonoid R] (f : Fin m → ℤ → R) {n : Fin m → ℤ} {i : Fin m}
    (hn : n i = 0) (h1 : f i 0 = 1) (l : ℤ) :
    ∏ k, f k (Function.update n i l k) = f i l * ∏ k, f k (n k) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase univ (fun k => f k (n k)) (Finset.mem_univ i), hn, h1,
    Function.update_self, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem coef_update {D B : ℕ} {n : Fin m → ℤ} {i : Fin m} (hn : n i = 0) (l : ℤ) :
    coef D B (Function.update n i l) = omega D l * coef D ((B : ℝ) - l.natAbs) n := by
  have h : omegaProd D (Function.update n i l) = omega D l * omegaProd D n :=
    prod_update (fun _ => omega D) hn (omega_zero D) l
  rw [coef, coef, h, l1_update hn, Nat.cast_add, ← sub_sub]
  ring

theorem char_update {n : Fin m → ℤ} {i : Fin m} (hn : n i = 0) (l : ℤ) (x : UnitAddTorus (Fin m)) :
    mFourier (Function.update n i l) x = AddCircle.fourier l (x i) * mFourier n x :=
  prod_update (fun k l => AddCircle.fourier l (x k)) hn AddCircle.fourier_zero l

/-- Summing over the box one coordinate at a time. -/
theorem sum_box_eq {A : Type*} [AddCommMonoid A] (D : ℕ) (i : Fin m) (g : (Fin m → ℤ) → A) :
    ∑ n ∈ box m D, g n =
      ∑ l ∈ Icc (-(D : ℤ)) D, ∑ n ∈ slice D i, g (Function.update n i l) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun n _ => (n i, Function.update n i 0))
    (fun q _ => Function.update q.2 i q.1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [box, Fintype.mem_piFinset] at hn
    rw [Finset.mem_product, mem_slice]
    exact ⟨hn i, by simp, fun k hk => by simpa [hk] using hn k⟩
  · rintro ⟨l, n⟩ hq
    rw [Finset.mem_product, mem_slice] at hq
    simp only [box, Fintype.mem_piFinset]
    intro k
    by_cases hk : k = i
    · subst hk; simpa using hq.1
    · simpa [hk] using hq.2.2 k hk
  · intro n _; simp
  · rintro ⟨l, n⟩ hq
    rw [Finset.mem_product, mem_slice] at hq
    have : Function.update n i 0 = n := by rw [← hq.2.1, Function.update_eq_self]
    simp [this]
  · intro n _; simp

/-- `cos 2πjx` as the real part of the character. -/
def cs (j : ℤ) (x : UnitAddCircle) : ℝ := (AddCircle.fourier j x).re

theorem cs_neg (j : ℤ) (x : UnitAddCircle) : cs (-j) x = cs j x := by
  rw [cs, cs, AddCircle.fourier_neg, Complex.conj_re]

/-- Sorting the terms of `T` by `nᵢ`. -/
theorem T_eq_sum (D B : ℕ) (i : Fin m) (x : UnitAddTorus (Fin m)) :
    T D B x = ∑ l ∈ Icc (-(D : ℤ)) D, omega D l * cs l (x i) * U D B i l.natAbs x := by
  have h : ((T D B x : ℝ) : ℂ) = ∑ l ∈ Icc (-(D : ℤ)) D,
      ((omega D l : ℝ) : ℂ) * AddCircle.fourier l (x i) * ((U D B i l.natAbs x : ℝ) : ℂ) := by
    rw [T, trigSum_ofReal (box_sym m D) (coef_neg D _), sum_box_eq D i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [U, trigSum_ofReal (slice_sym D i) (coef_neg D _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have h0 := (mem_slice.mp hn).1
    rw [coef_update h0, char_update h0]
    push_cast; ring
  have := congrArg Complex.re h
  rw [Complex.ofReal_re, Complex.re_sum] at this
  rw [this]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.re_mul_ofReal, Complex.re_ofReal_mul, cs]

/-- `T = ∑_j p_j (V_j + (1 - cos 2πjxᵢ) U_j)`. -/
theorem T_eq {D : ℕ} (hD : 1 ≤ D) (B : ℕ) (i : Fin m) (x : UnitAddTorus (Fin m)) :
    T D B x = ∑ j ∈ Icc 1 D, (p D j : ℝ) * (V D B i j x + (1 - cs j (x i)) * U D B i j x) := by
  have h1 : ∑ j ∈ Icc 1 D, (p D j : ℝ) = 1 := by exact_mod_cast sum_p hD
  have hc : cs 0 (x i) = 1 := by simp [cs]
  rw [T_eq_sum D B i, sum_Icc_symm, omega_zero, hc, one_mul, one_mul, Int.natAbs_zero]
  have e : U D B i 0 x = ∑ j ∈ Icc 1 D, (p D j : ℝ) * U D B i 0 x := by
    rw [← Finset.sum_mul, h1, one_mul]
  rw [e, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [omega_neg, cs_neg, omega_nat D (Finset.mem_Icc.mp hj).1, Int.natAbs_neg,
    Int.natAbs_natCast, V]
  ring

theorem cs_le_one (j : ℤ) (x : UnitAddCircle) : cs j x ≤ 1 :=
  (Complex.re_le_norm _).trans (by simp [AddCircle.fourier_apply])

/-- `1 - cos 2πjx ≤ 20 j² r²` for `‖x‖ ≤ r`. -/
theorem cs_ge {x : UnitAddCircle} {r : ℝ} (hx : ‖x‖ ≤ r) (j : ℤ) :
    1 - 20 * j ^ 2 * r ^ 2 ≤ cs j x := by
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
  change ‖(y : UnitAddCircle)‖ ≤ r at hx
  rw [UnitAddCircle.norm_eq] at hx
  have hy : (y : UnitAddCircle) = ((y - round y : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, sub_eq_self.mpr]
    exact AddCircle.coe_eq_zero_iff _ |>.mpr ⟨round y, by simp⟩
  have hc (t : ℝ) : cs j (t : UnitAddCircle) = Real.cos (2 * Real.pi * j * t) := by
    rw [cs, AddCircle.fourier_coe_apply]
    have : (2 * Real.pi * Complex.I * (j : ℂ) * t / ((1 : ℝ) : ℂ) : ℂ)
        = ((2 * Real.pi * j * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [hy, hc]
  refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
  have hpi : Real.pi ^ 2 ≤ 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have ht : (y - round y) ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith [neg_abs_le (y - round y)])
    ((le_abs_self _).trans hx)
  have h1 : (j : ℝ) ^ 2 * (y - round y) ^ 2 ≤ j ^ 2 * r ^ 2 :=
    mul_le_mul_of_nonneg_left ht (sq_nonneg _)
  have h2 : Real.pi ^ 2 * ((j : ℝ) ^ 2 * (y - round y) ^ 2) ≤ 10 * (j ^ 2 * r ^ 2) :=
    mul_le_mul hpi h1 (by positivity) (by norm_num)
  nlinarith

theorem slabCR_nonneg (D B : ℕ) (r : ℝ) : 0 ≤ slabCR D B r :=
  Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast p_nonneg D j) (by positivity)

theorem R_nonneg (D B : ℕ) (r : ℝ) (i : Fin m) (x : UnitAddTorus (Fin m)) : 0 ≤ R D B r i x :=
  mul_nonneg (slabCR_nonneg D B r) <| Finset.sum_nonneg fun j _ =>
    mul_nonneg (by exact_mod_cast p_nonneg D j) (by positivity)

/-- Lemma 5.2: `T² ≤ Rᵢ` on the slab `‖xᵢ‖ ≤ r`. -/
theorem T_sq_le_R {D B : ℕ} (hD : 1 ≤ D) (hB : 1 ≤ B) {r : ℝ} {i : Fin m} {x : UnitAddTorus (Fin m)}
    (hx : ‖x i‖ ≤ r) : T D B x ^ 2 ≤ R D B r i x := by
  rw [T_eq hD B i x, R, slabCR]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => ?_) (fun j _ => ?_) fun j hj => ?_
  · exact mul_nonneg (by exact_mod_cast p_nonneg D j) (by positivity)
  · exact mul_nonneg (by exact_mod_cast p_nonneg D j) (by positivity)
  · have hj0 : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
    have hw := cs_ge hx j
    have hw1 := cs_le_one j (x i)
    push_cast at hw
    set w := 1 - cs j (x i) with hwdef
    set χ : ℝ := 20 * j ^ 2 * r ^ 2
    have hw0 : 0 ≤ w := by linarith
    have hwχ : w ≤ χ := by linarith
    have hχ : 0 ≤ χ := hw0.trans hwχ
    generalize V D B i j x = v
    generalize U D B i j x = q
    have h1 : (v + w * q) ^ 2 ≤ (|v| + χ * |q|) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · have h2 : w * |q| ≤ χ * |q| := mul_le_mul_of_nonneg_right hwχ (abs_nonneg q)
        have h3 : w * -|q| ≤ w * q := mul_le_mul_of_nonneg_left (neg_abs_le q) hw0
        linarith [neg_abs_le v]
      · have h2 : w * |q| ≤ χ * |q| := mul_le_mul_of_nonneg_right hwχ (abs_nonneg q)
        have h3 : w * q ≤ w * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) hw0
        linarith [le_abs_self v]
    have h2 : (|v| + χ * |q|) ^ 2 ≤ (j + B * χ) * (v ^ 2 / j + χ / B * q ^ 2) := by
      have e : (j + B * χ) * (v ^ 2 / j + χ / B * q ^ 2) - (|v| + χ * |q|) ^ 2 =
          χ * (j * |q| - B * |v|) ^ 2 / (j * B) := by
        rw [← sq_abs v, ← sq_abs q]; field_simp; ring
      have : 0 ≤ χ * (j * |q| - B * |v|) ^ 2 / (j * B) := by positivity
      linarith
    calc ((p D j : ℝ) * (v + w * q)) ^ 2 = (p D j : ℝ) ^ 2 * (v + w * q) ^ 2 := mul_pow _ _ _
      _ ≤ (p D j : ℝ) ^ 2 * ((j + B * χ) * (v ^ 2 / j + χ / B * q ^ 2)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg _)
      _ = _ := by ring

theorem R_trig (D B : ℕ) (r : ℝ) (i : Fin m) :
    IsTrigPoly ((B - 1) + (B - 1)) (R D B r i : UnitAddTorus (Fin m) → ℝ) := by
  refine IsTrigPoly.const_mul _ (IsTrigPoly.sum _ fun j _ => IsTrigPoly.const_mul _ ?_)
  have h : IsTrigPoly ((B - 1) + (B - 1)) fun x : UnitAddTorus (Fin m) =>
      1 / (j : ℝ) * V D B i j x ^ 2 + 20 * j ^ 2 * r ^ 2 / B * U D B i j x ^ 2 :=
    ((((U_trig i 0).sub (U_trig i j)).sq).const_mul _).add ((U_trig i j).sq.const_mul _)
  simpa only [one_div_mul_eq_div] using h

/-- Lemma 5.2: `∫ Rᵢ ≤ 𝔠ᵢ² Ωᵐ⁻¹`. -/
theorem integral_R (D : ℕ) {B : ℕ} (hB : 1 ≤ B) (r : ℝ) (i : Fin m) :
    ∫ x, R D B r i x ∂haar m ≤ slabCR D B r ^ 2 * (Omega D : ℝ) ^ (m - 1) := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hV (j : ℕ) : Integrable (fun x => V D B i j x ^ 2 / (j : ℝ)) (haar m) :=
    (((U_trig i 0).sub (U_trig i j)).sq.integrable).div_const _
  have hU (j : ℕ) : Integrable (fun x => 20 * j ^ 2 * r ^ 2 / B * U D B i j x ^ 2) (haar m) :=
    ((U_trig i j).sq.integrable).const_mul _
  have hVU (j : ℕ) : Integrable (fun x => (p D j : ℝ) * (V D B i j x ^ 2 / j +
      20 * j ^ 2 * r ^ 2 / B * U D B i j x ^ 2)) (haar m) := ((hV j).add (hU j)).const_mul _
  simp only [R]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => hVU j,
    _root_.sq (slabCR D B r), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (slabCR_nonneg D B r)
  rw [slabCR, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (Finset.mem_Icc.mp hj).1
  rw [integral_const_mul, mul_assoc (p D j : ℝ), integral_add (hV j) (hU j), integral_div,
    integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by exact_mod_cast p_nonneg D j)
  have h₁ := div_le_div_of_nonneg_right (integral_V_sq D B i j) hj0.le
  have h₂ := mul_le_mul_of_nonneg_left (integral_U_sq D B i j)
    (by positivity : 0 ≤ 20 * (j : ℝ) ^ 2 * r ^ 2 / B)
  refine (add_le_add h₁ h₂).trans (le_of_eq ?_)
  field_simp

/-! ### The Fejér factor -/

theorem W_nonneg (M : ℕ) (x : UnitAddCircle) : 0 ≤ W M x := by
  rw [W]; positivity

theorem W_ofReal (M : ℕ) (x : UnitAddCircle) :
    (W M x : ℂ) = ∑ a ∈ range M, ∑ b ∈ range M, (1 / (M : ℂ) ^ 2) *
      AddCircle.fourier ((a : ℤ) - b) x := by
  rw [W]
  push_cast
  rw [← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← AddCircle.fourier_neg, ← AddCircle.fourier_add, ← sub_eq_add_neg]
  ring

theorem W_eq (M : ℕ) (x : UnitAddCircle) :
    W M x = ∑ a ∈ range M, ∑ b ∈ range M, (1 / (M : ℝ) ^ 2) * cs ((a : ℤ) - b) x := by
  have := congrArg Complex.re (W_ofReal M x)
  rw [Complex.ofReal_re, Complex.re_sum] at this
  rw [this]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (1 / (M : ℂ) ^ 2) = ((1 / (M : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, cs]

theorem sum_sub_sq (M : ℕ) : ∑ a ∈ range M, ∑ b ∈ range M, ((a : ℝ) - b) ^ 2 =
    (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6 := by
  have h1 (M : ℕ) : ∑ a ∈ range M, (a : ℝ) = M * (M - 1) / 2 := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h2 (M : ℕ) : ∑ a ∈ range M, (a : ℝ) ^ 2 = M * (M - 1) * (2 * M - 1) / 6 := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have (a : ℕ) : ∑ b ∈ range M, ((a : ℝ) - b) ^ 2 =
      M * (a : ℝ) ^ 2 - 2 * (M * (M - 1) / 2) * a + M * (M - 1) * (2 * M - 1) / 6 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h2,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- `W_M(x) ≥ ϖ` on the slab `‖x‖ ≤ r`. -/
theorem slabMinR_le_W {M : ℕ} (hM : 1 ≤ M) {x : UnitAddCircle} {r : ℝ} (hx : ‖x‖ ≤ r) :
    slabMinR M r ≤ W M x := by
  have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h : ∑ a ∈ range M, ∑ b ∈ range M, (1 / (M : ℝ) ^ 2) * (1 - 20 * ((a : ℝ) - b) ^ 2 * r ^ 2) ≤
      W M x := by
    rw [W_eq]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := cs_ge hx ((a : ℤ) - b)
    push_cast at this
    exact this
  refine le_trans ?_ h
  have e : ∑ a ∈ range M, ∑ b ∈ range M, (1 / (M : ℝ) ^ 2) * (1 - 20 * ((a : ℝ) - b) ^ 2 * r ^ 2) =
      1 - 10 / 3 * ((M : ℝ) ^ 2 - 1) * r ^ 2 := by
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_sub_sq,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  rw [e, slabMinR]
  have : 0 ≤ ((M : ℝ) ^ 2 - 1) * r ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg r)
  linarith

theorem char_single (i : Fin m) (l : ℤ) (x : UnitAddTorus (Fin m)) :
    mFourier (Pi.single i l) x = AddCircle.fourier l (x i) := by
  have := char_update (n := (0 : Fin m → ℤ)) (i := i) rfl l x
  rwa [mFourier_zero, one_apply, mul_one] at this

theorem W_trig {M : ℕ} (i : Fin m) :
    IsTrigPoly (M - 1) fun x : UnitAddTorus (Fin m) => W M (x i) := by
  have : (fun x : UnitAddTorus (Fin m) => (W M (x i) : ℂ)) = ∑ a ∈ range M, ∑ b ∈ range M,
      (1 / (M : ℂ) ^ 2) • ⇑(mFourier (Pi.single i ((a : ℤ) - b))) := by
    ext x
    rw [W_ofReal, Finset.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Pi.smul_apply, char_single, smul_eq_mul]
  rw [IsTrigPoly, this]
  refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb =>
    Submodule.smul_mem _ _ (char_mem_span ?_)
  have h := l1_update (n := (0 : Fin m → ℤ)) (i := i) rfl ((a : ℤ) - b)
  rw [show l1 (0 : Fin m → ℤ) = 0 by simp [l1], add_zero] at h
  refine h.trans_le ?_
  have := Finset.mem_range.mp ha
  have := Finset.mem_range.mp hb
  omega

/-! ### Functions that do not depend on `xᵢ` -/

/-- Trigonometric polynomials whose frequencies have `nᵢ = 0`. -/
def Free (i : Fin m) : Submodule ℂ (UnitAddTorus (Fin m) → ℂ) :=
  Submodule.span ℂ ((fun n : Fin m → ℤ => ⇑(mFourier n)) '' {n | n i = 0})

theorem Free_mul {i : Fin m} {F G : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Free i) (hG : G ∈ Free i) :
    F * G ∈ Free i := by
  have h := Submodule.mul_mem_mul hF hG
  rw [Free, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨n, hn, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  have hn : n i = 0 := hn
  have hl : l i = 0 := hl
  exact ⟨n + l, by simp [hn, hl], by ext x; exact mFourier_add⟩

theorem Free_le (i : Fin m) : Free i ≤ Trig m :=
  Submodule.span_mono (Set.image_subset_range _ _)

theorem U_free (D B : ℕ) (i : Fin m) (j : ℕ) : (fun x => (U D B i j x : ℂ)) ∈ Free i := by
  have : (fun x => (U D B i j x : ℂ)) =
      ∑ n ∈ slice D i, (coef D ((B : ℝ) - j) n : ℂ) • ⇑(mFourier n) := by
    ext x; rw [U, trigSum_ofReal (slice_sym D i) (coef_neg D _), Finset.sum_apply]; rfl
  rw [this]
  exact Submodule.sum_mem _ fun n hn =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, (mem_slice.mp hn).1, rfl⟩)

theorem R_free (D B : ℕ) (r : ℝ) (i : Fin m) : (fun x => (R D B r i x : ℂ)) ∈ Free i := by
  have hV (j : ℕ) : (fun x => (V D B i j x : ℂ)) ∈ Free i := by
    simp only [V, Complex.ofReal_sub]
    exact Submodule.sub_mem _ (U_free D B i 0) (U_free D B i j)
  have : (fun x => (R D B r i x : ℂ)) = (slabCR D B r : ℂ) • ∑ j ∈ Icc 1 D, ((p D j : ℝ) : ℂ) •
      ((((1 / j : ℝ) : ℂ)) • ((fun x => (V D B i j x : ℂ)) * fun x => (V D B i j x : ℂ)) +
        ((20 * j ^ 2 * r ^ 2 / B : ℝ) : ℂ) •
          ((fun x => (U D B i j x : ℂ)) * fun x => (U D B i j x : ℂ))) := by
    ext x
    simp only [R, Pi.smul_apply, Finset.sum_apply, Pi.add_apply, Pi.mul_apply, smul_eq_mul]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  exact Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <|
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Free_mul (hV j) (hV j)))
      (Submodule.smul_mem _ _ (Free_mul (U_free D B i j) (U_free D B i j)))

/-- A character of `xᵢ` integrates independently of a function free of `xᵢ`. -/
theorem integral_fourier_mul {i : Fin m} {F : UnitAddTorus (Fin m) → ℂ} (hF : F ∈ Free i) (l : ℤ) :
    ∫ x, AddCircle.fourier l (x i) * F x ∂haar m = if l = 0 then ∫ x, F x ∂haar m else 0 := by
  have hc : Continuous fun x : UnitAddTorus (Fin m) => AddCircle.fourier l (x i) :=
    (AddCircle.fourier l).continuous.comp (continuous_apply i)
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    have hn : n i = 0 := hn
    simp only [← char_update hn, integral_char]
    by_cases hl : l = 0
    · subst hl; rw [ite_eq_left rfl, ← hn, Function.update_eq_self]
    · rw [ite_eq_right hl, ite_eq_right]
      exact fun h => hl (by simpa using congrFun h i)
  | zero => simp
  | add F G hF hG h₁ h₂ =>
    have iF := continuous_of_mem (Free_le i hF)
    have iG := continuous_of_mem (Free_le i hG)
    have e₁ : ∫ x, (F + G) x ∂haar m = ∫ x, F x ∂haar m + ∫ x, G x ∂haar m :=
      integral_add (integrable_of_continuous iF) (integrable_of_continuous iG)
    have e₂ : ∫ x, AddCircle.fourier l (x i) * (F + G) x ∂haar m =
        ∫ x, AddCircle.fourier l (x i) * F x ∂haar m +
          ∫ x, AddCircle.fourier l (x i) * G x ∂haar m := by
      simp only [Pi.add_apply, mul_add]
      exact integral_add (integrable_of_continuous (hc.mul iF))
        (integrable_of_continuous (hc.mul iG))
    rw [e₁, e₂, h₁, h₂]
    split_ifs <;> simp
  | smul a F _ h =>
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a]
    rw [integral_const_mul, integral_const_mul, h]
    split_ifs <;> simp

/-- `∫ W_M(xᵢ) Rᵢ = (1/M) ∫ Rᵢ`, since `Rᵢ` does not depend on `xᵢ`. -/
theorem integral_W_mul_R {M : ℕ} (hM : 1 ≤ M) (D B : ℕ) (r : ℝ) (i : Fin m) :
    ∫ x, W M (x i) * R D B r i x ∂haar m = 1 / M * ∫ x, R D B r i x ∂haar m := by
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
  have hR := R_free D B r i
  have hi (l : ℤ) : Integrable (fun x => 1 / (M : ℂ) ^ 2 *
      (AddCircle.fourier l (x i) * (R D B r i x : ℂ))) (haar m) :=
    integrable_of_continuous (continuous_const.mul
      (((AddCircle.fourier l).continuous.comp (continuous_apply i)).mul
        (continuous_of_mem (Free_le i hR))))
  have h : ∫ x, ((W M (x i) * R D B r i x : ℝ) : ℂ) ∂haar m =
      ((1 / M * ∫ x, R D B r i x ∂haar m : ℝ) : ℂ) := by
    have e (x : UnitAddTorus (Fin m)) : ((W M (x i) * R D B r i x : ℝ) : ℂ) =
        ∑ a ∈ range M, ∑ b ∈ range M, 1 / (M : ℂ) ^ 2 *
          (AddCircle.fourier ((a : ℤ) - b) (x i) * (R D B r i x : ℂ)) := by
      rw [Complex.ofReal_mul, W_ofReal, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
    simp only [e]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi _]
    have ha (a : ℕ) (ha : a ∈ range M) : ∫ x, ∑ b ∈ range M, 1 / (M : ℂ) ^ 2 *
        (AddCircle.fourier ((a : ℤ) - b) (x i) * (R D B r i x : ℂ)) ∂haar m =
        1 / (M : ℂ) ^ 2 * ∫ x, (R D B r i x : ℂ) ∂haar m := by
      rw [integral_finsetSum _ fun b _ => hi _, Finset.sum_eq_single a]
      · rw [integral_const_mul, integral_fourier_mul hR, ite_eq_left (sub_self _)]
      · intro b _ hb
        rw [integral_const_mul, integral_fourier_mul hR, ite_eq_right (by omega), mul_zero]
      · exact fun h => absurd ha h
    rw [Finset.sum_congr rfl ha, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      integral_complex_ofReal]
    push_cast
    field_simp
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-! ### Proposition 5.3 -/

section Prop53

variable {D B M : ℕ} {r : Fin m → ℝ}

theorem Q_nonneg (hr : ∀ i, 0 < slabMinR M (r i)) (i : Fin m) (x : UnitAddTorus (Fin m)) :
    0 ≤ Q D B M r i x :=
  div_nonneg (mul_nonneg (W_nonneg M _) (R_nonneg D B _ i x)) (hr i).le

theorem Q_trig (hB : 1 ≤ B) (hM : 1 ≤ M) (i : Fin m) :
    IsTrigPoly (cost B M) (Q D B M r i : UnitAddTorus (Fin m) → ℝ) := by
  have h := (((W_trig (M := M) i).mul (R_trig D B (r i) i)).const_mul (1 / slabMinR M (r i)))
  simp only [one_div_mul_eq_div] at h
  exact h.mono (by rw [cost]; omega)

/-- `Qᵢ ≥ T²` on the slab `‖xᵢ‖ ≤ rᵢ`. -/
theorem T_sq_le_Q (hD : 1 ≤ D) (hB : 1 ≤ B) (hM : 1 ≤ M) (hr : ∀ i, 0 < slabMinR M (r i))
    {i : Fin m} {x : UnitAddTorus (Fin m)} (hx : ‖x i‖ ≤ r i) : T D B x ^ 2 ≤ Q D B M r i x := by
  rw [Q, le_div_iff₀ (hr i), mul_comm]
  exact mul_le_mul (slabMinR_le_W hM hx) (T_sq_le_R hD hB hx) (sq_nonneg _) (W_nonneg M _)

/-- `∫ Qᵢ ≤ 𝔠ᵢ² Ωᵐ⁻¹ / (M ϖᵢ)`. -/
theorem integral_Q_le (hB : 1 ≤ B) (hM : 1 ≤ M) (hr : ∀ i, 0 < slabMinR M (r i)) (i : Fin m) :
    ∫ x, Q D B M r i x ∂haar m ≤
      slabCR D B (r i) ^ 2 / (M * slabMinR M (r i)) * ((Omega D : ℝ) ^ m / Omega D) := by
  have hO : (0 : ℝ) < Omega D := by exact_mod_cast Omega_pos D
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [Q]
  rw [integral_div, integral_W_mul_R hM, div_le_iff₀ (hr i)]
  have hm : (Omega D : ℝ) ^ m / Omega D = (Omega D : ℝ) ^ (m - 1) := by
    rw [div_eq_iff hO.ne', ← pow_succ, Nat.sub_add_cancel i.pos]
  rw [hm]
  refine (mul_le_mul_of_nonneg_left (integral_R D hB (r i) i) (by positivity)).trans (le_of_eq ?_)
  have := (hr i).ne'
  field_simp

/-- `∫ P > 0` under condition (5.6). -/
theorem integral_test_pos (hD : 1 ≤ D) (hB : 1 ≤ B) (hM : 1 ≤ M) (hG : 0 < Gam m D B)
    (hr : ∀ i, 0 < slabMinR M (r i))
    (hc : ∑ i, slabCR D B (r i) ^ 2 / (M * slabMinR M (r i)) < Omega D * (Gam m D B : ℝ) ^ 2) :
    0 < ∫ x, test D B M r x ∂haar m := by
  have hO : (0 : ℝ) < Omega D := by exact_mod_cast Omega_pos D
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  simp only [test]
  rw [integral_sub T_trig.sq.integrable
    (integrable_finsetSum _ fun i _ => (Q_trig hB hM i).integrable),
    integral_finsetSum _ fun i _ => (Q_trig hB hM i).integrable, sub_pos]
  refine lt_of_lt_of_le ?_ (integral_T_sq hD hG)
  refine (Finset.sum_le_sum fun i _ => integral_Q_le hB hM hr i).trans_lt ?_
  rw [← Finset.sum_mul]
  refine (mul_lt_mul_of_pos_right hc (by positivity)).trans_le (le_of_eq ?_)
  field_simp

/-- **Proposition 5.3**, first form: `P = T² - ∑ᵢ W_M(xᵢ) Rᵢ / ϖᵢ` is a test for the radii `r` of
degree at most `2B + M - 3`. -/
theorem test_isTest (hD : 1 ≤ D) (hB : 1 ≤ B) (hM : 1 ≤ M) (hG : 0 < Gam m D B)
    (hr : ∀ i, 0 < slabMinR M (r i))
    (hc : ∑ i, slabCR D B (r i) ^ 2 / (M * slabMinR M (r i)) < Omega D * (Gam m D B : ℝ) ^ 2) :
    IsTrigPoly (cost B M) (test D B M r) ∧ IsTest r (test D B M r) := by
  refine ⟨IsTrigPoly.sub (T_trig.sq.mono (by rw [cost]; omega))
    (IsTrigPoly.sum _ fun i _ => Q_trig hB hM i), integral_test_pos hD hB hM hG hr hc, ?_⟩
  rintro x ⟨i, hi⟩
  have h₁ := T_sq_le_Q hD hB hM hr hi
  have h₂ := Finset.single_le_sum (fun j _ => Q_nonneg (D := D) (B := B) hr j x)
    (Finset.mem_univ i)
  rw [test]; linarith

/-- **Proposition 5.3**: after division by `∫ T²`, the polynomial `P` is a square-minus-majorant
test for the radii `r` of cost at most `2B + M - 3`. -/
theorem isSqm (hD : 1 ≤ D) (hB : 1 ≤ B) (hM : 1 ≤ M) (hG : 0 < Gam m D B)
    (hr : ∀ i, 0 < slabMinR M (r i))
    (hc : ∑ i, slabCR D B (r i) ^ 2 / (M * slabMinR M (r i)) < Omega D * (Gam m D B : ℝ) ^ 2) :
    IsSqm (cost B M) r
      (fun x => (((√(∫ y, (T D B : UnitAddTorus (Fin m) → ℝ) y ^ 2 ∂haar m))⁻¹ * T D B x : ℝ) : ℂ))
      fun i x => (∫ y, (T D B : UnitAddTorus (Fin m) → ℝ) y ^ 2 ∂haar m)⁻¹ * Q D B M r i x := by
  have hG' : (0 : ℝ) < Gam m D B := by exact_mod_cast hG
  have hO : (0 : ℝ) < Omega D := by exact_mod_cast Omega_pos D
  have hI : 0 < ∫ y, (T D B : UnitAddTorus (Fin m) → ℝ) y ^ 2 ∂haar m :=
    lt_of_lt_of_le (by positivity) (integral_T_sq hD hG)
  have hP := integral_test_pos hD hB hM hG hr hc
  set I := ∫ y, (T D B : UnitAddTorus (Fin m) → ℝ) y ^ 2 ∂haar m
  have hA (x : UnitAddTorus (Fin m)) : ‖(((√I)⁻¹ * T D B x : ℝ) : ℂ)‖ ^ 2 = I⁻¹ * T D B x ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, inv_pow, Real.sq_sqrt hI.le]
  constructor
  · simp only [hA]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hI.ne'
  · exact ⟨B - 1, by rw [cost]; omega, T_trig.const_mul _⟩
  · exact fun i => (Q_trig hB hM i).const_mul _
  · exact fun i x => mul_nonneg (inv_nonneg.mpr hI.le) (Q_nonneg hr i x)
  · intro i x hx
    rw [hA]
    exact mul_le_mul_of_nonneg_left (T_sq_le_Q hD hB hM hr hx) (inv_nonneg.mpr hI.le)
  · simp only [hA, ← Finset.mul_sum, ← mul_sub]
    rw [integral_const_mul]
    exact mul_pos (inv_pos.mpr hI) hP

theorem B_pos (hD : 1 ≤ D) (hG : 0 < Gam m D B) : 1 ≤ B := by
  by_contra h
  have hB : B = 0 := by omega
  have h₁ := H_pos hD
  have h₂ := Omega_pos D
  rw [Gam, hB, Nat.cast_zero, zero_sub] at hG
  have : (0 : ℚ) ≤ m / (2 * H D * Omega D) := by positivity
  linarith

/-- Proposition 5.3 as a bound on the least cost, for equal rational radii and the hypotheses
`Taper.Admissible` that are checked in exact arithmetic. -/
theorem sqm_le_cost {r : ℚ} (hD : 1 ≤ D) (hM : 1 ≤ M) (h : Admissible m D B M r) :
    sqm m (fun _ => (r : ℝ)) ≤ cost B M := by
  obtain ⟨hG, hm, hc⟩ := h
  have e₁ : slabCR D B (r : ℝ) = (slabC D B r : ℝ) := by rw [slabCR, slabC]; push_cast; rfl
  have e₂ : slabMinR M (r : ℝ) = (slabMin M r : ℝ) := by rw [slabMinR, slabMin]; push_cast; rfl
  refine sqm_le_iff.mpr ⟨_, _, isSqm hD (B_pos hD hG) hM hG
    (fun _ => by rw [e₂]; exact_mod_cast hm) ?_⟩
  simp only [e₁, e₂]
  exact_mod_cast hc

/-- Theorem 1.3 (iii): a square-minus-majorant test of cost at most `111` for `m = 226` and
`r = 1/227`. -/
theorem sqm_226_le_111 : sqm 226 (1 / 227) ≤ 111 := by
  have h := sqm_le_cost (by norm_num) (by norm_num) admissible_226
  have e : (fun _ : Fin 226 => (((1 / 227 : ℚ)) : ℝ)) = 1 / 227 := by
    ext i; simp
  rw [e, cost_226.1] at h
  exact h

end Prop53

end Taper

/-- Section 5.2: `d*(226, 1/227) ≤ 111`, where `1/227` is the constant vector of radii. -/
theorem dStar_226_le_111 : dStar 226 (1 / 227) ≤ 111 :=
  (dStar_le_sqm _ _).trans Taper.sqm_226_le_111

end Paper1
