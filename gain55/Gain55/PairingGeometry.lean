module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Lemma 1 of §3, the pairing of inside and outside points. The inequalities (4) are
interval_pairing, interval_pairing_slower and interval_pairing_later. N is the real
scale of the paper and d = 1/(2N). Profiles are continuous, nondecreasing and extended
by their endpoint values. The proof uses any a with F(a) = αb in place of F⁻¹(αb).

The error terms are exact measures. Their bound (4a), the summed identities (1) and
the kernel estimates for particular profiles are not proved here.
-/

open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace LonelyRunner.Gain55

/-! ### One pair of lifted intervals -/

/-- The inside point at parameter b, in units of 1/(2L) from the primary center. -/
def pairingInside (r x b : ℝ) : ℝ := x * (1 - r*b)

/-- The outside point at displacement a = F⁻¹(αb), in the same units. -/
def pairingOutside (x a : ℝ) : ℝ := x * (1 + a)

/-- A partner covering the outside point and missing the inside point lies to the right. -/
theorem pairing_partner_right {y z p q : ℝ} (hpq : p ≤ q)
    (hq : q ∈ Icc (z-y) (z+y)) (hp : p ∉ Icc (z-y) (z+y)) : p < z-y := by
  by_contra! h
  exact hp ⟨h, hpq.trans hq.2⟩

theorem pairing_inside_le_outside {r x a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ r*b) :
    pairingInside r x b ≤ pairingOutside x a :=
  mul_le_mul_of_nonneg_left (by linarith) hx.le

/-- The two displayed conditions in the proof of Lemma 1, as an equivalence. -/
theorem pairing_rightward_iff {r x y z a b : ℝ} (hx : 0 < x) (hr : 0 < r)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (pairingOutside x a ∈ Icc (z-y) (z+y) ∧ pairingInside r x b ∉ Icc (z-y) (z+y)) ↔
      (x+y-z)/(r*x) < b ∧ (z-y-x)/x ≤ a ∧ a ≤ (z+y-x)/x := by
  have h₁ : (x+y-z)/(r*x) < b ↔ pairingInside r x b < z-y := by
    rw [div_lt_iff₀ (mul_pos hr hx), pairingInside]
    constructor <;> intro h <;> linarith
  have h₂ : ((z-y-x)/x ≤ a ∧ a ≤ (z+y-x)/x) ↔ pairingOutside x a ∈ Icc (z-y) (z+y) := by
    rw [div_le_iff₀ hx, le_div_iff₀ hx, pairingOutside, mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  rw [h₁, h₂, and_comm]
  refine and_congr_left fun h => ⟨fun h' => ?_, fun h' h'' => absurd h''.1 (not_le.mpr h')⟩
  exact pairing_partner_right (pairing_inside_le_outside hx ha (mul_nonneg hr.le hb)) h h'

/-- The sum of the two lower bounds on the center. -/
theorem pairing_center_lower {r x y z a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a) (hb : 0 ≤ r*b)
    (hq : pairingOutside x a ∈ Icc (z-y) (z+y))
    (hp : pairingInside r x b ∉ Icc (z-y) (z+y)) : x*(2+a-r*b) < 2*z := by
  have h := pairing_partner_right (pairing_inside_le_outside hx ha hb) hq hp
  have h' := hq.2
  unfold pairingInside at h
  unfold pairingOutside at h'
  linarith

/-- Strict positivity of the displacement, for both r = 1 and r = 2. -/
theorem pairing_displacement_pos {r x y z a b : ℝ} (hx : 0 < x) (ha : 0 ≤ a)
    (hb : 0 ≤ r*b) (hb' : r*b ≤ 2)
    (hq : pairingOutside x a ∈ Icc (z-y) (z+y))
    (hp : pairingInside r x b ∉ Icc (z-y) (z+y)) : 0 < z := by
  have h := pairing_center_lower hx ha hb hq hp
  have : 0 ≤ x*(2+a-r*b) := mul_nonneg hx.le (by linarith)
  linarith

/-- In the second test a faster partner, y < x, needs only the outside point. -/
theorem pairing_displacement_pos_faster {x y z a : ℝ} (hx : 0 < x) (hxy : y < x) (ha : 0 ≤ a)
    (hq : pairingOutside x a ∈ Icc (z-y) (z+y)) : 0 < z := by
  have h := hq.2
  unfold pairingOutside at h
  linarith [mul_nonneg hx.le ha]

/-- For the lattice displacement z = 2j this is the assertion j ≥ 1. -/
theorem pairing_index_pos {j : ℤ} {z : ℝ} (hz : z = 2*(j:ℝ)) (h : 0 < z) : 1 ≤ j := by
  have : (0:ℝ) < j := by linarith
  exact_mod_cast this

/-! ### Profiles and the length of the allowed parameter set -/

/-- The profile properties used here. Piecewise linearity is not needed. -/
structure PairingProfile (F : ℝ → ℝ) (α : ℝ) : Prop where
  mono : Monotone F
  cont : Continuous F
  left : ∀ t ≤ 0, F t = 0
  right : ∀ t, 2 ≤ t → F t = α
  pos : 0 < α

/-- Any selection a = q b of F⁻¹(αb), with no choice made on the flat pieces. -/
structure PairingInverse (F q : ℝ → ℝ) (α : ℝ) : Prop where
  maps : ∀ b ∈ Icc (0:ℝ) 1, q b ∈ Icc (0:ℝ) 2
  eq : ∀ b ∈ Icc (0:ℝ) 1, F (q b) = α*b

/-- The generalized inverse of F at αb. -/
def pairingInv (F : ℝ → ℝ) (α b : ℝ) : ℝ := sInf {t | t ∈ Icc (0:ℝ) 2 ∧ α*b ≤ F t}

variable {F q : ℝ → ℝ} {α r x y z : ℝ}

theorem PairingProfile.range (hF : PairingProfile F α) (t : ℝ) : 0 ≤ F t ∧ F t ≤ α :=
  ⟨(hF.left _ (min_le_right t 0)).symm.le.trans (hF.mono (min_le_left t 0)),
    (hF.mono (le_max_left t 2)).trans (hF.right _ (le_max_right t 2)).le⟩

theorem PairingProfile.inverse (hF : PairingProfile F α) :
    PairingInverse F (pairingInv F α) α := by
  have key (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :
      pairingInv F α b ∈ {t | t ∈ Icc (0:ℝ) 2 ∧ α*b ≤ F t} := by
    apply IsClosed.csInf_mem
    · exact isClosed_Icc.inter (isClosed_le continuous_const hF.cont)
    · exact ⟨2, ⟨by norm_num, le_rfl⟩, by
        rw [hF.right 2 le_rfl]
        exact mul_le_of_le_one_right hF.pos.le hb.2⟩
    · exact ⟨0, fun t ht => ht.1.1⟩
  refine ⟨fun b hb => (key b hb).1, fun b hb => le_antisymm ?_ (key b hb).2⟩
  have hi : α*b ∈ Icc (F 0) (F 2) := by
    rw [hF.left 0 le_rfl, hF.right 2 le_rfl]
    exact ⟨mul_nonneg hF.pos.le hb.1, mul_le_of_le_one_right hF.pos.le hb.2⟩
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2) hF.cont.continuousOn hi
  rw [← he]
  exact hF.mono (csInf_le ⟨0, fun t ht => ht.1.1⟩ ⟨ht, he.ge⟩)

/-- The allowed b form an interval up to its endpoints. No measurability of q is assumed. -/
theorem pairing_length (hF : PairingProfile F α) (hq : PairingInverse F q α)
    (c lo hi : ℝ) :
    volume {b ∈ Icc (0:ℝ) 1 | c < b ∧ lo ≤ q b ∧ q b ≤ hi} =
      ENNReal.ofReal ((F hi - max (F lo) (α*c))/α) := by
  have hα := hF.pos
  have e : (F hi - max (F lo) (α*c))/α = F hi/α - max (F lo/α) c := by
    rw [sub_div, ← max_div_div_right hα.le, mul_div_cancel_left₀ _ hα.ne']
  rw [e]
  apply le_antisymm
  · rw [← Real.volume_Icc]
    refine measure_mono fun b hb => ?_
    obtain ⟨hb,h₁,h₂,h₃⟩ := hb
    have h₂' := hF.mono h₂
    have h₃' := hF.mono h₃
    rw [hq.eq b hb] at h₂' h₃'
    exact ⟨max_le ((div_le_iff₀ hα).mpr (by linarith)) h₁.le,
      (le_div_iff₀ hα).mpr (by linarith)⟩
  · rw [← Real.volume_Ioo]
    refine measure_mono fun b hb => ?_
    obtain ⟨h₁,h₂⟩ := hb
    obtain ⟨h₀,h₁⟩ := max_lt_iff.mp h₁
    rw [div_lt_iff₀ hα] at h₀
    rw [lt_div_iff₀ hα] at h₂
    have hb : b ∈ Icc (0:ℝ) 1 := by
      constructor
      · by_contra! h
        linarith [(hF.range lo).1, mul_neg_of_neg_of_pos h hα]
      · by_contra! h
        linarith [(hF.range hi).2, lt_mul_of_one_lt_left hα h]
    refine ⟨hb,h₁,?_,?_⟩
    · by_contra! h
      have := hF.mono h.le
      rw [hq.eq b hb] at this
      linarith
    · by_contra! h
      have := hF.mono h.le
      rw [hq.eq b hb] at this
      linarith

/-- H_{F,r} from (3). -/
def pairingH (F : ℝ → ℝ) (α r x y z : ℝ) : ℝ :=
  x * max 0 (F ((z+y-x)/x) - max (F ((z-y-x)/x)) (α*(x+y-z)/(r*x)))

/-- The version omitting the linear term. -/
def pairingHPlus (F : ℝ → ℝ) (x y z : ℝ) : ℝ :=
  x * max 0 (F ((z+y-x)/x) - F ((z-y-x)/x))

/-- The allowed parameters when the inside point must miss the partner. -/
def pairingAllowed (q : ℝ → ℝ) (r x y z : ℝ) : Set ℝ :=
  {b ∈ Icc (0:ℝ) 1 | pairingOutside x (q b) ∈ Icc (z-y) (z+y) ∧
    pairingInside r x b ∉ Icc (z-y) (z+y)}

/-- The allowed parameters when the inside condition is discarded. -/
def pairingAllowedPlus (q : ℝ → ℝ) (x y z : ℝ) : Set ℝ :=
  {b ∈ Icc (0:ℝ) 1 | pairingOutside x (q b) ∈ Icc (z-y) (z+y)}

theorem pairing_volume (hF : PairingProfile F α) (hq : PairingInverse F q α)
    (hx : 0 < x) (hr : 0 < r) :
    volume (pairingAllowed q r x y z) = ENNReal.ofReal (pairingH F α r x y z/(α*x)) := by
  have hs : pairingAllowed q r x y z = {b ∈ Icc (0:ℝ) 1 |
      (x+y-z)/(r*x) < b ∧ (z-y-x)/x ≤ q b ∧ q b ≤ (z+y-x)/x} := by
    ext b
    exact and_congr_right fun hb => pairing_rightward_iff hx hr (hq.maps b hb).1 hb.1
  rw [hs, pairing_length hF hq, pairingH, mul_comm α x, mul_div_mul_left _ _ hx.ne',
    ← mul_div_assoc, ENNReal.ofReal_div_of_pos hF.pos, ENNReal.ofReal_div_of_pos hF.pos]
  simp [ENNReal.ofReal_max]

theorem pairing_volume_plus (hF : PairingProfile F α) (hq : PairingInverse F q α)
    (hx : 0 < x) :
    volume (pairingAllowedPlus q x y z) = ENNReal.ofReal (pairingHPlus F x y z/(α*x)) := by
  have hs : pairingAllowedPlus q x y z = {b ∈ Icc (0:ℝ) 1 |
      (-1:ℝ) < b ∧ (z-y-x)/x ≤ q b ∧ q b ≤ (z+y-x)/x} := by
    ext b
    refine and_congr_right fun hb => ?_
    rw [and_iff_right (by linarith [hb.1] : (-1:ℝ) < b), div_le_iff₀ hx, le_div_iff₀ hx,
      pairingOutside, mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  rw [hs, pairing_length hF hq, pairingHPlus, mul_comm α x, mul_div_mul_left _ _ hx.ne',
    max_eq_left (by linarith [(hF.range ((z-y-x)/x)).1, hF.pos] : α*(-1) ≤ F ((z-y-x)/x)),
    ENNReal.ofReal_div_of_pos hF.pos, ENNReal.ofReal_div_of_pos hF.pos]
  simp [ENNReal.ofReal_max]

/-- The length allowed for b, multiplied by α, is H/x. -/
theorem pairing_length_formula (hF : PairingProfile F α) (hq : PairingInverse F q α)
    (hx : 0 < x) (hr : 0 < r) :
    α * volume.real (pairingAllowed q r x y z) = pairingH F α r x y z/x := by
  have h : 0 ≤ pairingH F α r x y z := mul_nonneg hx.le (le_max_left _ _)
  rw [measureReal_def, pairing_volume hF hq hx hr,
    ENNReal.toReal_ofReal (div_nonneg h (mul_pos hF.pos hx).le)]
  have := hF.pos
  field_simp

/-! ### Counting the representations of a displacement -/

/-- j = m(v/g) - i(w/g), for the primary center i/v and the partner center m/w. -/
def pairingIndex (v w : ℕ) (i m : ℤ) : ℤ :=
  m*((v/v.gcd w : ℕ):ℤ) - i*((w/v.gcd w : ℕ):ℤ)

private theorem pairing_residues {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) (g : ℕ) (j : ℤ) :
    ((Finset.range (a*g)).filter fun i : ℕ => (a:ℤ) ∣ j + i*b).card = g := by
  obtain ⟨s,t,hst⟩ := Nat.isCoprime_iff_coprime.mpr hab
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨c,hc⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-(j*t)) ha')
  have key (i : ℕ) : (a:ℤ) ∣ j + i*b ↔ i ≡ c [MOD a] := by
    have h₁ : (a:ℤ) ∣ (c:ℤ) + j*t := by
      refine ⟨-(-(j*t)/a), ?_⟩
      linarith [Int.emod_add_mul_ediv (-(j*t)) a]
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd]
    constructor <;> rintro ⟨k,hk⟩ <;> obtain ⟨l,hl⟩ := h₁
    · refine ⟨t*k + i*s - l, ?_⟩
      linear_combination t*hk - hl - (i:ℤ)*hst
    · refine ⟨b*k + b*l + j*s, ?_⟩
      linear_combination (b:ℤ)*hk + (b:ℤ)*hl - j*hst
  simp_rw [key]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ ha]
  simp [Nat.mul_div_cancel_left _ ha]

private theorem pairing_reduced {v : ℕ} (hv : 0 < v) (w : ℕ) :
    0 < v/v.gcd w ∧ (v/v.gcd w).Coprime (w/v.gcd w) ∧ v/v.gcd w * v.gcd w = v :=
  have hg := Nat.gcd_pos_of_pos_left w hv
  ⟨Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left _ _)) hg,
    Nat.coprime_div_gcd_div_gcd hg, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)⟩

/-- Each j has exactly g representations with 0 ≤ i < v. -/
theorem pairing_representations {v : ℕ} (hv : 0 < v) (w : ℕ) (j : ℤ) :
    {p : ℕ × ℤ | p.1 < v ∧ pairingIndex v w p.1 p.2 = j}.ncard = v.gcd w := by
  obtain ⟨ha,hab,hv'⟩ := pairing_reduced hv w
  have h := pairing_residues ha hab (v.gcd w) j
  rw [hv'] at h
  rw [← h, ← Set.ncard_coe_finset]
  apply Set.ncard_congr (fun p _ => p.1)
  · rintro ⟨i,m⟩ ⟨hi,hj⟩
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
    exact ⟨hi, m, by rw [← hj, pairingIndex]; ring⟩
  · rintro ⟨i,m⟩ ⟨i',m'⟩ ⟨_,h⟩ ⟨_,h'⟩ (rfl : i = i')
    have := h.trans h'.symm
    simp only [pairingIndex, sub_left_inj] at this
    rw [mul_right_cancel₀ (by exact_mod_cast ha.ne') this]
  · intro i hi
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hi
    obtain ⟨hi,m,hm⟩ := hi
    exact ⟨(i,m), ⟨hi, by rw [pairingIndex]; linarith⟩, rfl⟩

private theorem pairing_tsum {v : ℕ} (hv : 0 < v) (w : ℕ) (f : ℤ → ℝ≥0∞) :
    ∑ i ∈ Finset.range v, ∑' m : ℤ, f (pairingIndex v w i m) = v.gcd w * ∑' j, f j := by
  classical
  obtain ⟨ha,hab,hv'⟩ := pairing_reduced hv w
  have h (i : ℕ) : ∑' m : ℤ, f (pairingIndex v w i m) =
      ∑' j : ℤ, if ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ) then f j else 0 := by
    have hinj : Function.Injective (pairingIndex v w i) := fun m m' h => by
      simp only [pairingIndex, sub_left_inj] at h
      exact mul_right_cancel₀ (by exact_mod_cast ha.ne') h
    refine Eq.trans (tsum_congr fun m => ?_) (hinj.tsum_eq ?_)
    · exact (ite_eq_left ⟨m, by rw [pairingIndex]; ring⟩).symm
    · intro j hj
      obtain ⟨m,hm⟩ : ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ) := by
        by_contra hn
        exact hj (ite_eq_right hn)
      exact ⟨m, by rw [pairingIndex]; linarith⟩
  simp_rw [h]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun j => ?_
  have hc := pairing_residues ha hab (v.gcd w) j
  rw [hv'] at hc
  rw [← Finset.sum_filter, Finset.sum_const, hc, nsmul_eq_mul]

/-! ### Physical coordinates -/

/-- The scaled coordinates x = w/(Ng), y = v/(Ng). -/
def pairingX (N : ℝ) (v w : ℕ) : ℝ := w/(N*v.gcd w)
def pairingY (N : ℝ) (v w : ℕ) : ℝ := v/(N*v.gcd w)

/-- The lifted interval of speed w with center m/w and radius d/w contains t, for d = 1/(2N). -/
def PairingHit (N : ℝ) (w : ℕ) (m : ℤ) (t : ℝ) : Prop := |w*t - m| ≤ 1/(2*N)

/-- The point i/v + s d/v. It does not depend on the partner. -/
def pairingPoint (N : ℝ) (v : ℕ) (i : ℤ) (s : ℝ) : ℝ := (i + s/(2*N))/v

theorem pairing_xy_pos {N : ℝ} {v w : ℕ} (hN : 0 < N) (hv : 0 < v) (hw : 0 < w) :
    0 < pairingX N v w ∧ 0 < pairingY N v w := by
  have hg := Nat.gcd_pos_of_pos_left w hv
  unfold pairingX pairingY
  constructor <;> positivity

/-- A speed hits at t exactly when ‖wt‖ ≤ d. -/
theorem pairing_hit_iff_round {N : ℝ} {w : ℕ} {t : ℝ} :
    (∃ m, PairingHit N w m t) ↔ |(w:ℝ)*t - round ((w:ℝ)*t)| ≤ 1/(2*N) :=
  ⟨fun ⟨m,hm⟩ => (round_le _ m).trans hm, fun h => ⟨_,h⟩⟩

/-- In units of 1/(2L) the partner interval has center 2j and radius y. -/
theorem pairing_hit_iff {N s : ℝ} {v w : ℕ} {i m : ℤ} (hN : 0 < N) (hv : 0 < v) :
    PairingHit N w m (pairingPoint N v i s) ↔
      pairingX N v w*s ∈ Icc (2*(pairingIndex v w i m:ℝ) - pairingY N v w)
        (2*(pairingIndex v w i m:ℝ) + pairingY N v w) := by
  have hg : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have e : pairingX N v w*s - 2*(pairingIndex v w i m:ℝ) =
      (w*pairingPoint N v i s - m) * (2*v/v.gcd w) := by
    simp only [pairingIndex, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Nat.cast_div (Nat.gcd_dvd_left v w) hg.ne', Nat.cast_div (Nat.gcd_dvd_right v w) hg.ne',
      pairingX, pairingPoint]
    field_simp
    ring
  have hc : (0:ℝ) < 2*v/v.gcd w := by positivity
  have h₂ : pairingY N v w = 1/(2*N) * (2*v/v.gcd w) := by unfold pairingY; field_simp
  have h₃ : pairingX N v w*s ∈ Icc (2*(pairingIndex v w i m:ℝ) - pairingY N v w)
      (2*(pairingIndex v w i m:ℝ) + pairingY N v w) ↔
      |pairingX N v w*s - 2*(pairingIndex v w i m:ℝ)| ≤ pairingY N v w := by
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  rw [h₃, e, h₂, abs_mul, abs_of_pos hc, mul_le_mul_iff_left₀ hc, PairingHit]

/-! ### The kernel R and the total over one partner -/

theorem pairingH_nonneg (hx : 0 < x) : 0 ≤ pairingH F α r x y z :=
  mul_nonneg hx.le (le_max_left _ _)

theorem pairingHPlus_nonneg (hx : 0 < x) : 0 ≤ pairingHPlus F x y z :=
  mul_nonneg hx.le (le_max_left _ _)

/-- H vanishes at every nonpositive displacement. -/
theorem pairingH_of_nonpos (hF : PairingProfile F α) (hx : 0 < x) (hy : 0 < y)
    (hr : 0 < r) (hr' : r ≤ 2) (hz : z ≤ 0) : pairingH F α r x y z = 0 := by
  rw [pairingH, max_eq_left, mul_zero]
  refine sub_nonpos.mpr (le_max_of_le_right ?_)
  rw [le_div_iff₀ (mul_pos hr hx)]
  rcases le_or_gt ((z+y-x)/x) 0 with h|h
  · rw [hF.left _ h, zero_mul]
    exact mul_nonneg hF.pos.le (by linarith)
  · have h' : 0 < z+y-x := (div_pos_iff_of_pos_right hx).mp h
    exact mul_le_mul (hF.range _).2 (by nlinarith) (mul_pos hr hx).le hF.pos.le

theorem pairingHPlus_of_nonpos (hF : PairingProfile F α) (hx : 0 < x) (hxy : y < x)
    (hz : z ≤ 0) : pairingHPlus F x y z = 0 := by
  rw [pairingHPlus, hF.left ((z+y-x)/x) (div_nonpos_of_nonpos_of_nonneg (by linarith) hx.le),
    max_eq_left (by linarith [(hF.range ((z-y-x)/x)).1]), mul_zero]

theorem pairingH_of_large (hF : PairingProfile F α) (hx : 0 < x) (hz : 3*x+y ≤ z) :
    pairingH F α r x y z = 0 := by
  rw [pairingH, hF.right ((z-y-x)/x) ((le_div_iff₀ hx).mpr (by linarith)), max_eq_left, mul_zero]
  linarith [(hF.range ((z+y-x)/x)).2, le_max_left α (α*(x+y-z)/(r*x))]

theorem pairingHPlus_of_large (hF : PairingProfile F α) (hx : 0 < x) (hz : 3*x+y ≤ z) :
    pairingHPlus F x y z = 0 := by
  rw [pairingHPlus, hF.right ((z-y-x)/x) ((le_div_iff₀ hx).mpr (by linarith)),
    max_eq_left, mul_zero]
  linarith [(hF.range ((z+y-x)/x)).2]

/-- R_{F,r} from (3). The index k = j-1 runs over the natural numbers. -/
def pairingR (F : ℝ → ℝ) (α r x y : ℝ) : ℝ :=
  (∑' k : ℕ, pairingH F α r x y (2*((k:ℝ)+1)))/(x*y)

/-- R_F^+ from (3). -/
def pairingRPlus (F : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (∑' k : ℕ, pairingHPlus F x y (2*((k:ℝ)+1)))/(x*y)

private theorem pairing_zero_tail {h : ℝ → ℝ} {B : ℝ} (hB : ∀ z, B ≤ z → h z = 0)
    {M : ℕ} (hM : B ≤ 2*((M:ℝ)+1)) (k : ℕ) (hk : k ∉ Finset.range M) :
    h (2*((k:ℝ)+1)) = 0 := by
  have : (M:ℝ) ≤ k := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hk)
  exact hB _ (by linarith)

/-- The series in R is a finite sum. -/
theorem pairingR_eq_sum (hF : PairingProfile F α) (hx : 0 < x) {M : ℕ}
    (hM : 3*x+y ≤ 2*((M:ℝ)+1)) :
    pairingR F α r x y =
      (∑ k ∈ Finset.range M, pairingH F α r x y (2*((k:ℝ)+1)))/(x*y) := by
  rw [pairingR, tsum_eq_sum (pairing_zero_tail (fun _ => pairingH_of_large hF hx) hM)]

theorem pairingRPlus_eq_sum (hF : PairingProfile F α) (hx : 0 < x) {M : ℕ}
    (hM : 3*x+y ≤ 2*((M:ℝ)+1)) :
    pairingRPlus F x y =
      (∑ k ∈ Finset.range M, pairingHPlus F x y (2*((k:ℝ)+1)))/(x*y) := by
  rw [pairingRPlus, tsum_eq_sum (pairing_zero_tail (fun _ => pairingHPlus_of_large hF hx) hM)]

/-- Either side of the primary center. The test on the left half replaces j by -j. -/
private theorem pairing_line {h : ℝ → ℝ} {B : ℝ} {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (h0 : ∀ z, 0 ≤ h z) (hn : ∀ z ≤ 0, h z = 0) (hB : ∀ z, B ≤ z → h z = 0) :
    ∑' j : ℤ, ENNReal.ofReal (h (2*((σ*j:ℤ):ℝ))) =
      ENNReal.ofReal (∑' k : ℕ, h (2*((k:ℝ)+1))) := by
  obtain ⟨M,hM⟩ := exists_nat_ge B
  have hs : Summable fun k : ℕ => h (2*((k:ℝ)+1)) :=
    summable_of_ne_finset_zero (pairing_zero_tail hB (M := M)
      (by linarith [Nat.cast_nonneg (α := ℝ) M]))
  have h₁ : ∑' j : ℤ, ENNReal.ofReal (h (2*((σ*j:ℤ):ℝ))) =
      ∑' j : ℤ, ENNReal.ofReal (h (2*(j:ℝ))) := by
    rcases hσ with rfl|rfl
    · simp
    · rw [← (Equiv.neg ℤ).tsum_eq]
      simp
  rw [h₁, ENNReal.ofReal_tsum_of_nonneg (fun _ => h0 _) hs]
  have hinj : Function.Injective fun k : ℕ => (k:ℤ)+1 := fun k k' hk => by simpa using hk
  refine (Eq.trans (tsum_congr fun k => ?_) (hinj.tsum_eq ?_)).symm
  · simp
  · intro j hj
    have : 0 < j := by
      by_contra! hj'
      refine hj ?_
      have : (j:ℝ) ≤ 0 := by exact_mod_cast hj'
      simp only [hn _ (by linarith : 2*(j:ℝ) ≤ 0), ENNReal.ofReal_zero]
    exact ⟨(j-1).toNat, by simp only; omega⟩

variable {N : ℝ} {v w : ℕ} {V : Finset ℕ} {σ : ℤ}

private theorem pairing_hit_side (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (hv : 0 < v)
    (i m : ℤ) (s : ℝ) :
    PairingHit N w m (pairingPoint N v i (σ*s)) ↔
      pairingX N v w*s ∈ Icc (2*((σ*pairingIndex v w i m:ℤ):ℝ) - pairingY N v w)
        (2*((σ*pairingIndex v w i m:ℤ):ℝ) + pairingY N v w) := by
  rw [pairing_hit_iff hN hv]
  rcases hσ with rfl|rfl
  · simp
  · push_cast
    simp only [mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

private theorem pairing_total {h : ℝ → ℝ} {B : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hN : 0 < N) (hv : 0 < v) (hw : 0 < w) (hα : 0 < α)
    (h0 : ∀ z, 0 ≤ h z) (hn : ∀ z ≤ 0, h z = 0) (hB : ∀ z, B ≤ z → h z = 0) :
    ∑ i ∈ Finset.range v, ∑' m : ℤ, ENNReal.ofReal
        (h (2*((σ*pairingIndex v w i m:ℤ):ℝ))/(α*pairingX N v w)) =
      ENNReal.ofReal (v/(N*α) *
        ((∑' k : ℕ, h (2*((k:ℝ)+1)))/(pairingX N v w*pairingY N v w))) := by
  obtain ⟨hx,hy⟩ := pairing_xy_pos hN hv hw
  have hg : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hc := (mul_pos hα hx).le
  rw [pairing_tsum hv w fun j => ENNReal.ofReal (h (2*((σ*j:ℤ):ℝ))/(α*pairingX N v w)),
    pairing_line (h := fun z => h z/(α*pairingX N v w)) (B := B) hσ
      (fun z => div_nonneg (h0 z) hc) (fun z hz => by rw [hn z hz, zero_div])
      (fun z hz => by rw [hB z hz, zero_div]),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hg.le, tsum_div_const]
  congr 1
  have : pairingY N v w = v/(N*v.gcd w) := rfl
  rw [this]
  field_simp

/-- The physical parameters in one primary interval for one lifted partner interval. -/
def pairingPartner (N : ℝ) (q : ℝ → ℝ) (r : ℝ) (σ : ℤ) (v w : ℕ) (i m : ℤ) : Set ℝ :=
  {b ∈ Icc (0:ℝ) 1 | PairingHit N w m (pairingPoint N v i (σ*(1+q b))) ∧
    ¬ PairingHit N w m (pairingPoint N v i (σ*(1-r*b)))}

/-- The same set when the inside condition is discarded. -/
def pairingPartnerPlus (N : ℝ) (q : ℝ → ℝ) (σ : ℤ) (v w : ℕ) (i m : ℤ) : Set ℝ :=
  {b ∈ Icc (0:ℝ) 1 | PairingHit N w m (pairingPoint N v i (σ*(1+q b)))}

/-- Covering the outside point and missing the inside point force j ≥ 1. On the left
half, where σ = -1, the index is reflected. -/
theorem pairing_partner_index_pos {b : ℝ} {i m : ℤ} (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N)
    (hv : 0 < v) (hw : 0 < w) (hq : PairingInverse F q α) (hr : 0 < r) (hr' : r ≤ 2)
    (h : b ∈ pairingPartner N q r σ v w i m) : 1 ≤ σ*pairingIndex v w i m := by
  obtain ⟨hb,h₁,h₂⟩ := h
  rw [pairing_hit_side hσ hN hv] at h₁ h₂
  exact pairing_index_pos rfl (pairing_displacement_pos (pairing_xy_pos hN hv hw).1
    (hq.maps b hb).1 (mul_nonneg hr.le hb.1)
    ((mul_le_of_le_one_right hr.le hb.2).trans hr') h₁ h₂)

/-- Sum over all primary centers and all lifts of one partner. -/
theorem pairing_partner_total (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (hv : 0 < v) (hw : 0 < w)
    (hF : PairingProfile F α) (hq : PairingInverse F q α) (hr : 0 < r) (hr' : r ≤ 2) :
    ∑ i ∈ Finset.range v, ∑' m : ℤ, volume (pairingPartner N q r σ v w i m) =
      ENNReal.ofReal (v/(N*α) * pairingR F α r (pairingX N v w) (pairingY N v w)) := by
  obtain ⟨hx,hy⟩ := pairing_xy_pos hN hv hw
  rw [pairingR, ← pairing_total hσ hN hv hw hF.pos (fun _ => pairingH_nonneg hx)
    (fun _ => pairingH_of_nonpos hF hx hy hr hr') (fun _ => pairingH_of_large hF hx)]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun m => ?_
  rw [← pairing_volume hF hq hx hr]
  congr 1
  ext b
  simp only [pairingPartner, pairingAllowed, pairingOutside, pairingInside, mem_ofPred_eq,
    pairing_hit_side hσ hN hv]

theorem pairing_partner_total_plus (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (hv : 0 < v)
    (hvw : v < w) (hF : PairingProfile F α) (hq : PairingInverse F q α) :
    ∑ i ∈ Finset.range v, ∑' m : ℤ, volume (pairingPartnerPlus N q σ v w i m) =
      ENNReal.ofReal (v/(N*α) * pairingRPlus F (pairingX N v w) (pairingY N v w)) := by
  obtain ⟨hx,hy⟩ := pairing_xy_pos hN hv (hv.trans hvw)
  have hg : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  have hxy : pairingY N v w < pairingX N v w := by
    unfold pairingX pairingY
    gcongr
  rw [pairingRPlus, ← pairing_total hσ hN hv (hv.trans hvw) hF.pos
    (fun _ => pairingHPlus_nonneg hx) (fun _ => pairingHPlus_of_nonpos hF hx hxy)
    (fun _ => pairingHPlus_of_large hF hx)]
  refine Finset.sum_congr rfl fun i _ => tsum_congr fun m => ?_
  rw [← pairing_volume_plus hF hq hx]
  congr 1
  ext b
  simp only [pairingPartnerPlus, pairingAllowedPlus, pairingOutside, mem_ofPred_eq,
    pairing_hit_side hσ hN hv]

/-! ### Measures of paid hits on the circle -/

/-- Hits of v at which the payment condition P holds, over one unit period.
The integer argument of P is the center i/v of the lifted interval. -/
def pairingCharge (N : ℝ) (v : ℕ) (P : ℤ → ℝ → Prop) : ℝ :=
  volume.real {t ∈ Icc (0:ℝ) 1 | ∃ i, PairingHit N v i t ∧ P i t}

/-- Compatibility of a payment condition with a change of lift. -/
structure PairingPeriodic (v : ℕ) (P : ℤ → ℝ → Prop) : Prop where
  meas : ∀ i, MeasurableSet {t | P i t}
  shift : ∀ i t, P (i+v) (t+1) ↔ P i t

private theorem pairing_affine {a : ℝ} (ha : a ≠ 0) (c : ℝ) (A : Set ℝ) :
    volume ((fun s => a*s+c) ⁻¹' A) = ENNReal.ofReal |a⁻¹| * volume A := by
  rw [← measure_preimage_add_right volume c A, ← Real.volume_preimage_mul_left ha]
  rfl

theorem PairingHit.measurableSet (N : ℝ) (w : ℕ) (m : ℤ) :
    MeasurableSet {t | PairingHit N w m t} :=
  (isClosed_le (by fun_prop) continuous_const).measurableSet

theorem PairingHit.shift {N t : ℝ} {w : ℕ} {m : ℤ} :
    PairingHit N w (m+w) (t+1) ↔ PairingHit N w m t := by
  unfold PairingHit
  push_cast
  rw [show (w:ℝ)*(t+1) - (m+w) = w*t - m by ring]

private theorem pairing_hit_near {t : ℝ} {m : ℤ} (hN : 1 < N) (h : PairingHit N w m t) :
    (m:ℝ) - 1/2 < w*t ∧ (w:ℝ)*t < m + 1/2 := by
  have hd : 1/(2*N) < 1/2 := by gcongr; linarith
  have := abs_le.mp h
  constructor <;> linarith

/-- The lifted primary intervals with 0 ≤ i < v tile the hits of v in one period. -/
theorem pairingCharge_eq {P : ℤ → ℝ → Prop} (hN : 1 < N) (hv : 0 < v)
    (hP : PairingPeriodic v P) :
    ENNReal.ofReal (pairingCharge N v P) =
      ∑ i ∈ Finset.range v, volume {t | PairingHit N v i t ∧ P i t} := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  let I (i : ℤ) : Set ℝ := {t | PairingHit N v i t ∧ P i t}
  let E : Set ℝ := {t | ∃ i, PairingHit N v i t ∧ P i t}
  have hI (i) : MeasurableSet (I i) := (PairingHit.measurableSet N v i).inter (hP.meas i)
  have hE : MeasurableSet E := by
    have : E = ⋃ i, I i := by ext t; simp [E, I]
    rw [this]
    exact MeasurableSet.iUnion hI
  have hper : Function.Periodic (fun t => t ∈ E) 1 := fun t => propext <| by
    constructor
    · rintro ⟨i,h,h'⟩
      have e : i = (i-v)+v := by ring
      rw [e] at h h'
      exact ⟨i-v, PairingHit.shift.mp h, (hP.shift _ _).mp h'⟩
    · rintro ⟨i,h,h'⟩
      exact ⟨i+v, PairingHit.shift.mpr h, (hP.shift _ _).mpr h'⟩
  have hfd := (isAddFundamentalDomain_Ioc one_pos (0:ℝ)).measure_set_eq
    (isAddFundamentalDomain_Ioc one_pos (-(1/2)/v:ℝ)) hE
    (fun g => Set.ext fun t => (hper.map_vadd_zmultiples g t).to_iff)
  have hleft : {t ∈ Icc (0:ℝ) 1 | ∃ i, PairingHit N v i t ∧ P i t} = E ∩ Icc 0 1 := by
    ext t; exact and_comm
  have htile : E ∩ Ioc (-(1/2)/v:ℝ) (-(1/2)/v+1) = ⋃ i ∈ Finset.range v, I (i:ℕ) := by
    ext t
    simp only [mem_iUnion, Finset.mem_range, exists_prop]
    have e₁ : -(1/2)/v < t ↔ -(1/2) < v*t := by rw [div_lt_iff₀ hv', mul_comm]
    have e₂ : t ≤ -(1/2)/v+1 ↔ v*t ≤ -(1/2)+v := by
      rw [← mul_le_mul_iff_right₀ hv', mul_add, mul_div_cancel₀ _ hv'.ne', mul_one]
    rw [mem_inter_iff, mem_Ioc, e₁, e₂]
    constructor
    · rintro ⟨⟨i,h,h'⟩,h₁,h₂⟩
      obtain ⟨hl,hu⟩ := pairing_hit_near hN h
      have hi : (-1:ℝ) < i := by linarith
      have hi' : (i:ℝ) < v := by linarith
      norm_cast at hi hi'
      obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      exact ⟨k, by exact_mod_cast hi', h, h'⟩
    · rintro ⟨i,hi,h,h'⟩
      obtain ⟨hl,hu⟩ := pairing_hit_near hN h
      have hi' : (i:ℝ) + 1 ≤ v := by exact_mod_cast hi
      have hi₀ : (0:ℝ) ≤ i := Nat.cast_nonneg i
      push_cast at hl hu
      exact ⟨⟨i,h,h'⟩, by linarith, by linarith⟩
  rw [pairingCharge, ofReal_measureReal (by
      exact measure_ne_top_of_subset (s := Icc (0 : ℝ) 1) (fun _ h => h.1) measure_Icc_lt_top.ne), hleft]
  have hends : volume (E ∩ Icc (0:ℝ) 1) = volume (E ∩ Ioc (0:ℝ) 1) :=
    measure_congr (ae_eq_set_inter .rfl Ioc_ae_eq_Icc.symm)
  rw [zero_add] at hfd
  rw [hends, hfd, htile]
  refine measure_biUnion_finset (f := fun i : ℕ => I i) ?_ fun i _ => hI i
  intro i _ j _ hij
  refine Set.disjoint_left.mpr fun t hi hj => hij ?_
  obtain ⟨h₁,h₂⟩ := pairing_hit_near hN hi.1
  obtain ⟨h₃,h₄⟩ := pairing_hit_near hN hj.1
  have h₅ : ((i:ℤ):ℝ) < (j:ℤ) + 1 := by linarith
  have h₆ : ((j:ℤ):ℝ) < (i:ℤ) + 1 := by linarith
  norm_cast at h₅ h₆
  omega

private theorem pairing_point_self (hN : 0 < N) (hv : 0 < v) (i : ℤ) (s : ℝ) :
    PairingHit N v i (pairingPoint N v i s) ↔ s ∈ Icc (-1:ℝ) 1 := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  rw [PairingHit, pairingPoint, mul_div_cancel₀ _ hv'.ne', add_sub_cancel_left, abs_div,
    abs_of_pos (by linarith : 0 < 2*N), div_le_div_iff_of_pos_right (by linarith), abs_le, mem_Icc]

private theorem pairing_segment (hN : 0 < N) (hv : 0 < v) (P : ℤ → ℝ → Prop) (i : ℤ) :
    volume {s ∈ Icc (-1:ℝ) 1 | P i (pairingPoint N v i s)} =
      ENNReal.ofReal (2*N*v) * volume {t | PairingHit N v i t ∧ P i t} := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hc : 0 < (2*N*v)⁻¹ := by positivity
  have h := pairing_affine hc.ne' ((i:ℝ)/v) {t | PairingHit N v i t ∧ P i t}
  rw [inv_inv, abs_of_pos (by positivity)] at h
  rw [← h]
  congr 1
  ext s
  have e : (2*N*v)⁻¹*s + (i:ℝ)/v = pairingPoint N v i s := by unfold pairingPoint; field_simp; ring
  simp only [mem_preimage, mem_ofPred_eq, e, pairing_point_self hN hv]

/-- For r = 2 the inside point traverses the entire primary interval. -/
private theorem pairing_paid_two (hN : 1 < N) (hv : 0 < v) {P : ℤ → ℝ → Prop}
    (hP : PairingPeriodic v P) :
    ∑ i ∈ Finset.range v, volume {b ∈ Icc (0:ℝ) 1 |
      P i (pairingPoint N v i (((1:ℤ):ℝ)*(1-2*b)))} ≤
        ENNReal.ofReal (N*v*pairingCharge N v P) := by
  have hN' : 0 < N := by linarith
  rw [ENNReal.ofReal_mul (by positivity), pairingCharge_eq hN hv hP, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => le_of_eq ?_
  have h := pairing_affine (by norm_num : (-2:ℝ) ≠ 0) 1
    {s ∈ Icc (-1:ℝ) 1 | P i (pairingPoint N v i s)}
  rw [pairing_segment hN' hv, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _)] at h
  convert h using 2
  · ext b
    have e : ((1:ℤ):ℝ)*(1-2*b) = -2*b+1 := by push_cast; ring
    rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, e]
    refine and_congr_left fun _ => ?_
    simp only [mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  · congr 1
    norm_num [abs_of_pos]
    ring

/-- For r = 1 the two halves together traverse it. -/
private theorem pairing_paid_one (hN : 1 < N) (hv : 0 < v) {P : ℤ → ℝ → Prop}
    (hP : PairingPeriodic v P) :
    ∑ i ∈ Finset.range v, (volume {b ∈ Icc (0:ℝ) 1 |
        P i (pairingPoint N v i (((1:ℤ):ℝ)*(1-1*b)))} +
      volume {b ∈ Icc (0:ℝ) 1 | P i (pairingPoint N v i (((-1:ℤ):ℝ)*(1-1*b)))}) ≤
        ENNReal.ofReal (2*N*v*pairingCharge N v P) := by
  have hN' : 0 < N := by linarith
  rw [ENNReal.ofReal_mul (by positivity), pairingCharge_eq hN hv hP, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← pairing_segment hN' hv]
  let A : Set ℝ := {s ∈ Icc (-1:ℝ) 1 | P i (pairingPoint N v i s)}
  have h₁ := pairing_affine (by norm_num : (-1:ℝ) ≠ 0) 1 (A ∩ Ici 0)
  have h₂ := pairing_affine (one_ne_zero (α := ℝ)) (-1) (A ∩ Iic 0)
  have e₁ : {b ∈ Icc (0:ℝ) 1 | P i (pairingPoint N v i (((1:ℤ):ℝ)*(1-1*b)))} =
      (fun s => -1*s+1) ⁻¹' (A ∩ Ici 0) := by
    ext b
    have e : ((1:ℤ):ℝ)*(1-1*b) = -1*b+1 := by push_cast; ring
    simp only [A, mem_preimage, mem_inter_iff, mem_ofPred_eq, e, mem_Icc, mem_Ici]
    constructor
    · rintro ⟨⟨h,h'⟩,hp⟩
      exact ⟨⟨⟨by linarith, by linarith⟩,hp⟩,by linarith⟩
    · rintro ⟨⟨⟨h,h'⟩,hp⟩,h₀⟩
      exact ⟨⟨by linarith,by linarith⟩,hp⟩
  have e₂ : {b ∈ Icc (0:ℝ) 1 | P i (pairingPoint N v i (((-1:ℤ):ℝ)*(1-1*b)))} =
      (fun s => 1*s+(-1)) ⁻¹' (A ∩ Iic 0) := by
    ext b
    have e : ((-1:ℤ):ℝ)*(1-1*b) = 1*b+(-1) := by push_cast; ring
    simp only [A, mem_preimage, mem_inter_iff, mem_ofPred_eq, e, mem_Icc, mem_Iic]
    constructor
    · rintro ⟨⟨h,h'⟩,hp⟩
      exact ⟨⟨⟨by linarith, by linarith⟩,hp⟩,by linarith⟩
    · rintro ⟨⟨⟨h,h'⟩,hp⟩,h₀⟩
      exact ⟨⟨by linarith,by linarith⟩,hp⟩
  rw [e₁, e₂, h₁, h₂]
  norm_num only [inv_one, inv_neg, abs_neg, abs_one, ENNReal.ofReal_one, one_mul]
  have h₃ : volume (A ∩ Iic 0) ≤ volume (A \ Ici 0) := by
    have hsub : A ∩ Iic 0 ⊆ (A \ Ici 0) ∪ {0} := fun s hs => by
      rcases (mem_Iic.mp hs.2).lt_or_eq with h|h
      · exact Or.inl ⟨hs.1, not_le.mpr h⟩
      · exact Or.inr h
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq ?_
    rw [Real.volume_singleton, add_zero]
  exact (add_le_add_right h₃ _).trans_eq (measure_inter_add_sdiff A measurableSet_Ici)

/-! ### Lemma 1 -/

/-- Payment by c_v: another speed hits at t. -/
def pairingPaid (N : ℝ) (V : Finset ℕ) (v : ℕ) (_i : ℤ) (t : ℝ) : Prop :=
  ∃ u ∈ V, u ≠ v ∧ ∃ m, PairingHit N u m t

/-- Payment by c_v^+: a slower speed hits at t. -/
def pairingPaidSlower (N : ℝ) (V : Finset ℕ) (v : ℕ) (_i : ℤ) (t : ℝ) : Prop :=
  ∃ u ∈ V, u < v ∧ ∃ m, PairingHit N u m t

/-- Payment by c_v^→: some lifted interval containing t has a later right endpoint.
The larger speed has precedence when the endpoints coincide. -/
def pairingPaidLater (N : ℝ) (V : Finset ℕ) (v : ℕ) (i : ℤ) (t : ℝ) : Prop :=
  ∃ u ∈ V, u ≠ v ∧ ∃ m, PairingHit N u m t ∧
    (pairingPoint N v i 1 < pairingPoint N u m 1 ∨
      pairingPoint N v i 1 = pairingPoint N u m 1 ∧ v < u)

/-- Weighted measure of the unpaid parameters whose outside point no speed covers. -/
def pairingError (N : ℝ) (V : Finset ℕ) (v : ℕ) (q : ℝ → ℝ) (α r : ℝ) (σ : ℤ)
    (P : ℤ → ℝ → Prop) : ℝ :=
  α/(N*v) * ∑ i ∈ Finset.range v, volume.real {b ∈ Icc (0:ℝ) 1 |
    ¬ P i (pairingPoint N v i (σ*(1-r*b))) ∧
      ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))}

private theorem pairing_paid_meas {Q : ℕ → Prop} {R : ℕ → ℤ → Prop} :
    MeasurableSet {t | ∃ u ∈ V, Q u ∧ ∃ m, PairingHit N u m t ∧ R u m} := by
  have e : {t | ∃ u ∈ V, Q u ∧ ∃ m, PairingHit N u m t ∧ R u m} =
      ⋃ u ∈ V, ⋃ (_ : Q u), ⋃ m, ⋃ (_ : R u m), {t | PairingHit N u m t} := by
    ext t; simp [and_comm, and_left_comm]
  rw [e]
  exact Finset.measurableSet_biUnion _ fun u _ => .iUnion fun _ => .iUnion fun m =>
    .iUnion fun _ => PairingHit.measurableSet N u m

private theorem pairing_exists_shift {t : ℝ} {u : ℕ} {R R' : ℤ → Prop}
    (h : ∀ m, R (m+u) ↔ R' m) :
    (∃ m, PairingHit N u m (t+1) ∧ R m) ↔ ∃ m, PairingHit N u m t ∧ R' m := by
  rw [← (Equiv.addRight (u:ℤ)).exists_congr_right]
  exact exists_congr fun m => and_congr PairingHit.shift (h m)

theorem pairingPaid_periodic (N : ℝ) (V : Finset ℕ) (v : ℕ) :
    PairingPeriodic v (pairingPaid N V v) := by
  constructor
  · intro i
    simpa only [pairingPaid, and_true] using
      pairing_paid_meas (N := N) (V := V) (Q := (· ≠ v)) (R := fun _ _ => True)
  · intro i t
    refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
    simpa only [and_true] using pairing_exists_shift (N := N) (t := t) (u := u)
      (R := fun _ => True) (R' := fun _ => True) fun _ => Iff.rfl

theorem pairingPaidSlower_periodic (N : ℝ) (V : Finset ℕ) (v : ℕ) :
    PairingPeriodic v (pairingPaidSlower N V v) := by
  constructor
  · intro i
    simpa only [pairingPaidSlower, and_true] using
      pairing_paid_meas (N := N) (V := V) (Q := (· < v)) (R := fun _ _ => True)
  · intro i t
    refine exists_congr fun u => and_congr_right fun _ => and_congr_right fun _ => ?_
    simpa only [and_true] using pairing_exists_shift (N := N) (t := t) (u := u)
      (R := fun _ => True) (R' := fun _ => True) fun _ => Iff.rfl

private theorem pairing_point_shift {u : ℕ} (hu : 0 < u) (m : ℤ) (s : ℝ) :
    pairingPoint N u (m+u) s = pairingPoint N u m s + 1 := by
  have : (0:ℝ) < u := by exact_mod_cast hu
  unfold pairingPoint
  push_cast
  field_simp
  ring

theorem pairingPaidLater_periodic (N : ℝ) (hV : ∀ u ∈ V, 0 < u) (hv : 0 < v) :
    PairingPeriodic v (pairingPaidLater N V v) := by
  constructor
  · intro i
    exact pairing_paid_meas (N := N) (V := V) (Q := (· ≠ v))
  · intro i t
    refine exists_congr fun u => and_congr_right fun hu => and_congr_right fun _ => ?_
    refine pairing_exists_shift fun m => ?_
    rw [pairing_point_shift hv, pairing_point_shift (hV u hu), add_lt_add_iff_right, add_left_inj]

/-- The outside point misses the primary speed on every lift. -/
theorem pairing_outside_misses {a : ℝ} (hσ : σ = 1 ∨ σ = -1) (hN : 2 < N) (hv : 0 < v)
    (ha : 0 < a) (ha' : a ≤ 2) (i m : ℤ) :
    ¬ PairingHit N v m (pairingPoint N v i (σ*(1+a))) := by
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hd : 0 < 1/(2*N) := by positivity
  have hd' : 4*(1/(2*N)) < 1 := by
    rw [mul_one_div, div_lt_one (by linarith)]; linarith
  intro h
  rw [PairingHit, pairingPoint, mul_div_cancel₀ _ hv'.ne', div_eq_mul_one_div (_*_)] at h
  generalize 1/(2*N) = d at h hd hd'
  have hs : |(σ:ℝ)*(1+a)*d| = (1+a)*d := by
    have : |(σ:ℝ)| = 1 := by rcases hσ with rfl|rfl <;> simp
    rw [abs_mul, abs_mul, this, one_mul, abs_of_pos (by linarith), abs_of_pos hd]
  have hmul : a*d ≤ 2*d := mul_le_mul_of_nonneg_right ha' hd.le
  have hm : i = m := by
    by_contra hne
    have h₁ : (1:ℝ) ≤ |(i:ℝ)-m| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    have h₂ := abs_sub_le_iff.mp (abs_abs_sub_abs_le ((i:ℝ)-m) (-((σ:ℝ)*(1+a)*d)))
    rw [abs_neg, hs, sub_neg_eq_add, show (i:ℝ)-m+σ*(1+a)*d = i+σ*(1+a)*d-m by ring] at h₂
    linarith [h₂.1]
  rw [hm, add_sub_cancel_left, hs] at h
  linarith [mul_pos ha hd]

private theorem pairing_cover {P E : ℕ → ℝ → Prop} {W : Finset ℕ}
    {A : ℕ → ℕ → ℤ → Set ℝ} {T : ℕ → ℝ}
    (h : ∀ i, ∀ b ∈ Ioc (0:ℝ) 1, P i b ∨ E i b ∨ ∃ w ∈ W, ∃ m, b ∈ A w i m)
    (hA : ∀ w ∈ W, ∑ i ∈ Finset.range v, ∑' m, volume (A w i m) = ENNReal.ofReal (T w))
    (hT : ∀ w ∈ W, 0 ≤ T w) :
    (v:ℝ≥0∞) ≤ ∑ i ∈ Finset.range v, volume {b ∈ Icc (0:ℝ) 1 | P i b} +
      ENNReal.ofReal (∑ i ∈ Finset.range v, volume.real {b ∈ Icc (0:ℝ) 1 | ¬ P i b ∧ E i b}) +
      ENNReal.ofReal (∑ w ∈ W, T w) := by
  have hone (i : ℕ) : (1:ℝ≥0∞) ≤ volume {b ∈ Icc (0:ℝ) 1 | P i b} +
      volume {b ∈ Icc (0:ℝ) 1 | ¬ P i b ∧ E i b} + ∑ w ∈ W, ∑' m, volume (A w i m) := by
    have hsub : Ioc (0:ℝ) 1 ⊆ ({b ∈ Icc (0:ℝ) 1 | P i b} ∪
        {b ∈ Icc (0:ℝ) 1 | ¬ P i b ∧ E i b}) ∪ ⋃ w ∈ W, ⋃ m, A w i m := by
      intro b hb
      by_cases hp : P i b
      · exact Or.inl (Or.inl ⟨Ioc_subset_Icc_self hb,hp⟩)
      rcases h i b hb with h|h|⟨w,hw,m,hm⟩
      · exact absurd h hp
      · exact Or.inl (Or.inr ⟨Ioc_subset_Icc_self hb,hp,h⟩)
      · exact Or.inr (mem_biUnion hw (mem_iUnion.mpr ⟨m,hm⟩))
    have := measure_mono (μ := volume) hsub
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one] at this
    refine this.trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) ?_))
    exact (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum fun w _ => measure_iUnion_le _)
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.range v) => hone i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm (t := W),
    Finset.sum_congr rfl hA, ← ENNReal.ofReal_sum_of_nonneg hT] at hsum
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
  refine hsum.trans_eq (congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun i _ => ?_)) rfl)
  symm
  apply ofReal_measureReal
  exact measure_ne_top_of_subset (s := Icc (0 : ℝ) 1) (fun _ h => h.1) measure_Icc_lt_top.ne

theorem pairingR_nonneg (hx : 0 < x) (hy : 0 < y) : 0 ≤ pairingR F α r x y :=
  div_nonneg (tsum_nonneg fun _ => pairingH_nonneg hx) (mul_pos hx hy).le

theorem pairingRPlus_nonneg (hx : 0 < x) (hy : 0 < y) : 0 ≤ pairingRPlus F x y :=
  div_nonneg (tsum_nonneg fun _ => pairingHPlus_nonneg hx) (mul_pos hx hy).le

/-- One traversal. The partners in S must miss an unpaid inside point, all others are faster. -/
private theorem pairing_row (hσ : σ = 1 ∨ σ = -1) (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u)
    (hv : v ∈ V) (hF : PairingProfile F α) (hq : PairingInverse F q α)
    (hr : 0 < r) (hr' : r ≤ 2) (P : ℤ → ℝ → Prop)
    (S : ℕ → Prop) [DecidablePred S] (hS : ∀ w ∈ V.erase v, ¬ S w → v < w)
    (hP : ∀ (i : ℤ) (b : ℝ), 0 < q b → ¬ P i (pairingPoint N v i (σ*(1-r*b))) →
      ∀ w ∈ V.erase v, S w → ∀ m, PairingHit N w m (pairingPoint N v i (σ*(1+q b))) →
        ¬ PairingHit N w m (pairingPoint N v i (σ*(1-r*b)))) :
    (v:ℝ≥0∞) ≤ ∑ i ∈ Finset.range v, volume {b ∈ Icc (0:ℝ) 1 |
        P i (pairingPoint N v i (σ*(1-r*b)))} +
      ENNReal.ofReal (∑ i ∈ Finset.range v, volume.real {b ∈ Icc (0:ℝ) 1 |
        ¬ P i (pairingPoint N v i (σ*(1-r*b))) ∧
          ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))}) +
      ENNReal.ofReal (∑ w ∈ V.erase v, v/(N*α) *
        if S w then pairingR F α r (pairingX N v w) (pairingY N v w)
        else pairingRPlus F (pairingX N v w) (pairingY N v w)) := by
  have hN' : 0 < N := by linarith
  have hv' := hV v hv
  apply pairing_cover (P := fun (i : ℕ) b => P i (pairingPoint N v i (σ*(1-r*b))))
    (E := fun (i : ℕ) b => ∀ u ∈ V,
      ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b))))
    (A := fun w i m => if S w then pairingPartner N q r σ v w i m
      else pairingPartnerPlus N q σ v w i m)
  · intro i b hb
    have hb' := Ioc_subset_Icc_self hb
    have ha : 0 < q b := by
      by_contra! h
      have := hq.eq b hb'
      rw [hF.left _ h] at this
      exact (mul_pos hF.pos hb.1).ne this
    by_cases hp : P i (pairingPoint N v i (σ*(1-r*b)))
    · exact Or.inl hp
    by_cases he : ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (σ*(1+q b)))
    · exact Or.inr (Or.inl he)
    push Not at he
    obtain ⟨w,hw,m,hm⟩ := he
    have hwv : w ∈ V.erase v := by
      refine Finset.mem_erase.mpr ⟨?_,hw⟩
      rintro rfl
      exact pairing_outside_misses hσ hN hv' ha (hq.maps b hb').2 i m hm
    refine Or.inr (Or.inr ⟨w,hwv,m,?_⟩)
    by_cases hs : S w
    · simp only [ite_eq_left hs]
      exact ⟨hb',hm,hP i b ha hp w hwv hs m hm⟩
    · simp only [ite_eq_right hs]
      exact ⟨hb',hm⟩
  · intro w hw
    by_cases hs : S w
    · simp only [ite_eq_left hs]
      exact pairing_partner_total hσ hN' hv' (hV w (Finset.mem_of_mem_erase hw)) hF hq hr hr'
    · simp only [ite_eq_right hs]
      exact pairing_partner_total_plus hσ hN' hv' (hS w hw hs) hF hq
  · intro w hw
    obtain ⟨hx,hy⟩ := pairing_xy_pos hN' hv' (hV w (Finset.mem_of_mem_erase hw))
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hN' hF.pos).le) ?_
    split_ifs
    · exact pairingR_nonneg hx hy
    · exact pairingRPlus_nonneg hx hy

/-- Average the right and left halves. This is used for both payments with r = 1. -/
private theorem pairing_one (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u) (hv : v ∈ V)
    (hF : PairingProfile F α) (hq : PairingInverse F q α)
    {P : ℤ → ℝ → Prop} (hper : PairingPeriodic v P)
    (S : ℕ → Prop) [DecidablePred S] (hS : ∀ w ∈ V.erase v, ¬ S w → v < w)
    (hP : ∀ i t, ¬ P i t → ∀ w ∈ V.erase v, S w → ∀ m, ¬ PairingHit N w m t) :
    α/N ≤ α*pairingCharge N v P + (∑ w ∈ V.erase v,
        if S w then pairingR F α 1 (pairingX N v w) (pairingY N v w)
        else pairingRPlus F (pairingX N v w) (pairingY N v w))/N^2 +
      (pairingError N V v q α 1 1 P + pairingError N V v q α 1 (-1) P)/2 := by
  have hN' : 0 < N := by linarith
  have hv' : (0:ℝ) < v := by exact_mod_cast hV v hv
  have hα := hF.pos
  have h₁ := pairing_row (Or.inl rfl) hN hV hv hF hq one_pos one_le_two P S hS
    (fun i b _ h w hw hs m _ => hP i _ h w hw hs m)
  have h₂ := pairing_row (Or.inr rfl) hN hV hv hF hq one_pos one_le_two P S hS
    (fun i b _ h w hw hs m _ => hP i _ h w hw hs m)
  have hc := pairing_paid_one (by linarith : 1 < N) (hV v hv) hper
  rw [Finset.sum_add_distrib] at hc
  unfold pairingError
  set e₁ := ∑ i ∈ Finset.range v, volume.real {b ∈ Icc (0:ℝ) 1 |
    ¬ P i (pairingPoint N v i (((1:ℤ):ℝ)*(1-1*b))) ∧
      ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (((1:ℤ):ℝ)*(1+q b)))}
  set e₂ := ∑ i ∈ Finset.range v, volume.real {b ∈ Icc (0:ℝ) 1 |
    ¬ P i (pairingPoint N v i (((-1:ℤ):ℝ)*(1-1*b))) ∧
      ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (((-1:ℤ):ℝ)*(1+q b)))}
  have he₁ : 0 ≤ e₁ := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  have he₂ : 0 ≤ e₂ := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  rw [← Finset.mul_sum] at h₁ h₂
  set T := ∑ w ∈ V.erase v, if S w then pairingR F α 1 (pairingX N v w) (pairingY N v w)
    else pairingRPlus F (pairingX N v w) (pairingY N v w)
  have hT : 0 ≤ T := Finset.sum_nonneg fun w hw => by
    obtain ⟨hx,hy⟩ := pairing_xy_pos hN' (hV v hv) (hV w (Finset.mem_of_mem_erase hw))
    split_ifs
    · exact pairingR_nonneg hx hy
    · exact pairingRPlus_nonneg hx hy
  have hc₀ : 0 ≤ pairingCharge N v P := measureReal_nonneg
  have hT' : 0 ≤ v/(N*α)*T := by positivity
  have h : (v:ℝ≥0∞) + v ≤ ENNReal.ofReal
      (2*N*v*pairingCharge N v P + (e₁+e₂) + (v/(N*α)*T + v/(N*α)*T)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity)
      (by positivity), ENNReal.ofReal_add he₁ he₂, ENNReal.ofReal_add hT' hT']
    refine (add_le_add h₁ h₂).trans (le_trans (le_of_eq ?_)
      (add_le_add_left (add_le_add_left hc _) _))
    ring
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add hv'.le hv'.le,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ α/(2*N*v))
  convert h using 1 <;> field_simp <;> ring

/-- Lemma 1, the first inequality of (4) with r = 1. The payment is the measure of hits
of v also hit by another speed. The last term is the mean over the two halves. -/
theorem interval_pairing (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u) (hv : v ∈ V)
    (hF : PairingProfile F α) (hq : PairingInverse F q α) :
    α/N ≤ α*pairingCharge N v (pairingPaid N V v) +
      (∑ w ∈ V.erase v, pairingR F α 1 (pairingX N v w) (pairingY N v w))/N^2 +
      (pairingError N V v q α 1 1 (pairingPaid N V v) +
        pairingError N V v q α 1 (-1) (pairingPaid N V v))/2 := by
  have h := pairing_one hN hV hv hF hq (pairingPaid_periodic N V v) (fun _ => True)
    (fun _ _ h => absurd trivial h) (fun _ _ h w hw _ m hm =>
      h ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw, m, hm⟩)
  simpa only [ite_true] using h

/-- Lemma 1, the second inequality of (4), paying only for slower speeds. -/
theorem interval_pairing_slower (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u) (hv : v ∈ V)
    (hF : PairingProfile F α) (hq : PairingInverse F q α) :
    α/N ≤ α*pairingCharge N v (pairingPaidSlower N V v) +
      (∑ w ∈ V.filter (· < v), pairingR F α 1 (pairingX N v w) (pairingY N v w) +
        ∑ w ∈ V.filter (v < ·), pairingRPlus F (pairingX N v w) (pairingY N v w))/N^2 +
      (pairingError N V v q α 1 1 (pairingPaidSlower N V v) +
        pairingError N V v q α 1 (-1) (pairingPaidSlower N V v))/2 := by
  have h := pairing_one hN hV hv hF hq (pairingPaidSlower_periodic N V v) (· < v)
    (fun w hw h => lt_of_le_of_ne (not_lt.mp h) (Finset.ne_of_mem_erase hw).symm)
    (fun _ _ h w hw hs m hm => h ⟨w, Finset.mem_of_mem_erase hw, hs, m, hm⟩)
  have e₁ : (V.erase v).filter (· < v) = V.filter (· < v) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase]; grind
  have e₂ : (V.erase v).filter (fun w => ¬ w < v) = V.filter (v < ·) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_erase]; grind
  rwa [Finset.sum_ite, e₁, e₂] at h

/-- Lemma 1, the first inequality of (4) with r = 2. The payment counts only hits with
a later right endpoint present, and the outside point is always on the right. -/
theorem interval_pairing_later (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u) (hv : v ∈ V)
    (hF : PairingProfile F α) (hq : PairingInverse F q α) :
    α/N ≤ α*pairingCharge N v (pairingPaidLater N V v) +
      (∑ w ∈ V.erase v, pairingR F α 2 (pairingX N v w) (pairingY N v w))/N^2 +
      pairingError N V v q α 2 1 (pairingPaidLater N V v) := by
  have hN' : 0 < N := by linarith
  have hv' : (0:ℝ) < v := by exact_mod_cast hV v hv
  have hα := hF.pos
  have h := pairing_row (Or.inl rfl) hN hV hv hF hq two_pos le_rfl (pairingPaidLater N V v)
    (fun _ => True) (fun _ _ h => absurd trivial h) (fun i b ha hp w hw _ m hm hm' => by
      refine hp ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw, m, hm', Or.inl ?_⟩
      have hw' : (0:ℝ) < w := by exact_mod_cast hV w (Finset.mem_of_mem_erase hw)
      have h₁ : pairingPoint N v i 1 < pairingPoint N v i (((1:ℤ):ℝ)*(1+q b)) := by
        unfold pairingPoint
        push_cast
        gcongr
        linarith
      refine h₁.trans_le ((le_div_iff₀ hw').mpr ?_)
      linarith [(abs_le.mp hm).2])
  simp only [ite_true] at h
  have h := h.trans (add_le_add_left (add_le_add_left (pairing_paid_two (by linarith : 1 < N)
    (hV v hv) (pairingPaidLater_periodic N hV (hV v hv))) _) _)
  unfold pairingError
  set e := ∑ i ∈ Finset.range v, volume.real {b ∈ Icc (0:ℝ) 1 |
    ¬ pairingPaidLater N V v i (pairingPoint N v i (((1:ℤ):ℝ)*(1-2*b))) ∧
      ∀ u ∈ V, ¬ ∃ m, PairingHit N u m (pairingPoint N v i (((1:ℤ):ℝ)*(1+q b)))}
  have he : 0 ≤ e := Finset.sum_nonneg fun _ _ => measureReal_nonneg
  rw [← Finset.mul_sum] at h
  set T := ∑ w ∈ V.erase v, pairingR F α 2 (pairingX N v w) (pairingY N v w)
  have hT : 0 ≤ T := Finset.sum_nonneg fun w hw => by
    obtain ⟨hx,hy⟩ := pairing_xy_pos hN' (hV v hv) (hV w (Finset.mem_of_mem_erase hw))
    exact pairingR_nonneg hx hy
  have hc₀ : 0 ≤ pairingCharge N v (pairingPaidLater N V v) := measureReal_nonneg
  rw [← ENNReal.ofReal_add (by positivity) he, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have h := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ α/(N*v))
  convert h using 1 <;> field_simp
  ring

end LonelyRunner.Gain55
