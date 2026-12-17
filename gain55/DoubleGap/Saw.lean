module

public import DoubleGap.Setup

@[expose] public section

/-!
Elementary estimates for the periodic quadratic used in the two grids.
-/

noncomputable section
namespace LonelyRunner.DoubleGap

local notation "φ" => sawtoothVariance

theorem dz_nonneg (t : ℝ) : 0 ≤ distZ t := abs_nonneg _
theorem dz_half (t : ℝ) : distZ t ≤ 1/2 := abs_sub_round t
theorem dz_le (t : ℝ) : distZ t ≤ |t| := by
  simpa [distZ] using round_le t 0

theorem dz_diff (a b : ℝ) : distZ a - distZ b ≤ |a-b| := by
  have h := norm_sub_norm_le ((a:ℝ) : UnitAddCircle) ((b:ℝ) : UnitAddCircle)
  rw [← AddCircle.coe_sub, ← distZ_eq_norm, ← distZ_eq_norm, ← distZ_eq_norm] at h
  exact h.trans (dz_le _)

theorem dz_neg (t : ℝ) : distZ (-t) = distZ t := by
  rw [distZ_eq_norm, distZ_eq_norm, AddCircle.coe_neg, norm_neg]

theorem variance_dz (t : ℝ) : φ t = distZ t * (1-distZ t) := by
  unfold distZ sawtoothVariance
  rw [abs_sub_round_eq_min]
  rcases min_choice (Int.fract t) (1 - Int.fract t) with h|h <;> rw [h]
  ring

theorem variance_nonneg (t : ℝ) : 0 ≤ φ t := by
  exact mul_nonneg (Int.fract_nonneg t) (sub_nonneg.mpr (Int.fract_lt_one t).le)

theorem variance_quarter (t : ℝ) : φ t ≤ 1/4 := by
  unfold sawtoothVariance
  nlinarith [sq_nonneg (Int.fract t - 1/2)]

theorem variance_lip (a b : ℝ) : φ a - φ b ≤ |a-b| := by
  rw [variance_dz, variance_dz]
  rcases le_total (distZ a) (distZ b) with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 1 - distZ b - distZ a by linarith [dz_half a, dz_half b]), abs_nonneg (a-b)]
  · nlinarith [dz_diff a b, mul_nonneg (sub_nonneg.mpr h) (add_nonneg (dz_nonneg a) (dz_nonneg b))]

theorem variance_neg (t : ℝ) : φ (-t) = φ t := by rw [variance_dz, dz_neg, ← variance_dz]

theorem variance_small {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) : φ t = t*(1-t) := by
  rcases hu.eq_or_lt with h|h
  · subst t; simp [sawtoothVariance]
  · unfold sawtoothVariance
    rw [Int.fract_eq_self.mpr ⟨ht,h⟩]

theorem variance_sub_one (t : ℝ) : φ (t-1) = φ t := by
  unfold sawtoothVariance
  rw [show Int.fract (t-1) = Int.fract t by simp]

theorem clip_sum (N : ℕ) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ N) :
    (∑ j ∈ Finset.range N, max (t - (j:ℝ)) 0) = (t^2 + t + φ t) / 2 := by
  induction N generalizing t with
  | zero =>
    have : t = 0 := le_antisymm (by simpa using hu) ht
    simp [this, sawtoothVariance]
  | succ N ih =>
    rw [Finset.sum_range_succ']
    push_cast
    rw [sub_zero, max_eq_left ht]
    rcases le_total t 1 with h|h
    · have he : (∑ j ∈ Finset.range N, max (t - (j+1:ℝ)) 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => max_eq_right ?_
        linarith [Nat.cast_nonneg (α := ℝ) j]
      rw [he, variance_small ht h]
      ring
    · simp_rw [← sub_sub, sub_right_comm t _ 1]
      rw [ih _ (by linarith) (by push_cast at hu; linarith), variance_sub_one]
      ring

theorem variance_inc {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    φ x - φ y + (y-x) ≤ y^2-x^2 := by
  obtain ⟨N,hN⟩ := exists_nat_gt y
  have le : (∑ j ∈ Finset.range (N+1), max (x - (j:ℝ)) 0) - x ≤
      (∑ j ∈ Finset.range (N+1), max (y - (j:ℝ)) 0) - y := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, max_eq_left hx, max_eq_left (hx.trans hxy), add_sub_cancel_right]
    exact Finset.sum_le_sum fun j _ => max_le_max (sub_le_sub hxy le_rfl) le_rfl
  rw [clip_sum _ _ hx (by push_cast; linarith), clip_sum _ _ (hx.trans hxy) (by push_cast; linarith)] at le
  linarith

theorem variance_double (t : ℝ) : 2*φ t - φ (2*t) = 2 * distZ t ^ 2 := by
  have he : φ (2*t) = φ (2*Int.fract t) := by
    unfold sawtoothVariance
    rw [show Int.fract (2*t) = Int.fract (2*Int.fract t) by
      rw [show 2*Int.fract t = 2*t - ((2*⌊t⌋:ℤ):ℝ) by push_cast; unfold Int.fract; ring,
        Int.fract_sub_intCast]]
  rw [he]
  have hl := Int.fract_nonneg t
  have hu := Int.fract_lt_one t
  unfold distZ
  rw [abs_sub_round_eq_min]
  rcases le_total (Int.fract t) (1-Int.fract t) with h|h
  · rw [min_eq_left h, variance_small (by linarith : 0 ≤ 2*Int.fract t) (by linarith)]
    unfold sawtoothVariance
    ring
  · rw [min_eq_right h, ← variance_sub_one (2*Int.fract t), variance_small (by linarith : 0 ≤ 2*Int.fract t - 1) (by linarith)]
    unfold sawtoothVariance
    ring

def ripple (p : ℕ) (x : ℝ) : ℝ := p * φ x - φ (p*x)

theorem ripple_diff (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ripple p x - ripple p y ≤ (p:ℝ) * (y^2 - x^2) := by
  have h := variance_lip (p*y) (p*x)
  rw [← mul_sub, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg p) (sub_nonneg.mpr hxy))] at h
  unfold ripple
  linarith [mul_le_mul_of_nonneg_left (variance_inc hx hxy) (Nat.cast_nonneg (α := ℝ) p)]

theorem ripple_bounds {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ ripple p x ∧ ripple p x ≤ (p:ℝ)*(p-1)*x^2 := by
  let t := Int.fract x
  let k := ⌊(p:ℝ)*t⌋
  let z := Int.fract ((p:ℝ)*t)
  have ht : 0 ≤ t := Int.fract_nonneg _
  have ht' : t < 1 := Int.fract_lt_one _
  have hpt : (p:ℝ)*t < p := by simpa using mul_lt_mul_of_pos_left ht' (show (0:ℝ) < p by positivity)
  have hk : 0 ≤ k := Int.floor_nonneg.mpr (by positivity)
  have hk' : k < (p:ℤ) := Int.floor_lt.mpr (by simpa using hpt)
  have hk0 : (0:ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (k:ℝ) + 1 ≤ p := by exact_mod_cast (show k + 1 ≤ (p:ℤ) by omega)
  have hp0 : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hv : Int.fract (p*x) = z := by
    dsimp [z, t]
    rw [show (p:ℝ) * Int.fract x = p*x - (((p:ℤ)*⌊x⌋:ℤ):ℝ) by push_cast; unfold Int.fract; ring,
      Int.fract_sub_intCast]
  have hz : (k:ℝ) + z = p*t := Int.floor_add_fract _
  have hz0 : 0 ≤ z := Int.fract_nonneg _
  have hh : (p:ℝ) * ripple p x = k*(p-(k:ℝ))-2*k*z+(p-1)*z^2 := by
    unfold ripple sawtoothVariance
    rw [hv]
    change (p:ℝ) * (p*(t*(1-t))-z*(1-z)) = _
    rw [show (k:ℝ) = p*t-z by linarith]
    ring
  have p1 : (0:ℝ) < p-1 := by linarith
  have pp : (0:ℝ) < p := by linarith
  constructor
  · apply nonneg_of_mul_nonneg_right _ pp
    apply nonneg_of_mul_nonneg_right _ p1
    rw [hh]
    have hnn := mul_nonneg (mul_nonneg pp.le hk0) (show 0 ≤ (p:ℝ)-1-k by linarith)
    nlinarith only [hnn, sq_nonneg (((p:ℝ)-1)*z-k)]
  · have htx : t ≤ x := by
      unfold t Int.fract
      apply sub_le_self; exact_mod_cast Int.floor_nonneg.mpr hx
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht htx 2) (mul_nonneg pp.le p1.le))
    apply (mul_le_mul_iff_right₀ pp).mp
    rw [hh, show (p:ℝ)*(p*(p-1)*t^2) = (p-1)*((k:ℝ)+z)^2 by rw [hz]; ring]
    rcases eq_or_lt_of_le hk with h|h
    · rw [← h]; push_cast; exact le_of_eq (by ring)
    · have hk2 : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
      nlinarith only [mul_nonneg (mul_nonneg pp.le hk0) (show 0 ≤ (k:ℝ)-1+2*z by linarith)]

end LonelyRunner.DoubleGap
