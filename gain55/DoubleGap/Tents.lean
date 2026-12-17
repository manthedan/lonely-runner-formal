module

public import DoubleGap.Saw

@[expose] public section

/-!
The narrow tent gives an additional bound by the distance to the nearest
integer. This also controls the loss in the comparison of the two radii.
-/
noncomputable section
namespace LonelyRunner.DoubleGap

local notation "φ" => sawtoothVariance

theorem tent_pos (k A j : ℝ) : 0 ≤ tent k A j := le_max_left _ _

theorem gap_nonneg (A : ℝ) : 0 ≤ gap A := by
  unfold gap
  split
  · rcases le_total A 1 with h|h
    · exact le_max_of_le_left (by linarith)
    · exact le_max_of_le_right (by linarith)
  · split <;> norm_num

theorem gap_outside {A : ℝ} (h : ¬ (3/4 ≤ A ∧ A ≤ 5/4)) : 4/9 ≤ gap A := by
  rw [gap,ite_eq_right h]
  split <;> norm_num

private theorem tent_scale (k : ℝ) {A : ℝ} (hA : 0 < A) (j : ℝ) :
    A * tent k A j = max 0 (A - k * |j-A|) := by
  unfold tent
  rw [mul_max_of_nonneg _ _ hA.le, mul_zero, mul_sub, mul_one, mul_left_comm,
    ← abs_of_pos hA, ← abs_mul, abs_of_pos hA]
  congr 3
  field_simp

private theorem first_repr {A : ℝ} (hA : 0 < A) {j : ℝ} (hj : 0 ≤ j) :
    A * tent 1 A j = max (2*A-j) 0 - 2*max (A-j) 0 := by
  rw [tent_scale _ hA, one_mul]
  rcases le_total j A with h | h
  · rw [abs_of_nonpos (by linarith : j-A ≤ 0), max_eq_left (by linarith : 0 ≤ 2*A-j),
      max_eq_left (by linarith : 0 ≤ A-j), max_eq_right (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ j-A), max_eq_right (by linarith : A-j ≤ 0),
      show A-(j-A) = 2*A-j by ring, max_comm]
    ring

private theorem second_repr {A : ℝ} (hA : 0 < A) (j : ℝ) :
    A * tent 2 A j =
      2*max (3*A/2-j) 0 - 4*max (A-j) 0 + 2*max (A/2-j) 0 := by
  rw [tent_scale _ hA]
  rcases le_total j A with h | h
  · rw [abs_of_nonpos (by linarith : j-A ≤ 0), max_eq_left (by linarith : 0 ≤ 3*A/2-j),
      max_eq_left (by linarith : 0 ≤ A-j)]
    rcases le_total j (A/2) with h'|h'
    · rw [max_eq_left (by linarith : 0 ≤ A/2-j), max_eq_left (by linarith)]
      ring
    · rw [max_eq_right (by linarith : A/2-j ≤ 0), max_eq_right (by linarith)]
      ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ j-A), max_eq_right (by linarith : A-j ≤ 0),
      max_eq_right (by linarith : A/2-j ≤ 0)]
    rcases le_total j (3*A/2) with h'|h'
    · rw [max_eq_left (by linarith : 0 ≤ 3*A/2-j), max_eq_right (by linarith)]
      ring
    · rw [max_eq_right (by linarith : 3*A/2-j ≤ 0), max_eq_left (by linarith)]
      ring

private def narrow (A : ℝ) : ℝ := A^2/2 + φ (3*A/2) - 2*φ A + φ (A/2)

private theorem variance1 {x : ℝ} (l : 1 ≤ x) (u : x ≤ 2) :
    φ x = (x-1)*(2-x) := by
  rw [← variance_sub_one, variance_small (by linarith) (by linarith)]
  ring

private theorem variance2 {x : ℝ} (l : 2 ≤ x) (u : x ≤ 3) :
    φ x = (x-2)*(3-x) := by
  rw [← variance_sub_one, variance1 (by linarith) (by linarith)]
  ring

private theorem variance3 {x : ℝ} (l : 3 ≤ x) (u : x ≤ 4) :
    φ x = (x-3)*(4-x) := by
  rw [← variance_sub_one, variance2 (by linarith) (by linarith)]
  ring

private theorem variance4 {x : ℝ} (l : 4 ≤ x) (u : x ≤ 5) :
    φ x = (x-4)*(5-x) := by
  rw [← variance_sub_one, variance3 (by linarith) (by linarith)]
  ring

private theorem narrow_small {A : ℝ} (hA : 0 < A) (h : A ≤ 2/3) : narrow A = 0 := by
  unfold narrow
  rw [variance_small (by linarith : 0 ≤ 3*A/2) (by linarith), variance_small hA.le (by linarith),
    variance_small (by linarith : 0 ≤ A/2) (by linarith)]
  ring

private theorem narrow_to_one {A : ℝ} (l : 2/3 ≤ A) (h : A ≤ 1) : narrow A = 3*A-2 := by
  unfold narrow
  rw [variance1 (by linarith : 1 ≤ 3*A/2) (by linarith), variance_small (by linarith) h,
    variance_small (by linarith : 0 ≤ A/2) (by linarith)]
  ring

private theorem narrow_above_one {A : ℝ} (l : 1 ≤ A) (h : A ≤ 4/3) : narrow A = 2-A := by
  unfold narrow
  rw [variance1 (by linarith : 1 ≤ 3*A/2) (by linarith), variance1 l (by linarith),
    variance_small (by linarith : 0 ≤ A/2) (by linarith)]
  ring

private theorem narrow_middle {A : ℝ} (l : 4/3 ≤ A) (h : A ≤ 8/3) : narrow A = 2*A-2 := by
  unfold narrow
  rcases le_total A 2 with ha|ha
  · rw [variance2 (by linarith : 2 ≤ 3*A/2) (by linarith), variance1 (by linarith) ha,
      variance_small (by linarith : 0 ≤ A/2) (by linarith)]
    ring
  · rw [variance3 (by linarith : 3 ≤ 3*A/2) (by linarith), variance2 ha (by linarith),
      variance1 (by linarith : 1 ≤ A/2) (by linarith)]
    ring

private theorem narrow_to_three {A : ℝ} (l : 8/3 ≤ A) (h : A ≤ 3) : narrow A = 5*A-10 := by
  unfold narrow
  rw [variance4 (by linarith : 4 ≤ 3*A/2) (by linarith), variance2 (by linarith) h,
    variance1 (by linarith : 1 ≤ A/2) (by linarith)]
  ring

private theorem narrow_outside {A : ℝ} (hA : 0 < A) (h : ¬ (3/4 ≤ A ∧ A ≤ 5/4)) :
    narrow A ≤ A^2*(1-4/9) := by
  rcases lt_or_ge A (3/4) with hl | hl
  · rcases le_total A (2/3) with ha | ha
    · rw [narrow_small hA ha]
      exact mul_nonneg (sq_nonneg _) (by norm_num)
    · rw [narrow_to_one ha (by linarith)]
      nlinarith [sq_nonneg (A-3/4)]
  · have hu : 5/4 < A := lt_of_not_ge fun e => h ⟨hl,e⟩
    rcases le_total A (4/3) with ha | ha
    · rw [narrow_above_one (by linarith) ha]
      nlinarith [sq_nonneg (A-5/4)]
    rcases le_total A (8/3) with hb | hb
    · rw [narrow_middle ha hb]
      nlinarith [sq_nonneg (A-9/5)]
    rcases le_total A 3 with hc | hc
    · rw [narrow_to_three hb hc]
      nlinarith [sq_nonneg (A-3)]
    unfold narrow
    nlinarith [variance_quarter (3*A/2), variance_quarter (A/2), variance_nonneg A]

private theorem narrow_gap {A : ℝ} (hA : 0 < A) :
    narrow A ≤ A^2*(1-gap A) := by
  unfold gap
  split
  next h =>
    rcases le_total A 1 with he|he
    · rw [max_eq_left (by linarith : 2*(A-1) ≤ 1-A), narrow_to_one (by linarith) he]
      nlinarith only [mul_nonneg (sq_nonneg (A-1)) (show 0 ≤ A+2 by linarith)]
    · rw [max_eq_right (by linarith : 1-A ≤ 2*(A-1)), narrow_above_one he (by linarith)]
      have ht : 0 ≤ -2*A^2+A+2 := by nlinarith [mul_nonneg hA.le (sub_nonneg.mpr h.2)]
      nlinarith only [mul_nonneg (sub_nonneg.mpr he) ht]
  next h =>
    split
    · unfold narrow
      nlinarith [variance_quarter (3*A/2), variance_quarter (A/2), variance_nonneg A]
    · exact narrow_outside hA h

private theorem narrow_dz {A : ℝ} (hA : 0 < A) : narrow A ≤ A*(A-distZ A) := by
  rcases le_total A (2/3) with ha|ha
  · rw [narrow_small hA ha]
    exact mul_nonneg hA.le (sub_nonneg.mpr (by simpa [abs_of_pos hA] using dz_le A))
  rcases le_total A 1 with hb|hb
  · have he : distZ A ≤ 1-A := by
      simpa [distZ, abs_of_nonpos (by linarith : A-1 ≤ 0), neg_sub] using round_le A 1
    rw [narrow_to_one ha hb]
    nlinarith [mul_le_mul_of_nonneg_left he hA.le, sq_nonneg (A-1)]
  rcases le_total A (4/3) with hc|hc
  · have he : distZ A ≤ A-1 := by
      simpa [distZ, abs_of_nonneg (by linarith : 0 ≤ A-1)] using round_le A 1
    rw [narrow_above_one hb hc]
    nlinarith [mul_le_mul_of_nonneg_left he hA.le]
  have hu := narrow_outside hA (by rintro ⟨_,h⟩; linarith)
  nlinarith [mul_le_mul_of_nonneg_left (dz_half A) hA.le,
    mul_nonneg hA.le (sub_nonneg.mpr hc)]

theorem tents_full (A : ℝ) (hA : 0 < A) (I : Finset ℕ) :
    (∑ j ∈ I, tent 1 A j) ≤ A ∧ (∑ j ∈ I, tent 2 A j) ≤ A * (1 - gap A) ∧
      (∑ j ∈ I, tent 2 A j) ≤ A - distZ A := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2*A)
  let M := N + I.sup id + 1
  have hsub : I ⊆ Finset.range M := by
    intro j hj
    have he : j ≤ I.sup id := Finset.le_sup (f := id) hj
    exact Finset.mem_range.mpr (by unfold M; omega)
  have hM : 2*A ≤ M := by unfold M; push_cast; linarith [Nat.cast_nonneg (α := ℝ) (I.sup id)]
  have hs (k : ℝ) : A*(∑ j ∈ I, tent k A j) ≤ ∑ j ∈ Finset.range M, A*tent k A j := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => mul_nonneg hA.le (tent_pos _ _ _)
  have hb := hs 1
  simp_rw [first_repr hA (Nat.cast_nonneg _)] at hb
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, clip_sum M _ (by linarith) hM,
    clip_sum M _ hA.le (by linarith)] at hb
  have hn := hs 2
  simp_rw [second_repr hA] at hn
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum, clip_sum M _ (by linarith) (by linarith), clip_sum M _ hA.le (by linarith),
    clip_sum M _ (by linarith) (by linarith)] at hn
  have hu : A * (∑ j ∈ I, tent 2 A j) ≤ narrow A := by unfold narrow; linarith only [hn]
  refine ⟨(mul_le_mul_iff_right₀ hA).mp ?_, (mul_le_mul_iff_right₀ hA).mp ?_,
    (mul_le_mul_iff_right₀ hA).mp (hu.trans (narrow_dz hA))⟩
  · nlinarith only [hb, variance_double A, sq_nonneg (distZ A)]
  · rw [← mul_assoc, ← sq]
    exact hu.trans (narrow_gap hA)

theorem tentBound : TentBound := by
  intro A hA I _
  exact ⟨(tents_full A hA I).1, (tents_full A hA I).2.1⟩

end LonelyRunner.DoubleGap
