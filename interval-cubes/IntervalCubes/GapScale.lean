module

public import IntervalCubes.Spacing

/-! The common determinant controls both adjacent frequency gaps.
A separate integer determinant bounds each gap from below in terms of
the reduced denominators. -/

@[expose] public section

namespace IntervalCubes.Gap

open Finset

lemma determinant {x y C b i j : ℕ} {a D f g : ℝ}
    (h₁ : x + b * i = C) (h₂ : y + b * j = C)
    (h₃ : f * x + a * i = D) (h₄ : g * y + a * j = D) :
    (f - g) * (x : ℝ) * y = (b * D - a * C) * ((i : ℝ) - j) := by
  have hx : (x : ℝ) = C - b * (i : ℝ) := eq_sub_of_add_eq (by exact_mod_cast h₁)
  have hy : (y : ℝ) = C - b * (j : ℝ) := eq_sub_of_add_eq (by exact_mod_cast h₂)
  calc
    _ = (f * x) * y - (g * y) * x := by ring
    _ = _ := by
      rw [eq_sub_of_add_eq h₃, eq_sub_of_add_eq h₄, hx, hy]
      ring

lemma scaled {x y T i j : ℕ} {E f g : ℝ} (h : g < f)
    (hx : 3 * T ≤ 4 * x ∧ x ≤ T) (hy : 3 * T ≤ 4 * y ∧ y ≤ T)
    (hi : i < 100000) (hj : j < 100000) (hn : i ≠ j)
    (he : (f - g) * (x : ℝ) * y = E * ((i : ℝ) - j)) :
    |E| ≤ (f - g) * (T : ℝ)^2 ∧ (f - g) * (T : ℝ)^2 ≤ 200000 * |E| := by
  have hei : (f - g) * ((x : ℝ) * y) = |E| * |(i : ℝ) - j| := by
    rw [← abs_mul, ← he, abs_of_nonneg (by have := sub_pos.mpr h; positivity), mul_assoc]
  have hu : |(i : ℝ) - j| ≤ 100000 := by
    have h₁ : (i : ℝ) < 100000 := by exact_mod_cast hi
    have h₂ : (j : ℝ) < 100000 := by exact_mod_cast hj
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j]
  have hl : 1 ≤ |(i : ℝ) - j| := by
    rw [le_abs]
    rcases lt_or_gt_of_ne hn with h' | h'
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h'
      right; linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h'
      left; linarith
  have ht : (T : ℝ)^2 ≤ 2 * (x : ℝ) * y := by
    have h₁ : 3 * (T : ℝ) ≤ 4 * (x : ℝ) := by exact_mod_cast hx.1
    have h₂ : 3 * (T : ℝ) ≤ 4 * (y : ℝ) := by exact_mod_cast hy.1
    nlinarith only [mul_le_mul h₁ h₂ (by positivity) (by positivity), sq_nonneg (T : ℝ)]
  constructor
  · calc
      _ ≤ |E| * |(i : ℝ) - j| := le_mul_of_one_le_right (abs_nonneg _) hl
      _ = _ := hei.symm
      _ ≤ _ := by
        rw [sq]
        gcongr <;> first | exact hx.2 | exact hy.2
  · have h₁ := mul_le_mul_of_nonneg_left hu (abs_nonneg E)
    have h₂ := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h.le)
    linarith only [h₁, h₂, hei]

variable {A : Finset ℕ} {K : ℝ} {T x y : ℕ} {d u : ℕ → ℕ}

lemma unequal {b i j C : ℕ} (h₁ : x + b * i = C) (h₂ : y + b * j = C)
    (hi : i < 100000) (hj : j < 100000) (hb : b ≤ 100000) (hn : x ≠ y)
    (hx : Model A K x (d x) (u x)) (hy : Model A K y (d y) (u y))
    (hd : 10000000000 < d x) : freq d u x ≠ freq d u y := by
  intro he
  have dx : 0 < (d x : ℝ) := by exact_mod_cast (show 0 < d x by omega)
  have dy : 0 < (d y : ℝ) := by exact_mod_cast (show 0 < d y by have := hy.order; omega)
  have e : u x * d y = u y * d x := by
    exact_mod_cast (div_eq_div_iff dx.ne' dy.ne').mp he
  have hv : d x ∣ d y := hx.unit.symm.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_left ..)
  have hw := hv.trans hy.dvd
  have hx' := hx.dvd
  have hbi := Nat.mul_le_mul hb hi.le
  have hbj := Nat.mul_le_mul hb hj.le
  rcases lt_or_gt_of_ne hn with h | h
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hw hx')
    omega
  · have := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub hx' hw)
    omega

lemma sep {z : ℝ} (h : freq d u x < freq d u y)
    (hz : freq d u y - freq d u x ≤ z)
    (hx : Model A K x (d x) (u x)) (hy : Model A K y (d y) (u y))
    (hxT : x ≤ T) (hyT : y ≤ T) :
    3 * K * ((x / d x : ℕ) : ℝ) < z * (T : ℝ)^2 ∧
    3 * K * ((y / d y : ℕ) : ℝ) < z * (T : ℝ)^2 := by
  have dx : 0 < (d x : ℝ) := by exact_mod_cast (show 0 < d x by have := hx.order; omega)
  have dy : 0 < (d y : ℝ) := by exact_mod_cast (show 0 < d y by have := hy.order; omega)
  have e : u x * d y < u y * d x := by exact_mod_cast (div_lt_div_iff₀ dx dy).mp h
  have e' : (u x : ℝ) * d y + 1 ≤ (u y : ℝ) * d x := by exact_mod_cast e
  have he : 1 ≤ z * ((d x : ℝ) * d y) := by
    unfold freq at hz
    field_simp at hz
    linarith
  let q (m : ℕ) := ((m / d m : ℕ) : ℝ)
  have qx : 0 < q x := by
    unfold q
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hx.pos hx.dvd) (by have := hx.order; omega)
  have qy : 0 < q y := by
    unfold q
    exact_mod_cast Nat.div_pos (Nat.le_of_dvd hy.pos hy.dvd) (by have := hy.order; omega)
  have hn := (sub_pos.mpr h).trans_le hz
  have hq : q x * q y ≤ z * (T : ℝ)^2 := by
    have ex : (d x : ℝ) * q x = x := by unfold q; exact_mod_cast Nat.mul_div_cancel' hx.dvd
    have ey : (d y : ℝ) * q y = y := by unfold q; exact_mod_cast Nat.mul_div_cancel' hy.dvd
    calc
      _ ≤ z * ((d x : ℝ) * d y) * (q x * q y) := le_mul_of_one_le_left (by positivity) he
      _ = z * (((d x : ℝ) * q x) * ((d y : ℝ) * q y)) := by ring
      _ ≤ _ := by rw [ex, ey, sq]; gcongr
  constructor
  · rw [mul_comm]
    exact (mul_lt_mul_of_pos_left hy.large qx).trans_le hq
  · exact (mul_lt_mul_of_pos_right hx.large qy).trans_le hq

end IntervalCubes.Gap
