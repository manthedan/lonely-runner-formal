module

public import CoprimeThirds.Definitions

/-! # Reciprocal-square estimates at odd factors -/

@[expose] public section

namespace CoprimeThirds
open Finset

private lemma reciprocal_step {p : ℝ} (hp : 3 ≤ p) :
    (1 / p)^2 + 1 / (2 * (p + 1)) ≤ 1 / (2 * (p - 1)) := by
  have hp₀ : 0 < p := by linarith
  have hp₁ : 0 < p - 1 := by linarith
  field_simp
  linarith

/-- Telescoping along the progression of odd integers, with gaps allowed. -/
lemma variance_lt {P : Finset ℕ} {q : ℕ} (hq : 3 ≤ q) (ho : Odd q)
    (hP : ∀ p ∈ P, Odd p ∧ q ≤ p) :
    (∑ p ∈ P, (1 / (p : ℝ))^2) < 1 / (2*((q:ℝ)-1)) := by
  induction P using Finset.strongInductionOn generalizing q with
  | _ P ih =>
    have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
    obtain h | h := P.eq_empty_or_nonempty
    · rw [h, sum_empty]
      exact div_pos (by norm_num) (by linarith)
    let p := P.min' h
    have hmem : p ∈ P := P.min'_mem h
    obtain ⟨hop, hp⟩ := hP p hmem
    have hpr : (q : ℝ) ≤ p := by exact_mod_cast hp
    have hrest : ∀ r ∈ P.erase p, Odd r ∧ p+2 ≤ r := by
      intro r hr
      obtain ⟨hne, hmem'⟩ := mem_erase.mp hr
      have hle : p ≤ r := P.min'_le _ hmem'
      have hor := (hP r hmem').1
      refine ⟨hor, ?_⟩
      rw [Nat.odd_iff] at hop hor
      omega
    have htail := ih _ (erase_ssubset hmem) (by omega : 3 ≤ p+2)
      (hop.add_even (by decide)) hrest
    rw [Nat.cast_add, Nat.cast_ofNat, show (p : ℝ)+2-1 = p+1 by ring] at htail
    rw [← add_sum_erase P _ hmem]
    exact (add_lt_add_right htail _).trans_le ((reciprocal_step (hqr.trans hpr)).trans
      (one_div_le_one_div_of_le (by linarith) (by linarith)))

lemma variance_le {P : Finset ℕ} {q : ℕ} (hq : 3 ≤ q) (ho : Odd q)
    (hP : ∀ p ∈ P, Odd p ∧ q ≤ p) :
    (∑ p ∈ P, (1 / (p : ℝ))^2) ≤ 1 / (2*((q:ℝ)-1)) :=
  (variance_lt hq ho hP).le

private lemma quadratic_bound {q m : ℝ} (hq : 5 ≤ q) :
    1 / (2 * (q-1)) + (1 - 1 / (2 * (q-1))) * m - (3*q+1)/6 * m^2 ≤ 1 / q := by
  let A := 1 / (2 * (q-1))
  let b := (3*q+1)/6
  have hb : 0 < b := by unfold b; linarith
  have hq₀ : 0 < q := by linarith
  have hq₁ : 0 < q-1 := by linarith
  have hd : (1-A)^2 ≤ 4*b*(1/q-A) := by
    unfold A b
    field_simp
    nlinarith [mul_nonneg (by linarith : 0 ≤ q - 4) hq₀.le]
  change A + (1-A) * m - b * m^2 ≤ 1 / q
  apply le_of_mul_le_mul_left _ hb
  nlinarith only [hd, sq_nonneg (2*b*m - (1-A))]

lemma core_algebra {q : ℕ} {m V : ℝ} (hq : 3 ≤ q) (ho : Odd q) (hm : 0 < m)
    (hms : m ≤ 1/(q:ℝ)) (hv : V + m^2 ≤ 1/(2*((q:ℝ)-1))) :
    m + (1-m)*V - ((q:ℝ)-1)*m^2/2 ≤ 1/(q:ℝ) := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hm3 := hms.trans (one_div_le_one_div_of_le (by norm_num) hqr)
  have hbound := mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 1-m)
  have hcube := mul_le_mul_of_nonneg_right hm3 (sq_nonneg m)
  rcases eq_or_ne q 3 with he | he
  · subst q
    norm_num at hbound ⊢
    by_cases h : m ≤ 1/4
    · nlinarith only [hbound, mul_le_mul_of_nonneg_right h (sq_nonneg m), sq_nonneg (m-3/14)]
    · nlinarith only [hbound, hcube, sq_nonneg (m-1/4), h]
  · rw [Nat.odd_iff] at ho
    have h5 : (5 : ℝ) ≤ q := by exact_mod_cast (show 5 ≤ q by omega)
    linarith only [hbound, hcube, quadratic_bound (m := m) h5]

lemma core_algebra_lt {q : ℕ} {m V : ℝ} (hq : 3 ≤ q) (ho : Odd q) (hm : 0 < m)
    (hms : m ≤ 1/(q:ℝ)) (hv : V + m^2 < 1/(2*((q:ℝ)-1))) :
    m + (1-m)*V - ((q:ℝ)-1)*m^2/2 < 1/(q:ℝ) := by
  have hqr : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hm3 := hms.trans (one_div_le_one_div_of_le (by norm_num) hqr)
  have hlt : V < 1/(2*((q:ℝ)-1)) - m^2 := by linarith
  exact lt_of_lt_of_le
    (sub_lt_sub_right (add_lt_add_right
      (mul_lt_mul_of_pos_left hlt (by linarith : 0 < 1-m)) m) _)
    (core_algebra hq ho hm hms (by linarith))

end CoprimeThirds
