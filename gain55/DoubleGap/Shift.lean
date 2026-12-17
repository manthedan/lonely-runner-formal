module

public import DoubleGap.ShiftMeasure
public import DoubleGap.Expansion

@[expose] public section

/-!
For a prime power, a sum over unit shifts is the difference of the two
successive full-grid sums. Their two radii give exactly the same correction
as in the geometric expansion.
-/
open MeasureTheory
noncomputable section
namespace LonelyRunner.DoubleGap

private theorem unit_diff {p h r k : ℕ} (hp : 0 < p) (hQ : p^h = r*(p*k)) (f : ℕ → ℝ) :
    (∑ j ∈ unitSet p h, f j) =
    (∑ j ∈ Finset.range (r*(p*k)), f j) - ∑ j ∈ Finset.range (r*k), f (p*j) := by
  have hj : (∑ j ∈ Finset.range (r*k), f (p*j)) =
      ∑ j ∈ (Finset.range (p^h)).filter (fun j => p ∣ j), f j := by
    have hs : p^h = p*(r*k) := by rw [hQ]; ring
    apply Finset.sum_bij (fun j _ => p*j)
    · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (hs ▸ (Nat.mul_lt_mul_left hp).mpr (Finset.mem_range.mp hj)),dvd_mul_right _ _⟩
    · intro _ _ _ _ h; exact Nat.mul_left_cancel hp h
    · intro j hj
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hj
      obtain ⟨i,rfl⟩ := h₂
      exact ⟨i, Finset.mem_range.mpr ((Nat.mul_lt_mul_left hp).mp
        (by rw [← hs]; exact Finset.mem_range.mp h₁)), rfl⟩
    · intro _ _; rfl
  rw [hj, ← hQ, eq_sub_iff_add_eq, add_comm]
  exact Finset.sum_filter_add_sum_filter_not _ _ _

private theorem unit_card {p h r k : ℕ} (hp : 0 < p) (hQ : p^h = r*(p*k)) :
    ((unitSet p h).card:ℝ) = r*k*((p:ℝ)-1) := by
  have hh := unit_diff hp hQ (fun _ => 1)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range, Nat.cast_mul] at hh
  rw [hh]; ring

private theorem unit_equality {p h a b g r k c : ℕ} (hp : p.Prime) (hQ : p^h = r*(p*k))
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hr : 0 < r) (hk : 0 < k)
    (hab : b.Coprime a) (hbk : b.Coprime (p*k)) (hck : (p*k).Coprime c)
    (hrel : a*g = c*r) {d : ℝ} (hd : 0 < d) (hd' : d < 1/2) :
    (∑ j ∈ unitSet p h, cross (b*g) (a*g) d (((j:ℝ)/(p:ℝ)^h : ℝ) : UnitAddCircle)) =
      ((unitSet p h).card:ℝ) * (4*d^2) * (1 + relative p (a*(k*d)) (b*(k*d))) := by
  have hp0 := hp.pos
  have hp' : (0:ℝ) < p := by exact_mod_cast hp0
  have hreal : (p:ℝ)^h = r*(p*(k:ℝ)) := by exact_mod_cast hQ
  rw [unit_diff hp0 hQ, unit_card hp0 hQ]
  simp_rw [hreal, Nat.cast_mul, show ∀ j : ℕ, (p:ℝ)*j/(r*(p*(k:ℝ))) = j/((r:ℝ)*k) by
    intro j; field_simp]
  have hfull := full_shift ha hb (mul_pos hp0 hk) hr hg hab hbk hck hrel hd.le hd'
  rw [Nat.cast_mul] at hfull
  rw [hfull,
    full_shift ha hb hk hr hg hab (hbk.of_dvd_right (dvd_mul_left _ _))
      (hck.of_dvd_left (dvd_mul_left _ _)) hrel hd.le hd']
  have hh : gridFormula a b (p*(k*d)) - p*gridFormula a b (k*d) =
      4*(k*d)^2*p*((p:ℝ)-1)*(1 + relative p (a*(k*d)) (b*(k*d))) :=
    scaled_difference hp.two_le (by positivity) (by positivity) (by positivity)
  rw [mul_assoc (p:ℝ) (k:ℝ) d]
  field_simp
  linear_combination (norm := ring_nf) hh

private theorem unit_params {p h u b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) (hu : ¬ p^h ∣ u) :
    ∃ r k c : ℕ, p^h = r*(p*k) ∧ u = c*r ∧ 0 < r ∧ 0 < k ∧
      b.Coprime (p*k) ∧ (p*k).Coprime c := by
  let Q := p^h
  let r := Q.gcd u
  have hQ : 0 < Q := pow_pos hp.pos h
  have hr : 0 < r := Nat.gcd_pos_of_pos_left _ hQ
  have hrQ : r ∣ Q := Nat.gcd_dvd_left _ _
  have hru : r ∣ u := Nat.gcd_dvd_right _ _
  have hs : Q = r*(Q/r) := (Nat.mul_div_cancel' hrQ).symm
  have hkQ := Nat.div_dvd_of_dvd hrQ
  have hk : 0 < Q/r := Nat.div_pos (Nat.le_of_dvd hQ hrQ) hr
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow hp).mp (show Q/r ∣ p^h from hkQ)
  cases m with
  | zero =>
    rw [Nat.pow_zero] at hm
    rw [hm, mul_one] at hs
    exact (hu (show Q ∣ u by rwa [hs])).elim
  | succ m =>
    rw [Nat.pow_succ'] at hm
    refine ⟨r,p^m,u/r,hs.trans (by rw [hm]),(Nat.div_mul_cancel hru).symm,hr,
      pow_pos hp.pos m, ?_, ?_⟩
    · rw [← hm]
      exact (((hp.coprime_iff_not_dvd.mpr hb).symm).pow_right h).of_dvd_right hkQ
    · rw [← hm]
      exact Nat.coprime_div_gcd_div_gcd hr

private theorem unit_oriented {p h a b g : ℕ} {n : ℝ} (hn : 2 ≤ n) (hp : p.Prime)
    (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hab : b.Coprime a)
    (hb' : ¬ p ∣ b) (hu : ¬ p^h ∣ a*g) :
    (∑ j ∈ unitSet p h, cross (b*g) (a*g) (rad n) (((j:ℝ)/(p:ℝ)^h : ℝ) : UnitAddCircle)) ≤
    ((unitSet p h).card:ℝ) * (1 + min (1/((p:ℝ)-1)) (err (b*g) (a*g))) / (n:ℝ)^2 := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < rad n := by unfold rad; positivity
  have hd' : rad n < 1/2 := by unfold rad; field_simp; linarith
  obtain ⟨r,k,c,hQ,hrel,hr,hk,hbk,hck⟩ := unit_params hp hb' hu
  rw [unit_equality hp hQ ha hb hg hr hk hab hbk hck hrel hd hd']
  have hcap := relative_cap hp.two_le (show 0 < a*(k*rad n) by positivity)
    (show 0 < b*(k*rad n) by positivity)
  have he : (b*(k*rad n) - a*(k*rad n))^2 / (4*(a*(k*rad n))*(b*(k*rad n))) =
      err (b*g) (a*g) := by
    unfold err
    push_cast
    field_simp
  rw [he] at hcap
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hcap) (by positivity :
      0 ≤ ((unitSet p h).card:ℝ) * (4*rad n^2))).trans (le_of_eq ?_)
  unfold rad; field_simp; ring

theorem shiftBound {n : ℝ} (hn : 2 ≤ n) : ShiftBound n := by
  intro p h v u hp _ hv hu hv' hu'
  let g := v.gcd u
  let b := v/g
  let a := u/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have hb : 0 < b := Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left _ _)) hg
  have ha : 0 < a := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_right _ _)) hg
  have hab : b.Coprime a := Nat.coprime_div_gcd_div_gcd hg
  have hvb : b*g = v := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hua : a*g = u := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  change (∑ j ∈ unitSet p h, cross v u (rad n) (((j:ℝ)/(p:ℝ)^h : ℝ) : UnitAddCircle)) ≤ _
  by_cases hpb : p ∣ b
  · have hpa : ¬ p ∣ a := fun hpa =>
      hp.not_dvd_one (hab.gcd_eq_one ▸ Nat.dvd_gcd hpb hpa)
    simp_rw [cross_symm v u, err_swap v u]
    have hle := unit_oriented hn hp hb ha hg hab.symm hpa (h := h) (by rwa [hvb])
    rwa [hua, hvb] at hle
  · have hle := unit_oriented hn hp ha hb hg hab hpb (h := h) (by rwa [hua])
    rwa [hua, hvb] at hle

end LonelyRunner.DoubleGap
