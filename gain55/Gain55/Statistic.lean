module

public import Gain55.Overlap

@[expose] public section

/-!
The shift statistic S of §4. The statements use the first positive power
p^(k+1) at any level k. The elementary grid identity is from DoubleGap.Shift.
-/

open MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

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

variable {n : ℝ} {V : Finset ℕ} {p : ℕ}

def S (n : ℝ) (V : Finset ℕ) (p h : ℕ) : ℝ :=
  (∑ j ∈ unitSet p h,
    av (X n (exc (p^h) V) * shift (offset p h j) (X n (exc (p^h) V)))) /
      (unitSet p h).card

theorem units_size (hp : p.Prime) (k : ℕ) :
    ((unitSet p (k+1)).card:ℝ) = (p:ℝ)^k * ((p:ℝ)-1) := by
  rw [unit_card (r:=p^k) (k:=1) hp.pos (by rw [pow_succ, mul_one])]
  simp

theorem units_pos (hp : p.Prime) (k : ℕ) :
    0 < ((unitSet p (k+1)).card:ℝ) := by
  have ht : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [units_size hp k]
  exact mul_pos (by positivity) (sub_pos.mpr ht)

theorem Almost.shift_lower (H : Almost n V) (hp : p.Prime) (k : ℕ) :
    fracN n (exc (p^(k+1)) V) - 0.055 + excess n (mult (p^(k+1)) V) - 2 * holes n V ≤
      S n V p (k+1) := by
  let Q := p^(k+1)
  let A := mult Q V
  let W := exc Q V
  let I := unitSet p (k+1)
  have hs : posSpeeds A := fun v hv => H.pos v (Finset.mem_filter.mp hv).1
  rw [S,le_div_iff₀ (units_pos hp k),mul_comm,← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  let z := offset p (k+1) j
  have hi := inv_cov n A z (fun _ h => offset_period hp (Finset.mem_filter.mp h).2)
  have ht : av (cov n V + shift z (cov n V) - 1 - cov n A) ≤
      av (X n W * shift z (X n W)) := by
    apply av_mono
    intro t
    simp only [sub_apply,add_apply,mul_apply,shift_apply,one_sf]
    have h₁ : cov n V t ≤ 1 := min_le_left _ _
    have h₂ : cov n V (t+z) ≤ 1 := min_le_left _ _
    have h₃ : cov n V t - cov n A t ≤ X n W t := diff_le n Q V t
    have h₄ : cov n V (t+z) - cov n A (t+z) ≤ X n W (t+z) := diff_le n Q V (t+z)
    rw [hi] at h₄
    rcases X_int n W (t+z) with h|h
    · rw [h,mul_zero]; linarith
    · linarith [le_mul_of_one_le_right (X_nn n W t) h]
  rw [map_sub,map_sub,map_add,av_one,av_shift,av_cov H.one H.pos,av_cov' H.one hs] at ht
  change fracN n W - _ + excess n A - _ ≤ av (X n W * shift z (X n W))
  have he : fracN n A + fracN n W = fracN n V := split_frac n Q V
  linarith [H.mass]

theorem Almost.shift_retained (H : Almost n V) (hp : p.Prime) (k : ℕ) :
    let A := mult (p^(k+1)) V
    let C := charge n V A
    let q := fracN n A
    let W := exc (p^(k+1)) V
    fracN n W + 0.055 - min (2*C + 2*J n V) (C + 2*J n V + p*q/(4*((p:ℝ)-1))) -
      4*holes n V ≤ S n V p (k+1) := by
  intro A C q W
  let Q := p^(k+1)
  let I := unitSet p (k+1)
  let F := overlap n V Q
  let D := fun j => av F - av (F * shift (offset p (k+1) j) F)
  have hI : 0 < (I.card:ℝ) := units_pos hp k
  have h₁ : (∑ j ∈ I, D j) ≤ I.card * C := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    apply Finset.sum_le_sum
    intro j _
    have hn : 0 ≤ av (F * shift (offset p (k+1) j) F) :=
      av_nn fun t => mul_nonneg (overlap_range n V Q t).1
        (overlap_range n V Q (t + offset p (k+1) j)).1
    exact (sub_le_self _ hn).trans (overlap_charge n V Q)
  have h₂ : (∑ j ∈ I, D j) ≤ I.card * (p*q/(4*((p:ℝ)-1))) := by
    have hi (j) (t) : cov n A (t + offset p (k+1) j) = cov n A t :=
      inv_cov n A _ (fun _ h => offset_period hp (Finset.mem_filter.mp h).2) t
    have hb : av (cov n A) ≤ q := (av_mono (cov_le n A)).trans_eq
      (av_X H.one (fun v h => H.pos v (Finset.mem_filter.mp h).1))
    have ht := grid_quarter hp (k+1) (F:=F) hi (cov_int n A)
      (fun t => ⟨(overlap_range n V Q t).1,(overlap_range n V Q t).2.1⟩)
    apply ht.trans
    have hc : (I.card:ℝ) = (p:ℝ)^k * ((p:ℝ)-1) := units_size hp k
    have hp' : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb
      (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    rw [hc, Nat.cast_pow, pow_succ]
    have h₀ := sub_pos.mpr hp'
    field_simp
  have ht : I.card * av (score n V Q) - (∑ j ∈ I, D j) ≤
      ∑ j ∈ I, av (X n W * shift (offset p (k+1) j) (X n W)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum (fun _ _ => score_integral n V Q
      (fun _ h => offset_period hp h))
  have hsc := mul_le_mul_of_nonneg_left (H.score_bound Q) hI.le
  change (I.card:ℝ) * (fracN n W + _ - C - _ - _) ≤ _ at hsc
  rw [S,le_div_iff₀ hI]
  change _ * (I.card:ℝ) ≤ ∑ j ∈ I, av (X n W * shift (offset p (k+1) j) (X n W))
  apply le_trans _ ht
  rcases le_total (2*C + 2*J n V) (C + 2*J n V + p*q/(4*((p:ℝ)-1))) with h|h
  · rw [min_eq_left h]; linarith only [h₁,hsc]
  · rw [min_eq_right h]; linarith only [h₂,hsc]

end LonelyRunner.Gain55
