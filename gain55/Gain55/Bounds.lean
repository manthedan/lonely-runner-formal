module

public import Gain55.Statistic

@[expose] public section

/-!
The upper bound of (10), the overlap charge used in (17), and the
exceptional-power cap on the normalized count of prime multiples.
-/
open MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {p : ℕ}

theorem Almost.shift_upper (H : Almost n V) (hp : p.Prime) (k : ℕ) :
    S n V p (k+1) ≤ p / ((p:ℝ)-1) * (fracN n (exc (p^(k+1)) V))^2 := by
  let W := exc (p^(k+1)) V
  let I := unitSet p (k+1)
  let B := (I.card:ℝ) * (1+1/((p:ℝ)-1)) / n^2
  have hw (v) (hv : v ∈ W) : 0 < v ∧ ¬ p^(k+1) ∣ v :=
    ⟨H.pos v (Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
  have hpair (v) (hv : v ∈ W) (u) (hu : u ∈ W) :
      (∑ j ∈ I, av (arc n v * shift (offset p (k+1) j) (arc n u))) ≤ B := by
    simp_rw [av_arc_mul]
    refine (H.shift_bound p _ v u hp (Nat.succ_pos k) (hw v hv).1 (hw u hu).1
      (hw v hv).2 (hw u hu).2).trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) _)
      (Nat.cast_nonneg _)
  rw [S,div_le_iff₀ (units_pos hp k)]
  change (∑ j ∈ I, av (X n W * shift (offset p (k+1) j) (X n W))) ≤
    p / ((p:ℝ)-1) * (fracN n W)^2 * I.card
  apply le_trans (b:=∑ _v ∈ W, ∑ _u ∈ W, B)
  · simp only [X, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun u hu => hpair u hu v hv)
  · have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have ht : 1 + 1/((p:ℝ)-1) = p/((p:ℝ)-1) := by
      have h0 := sub_pos.mpr hp1
      field_simp
      ring
    simp only [B,Finset.sum_const,nsmul_eq_mul,fracN,ht]
    exact le_of_eq (by ring)

theorem Almost.mult_excess (H : Almost n V) (A : Finset ℕ) :
    max 0 (charge n V A - 0.055 + J n V - holes n V) ≤ excess n A := by
  have hd : 0 ≤ av (surplus n A) := av_nn (surplus_nn _ _)
  have h : av (X n A * multi n V) ≤ av (surplus n A + multi n V) := by
    apply av_mono
    intro t
    rw [mul_apply,add_apply]
    have hs := surplus_nn n A t
    have hi : cov n A t ≤ 1 := min_le_left _ _
    rcases multi_cases n V t with ⟨_,ht⟩|⟨_,ht⟩|⟨_,ht⟩
    · rw [ht,mul_zero,add_zero]; exact hs
    · rw [ht,mul_zero,add_zero]; exact hs
    · rw [ht,mul_one,surplus,sub_apply]; linarith
  have hm := H.J_bounds.2.2.1
  rw [third,map_sub,H.sur] at hm
  rw [map_add,av_surplus] at h
  rw [av_surplus] at hd
  exact max_le hd (by unfold charge; linarith)

theorem Almost.first_power (H : Almost n V) {G : ℕ} (HG : Core n V G)
    (hp : p.Prime) :
    ∃ k : ℕ, p^k ∣ G ∧ fracN n (exc (p^k) V) ≤ 0.063 ∧
      fracN n (mult (p^(k+1)) V) < 1/(p:ℝ) + 0.118 := by
  obtain ⟨k,hd,hk,hk'⟩ := HG.maximal p hp
  exact ⟨k,hd,hk,(H.dichotomy hp (Nat.succ_pos k)).resolve_left (not_le.mpr hk')⟩

end LonelyRunner.Gain55
