module

public import DoubleGap.Grid

@[expose] public section

/-! A lower bound on dilation gain, including all multiplicity layers. -/

open MeasureTheory Set
noncomputable section
namespace LonelyRunner.DoubleGap

local notation "φ" => sawtoothVariance

theorem scaled_difference {s : ℕ} (hs : 2 ≤ s) {a b d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    4*((s:ℝ)*d)^2 + (φ ((b+a)*(s*d)) - φ ((b-a)*(s*d)))/(a*b) -
      s * (4*d^2 + (φ ((b+a)*d)-φ ((b-a)*d))/(a*b)) =
    4*d^2*s*(s-1)*(1 + relative s (a*d) (b*d)) := by
  have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
  have hs1 : (0:ℝ) < s-1 := by linarith
  have hs0 : (0:ℝ) < s := by linarith
  rw [mul_left_comm (b+a) (s:ℝ) d, mul_left_comm (b-a) (s:ℝ) d,
    sub_mul b a, add_mul b a, add_comm (b*d) (a*d)]
  unfold relative ripple
  field_simp
  ring

private theorem expansion_radii {n : ℝ} {s : ℕ} (hn : 24 ≤ n) (hs : s=2 ∨ s=3) :
    0 < rad n ∧ rad n < 1/2 ∧ (1:ℝ) < s ∧ s*rad n < 1/2 := by
  have hl : (24:ℝ) ≤ n := by exact_mod_cast hn
  unfold rad
  rcases hs with rfl|rfl <;> push_cast <;> refine ⟨by positivity, ?_, by norm_num, ?_⟩ <;>
    field_simp <;> linarith

theorem pair_growth {n : ℝ} {s v u : ℕ} (hn : 24 ≤ n) (hs : s=2 ∨ s=3) (hu : 0 < u) (huv : u < v) :
    volume.real (badArc v (s*rad n) ∩ badArc u (s*rad n)) -
      s * volume.real (badArc v (rad n) ∩ badArc u (rad n)) ≤
    s*((s:ℝ)-1)/(n:ℝ)^2 * (1 + eps n s v u) := by
  obtain ⟨hd, hd', hs1, hsd⟩ := expansion_radii hn hs
  have hv := hu.trans huv
  have hg : 0 < u.gcd v := Nat.gcd_pos_of_pos_left _ hu
  have hg' : (0:ℝ) < u.gcd v := by exact_mod_cast hg
  have hs0 : (0:ℝ) < s := by linarith
  have hs2 : 2 ≤ s := by omega
  have he := scaled_difference hs2 (div_pos (show (0:ℝ) < u by exact_mod_cast hu) hg')
    (div_pos (show (0:ℝ) < v by exact_mod_cast hv) hg') hd
  rw [pair_overlap hu huv.le (by positivity) hsd, pair_overlap hu huv.le hd.le hd']
  rw [Nat.cast_div (Nat.gcd_dvd_left _ _) hg'.ne', Nat.cast_div (Nat.gcd_dvd_right _ _) hg'.ne', he]
  have hh : 4*rad n^2*s*((s:ℝ)-1) = s*((s:ℝ)-1)/(n:ℝ)^2 := by
    unfold rad; field_simp; ring
  rw [hh, Nat.gcd_comm u v]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (relative_le_eps (by linarith) hs hv hu))
    (div_nonneg (mul_nonneg hs0.le (by linarith)) (sq_nonneg _))

private theorem symm_sum {F : Finset ℕ} {f : ℕ → ℕ → ℝ}
    (hsym : ∀ v ∈ F, ∀ u ∈ F, f v u = f u v) (hdiag : ∀ v ∈ F, 0 ≤ f v v) :
    2 * (∑ v ∈ F, ∑ u ∈ F.filter (· < v), f v u) ≤ ∑ v ∈ F, ∑ u ∈ F, f v u := by
  simp_rw [Finset.sum_filter]
  rw [two_mul]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun u hu => ?_
  rcases lt_trichotomy u v with h|h|h
  · simp [h,not_lt_of_ge h.le]
  · subst u; simpa using hdiag v hv
  · simp [h,not_lt_of_ge h.le, hsym v hv u hu]

theorem sum_growth {n : ℝ} {s : ℕ} {F : Finset ℕ} (hn : 24 ≤ n) (hs : s=2 ∨ s=3) (hp : posSpeeds F) :
    pairMass F (s*rad n) - (s:ℝ)*pairMass F (rad n) ≤
      ((s:ℝ)-1)*(s/2)*((fracN n F)^2 + (∑ v ∈ F, ∑ u ∈ F, eps n s v u)/(n:ℝ)^2) := by
  have hs1 := (expansion_radii hn hs).2.2.1
  let C := s*((s:ℝ)-1)/(n:ℝ)^2
  have hc : 0 ≤ C := div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have hsym := symm_sum (F := F) (f := fun v u => 1 + eps n s v u)
    (fun v hv u hu => congrArg (1+·) (eps_swap (by linarith) hs (hp v hv) (hp u hu)))
    (fun v _ => by
      unfold eps
      split
      · exact add_nonneg zero_le_one (le_max_left _ _)
      · unfold err; simp)
  have h0 : pairMass F (s*rad n) - (s:ℝ)*pairMass F (rad n) ≤
      C * (∑ v ∈ F, ∑ u ∈ F.filter (· < v), (1 + eps n s v u)) := by
    unfold pairMass
    simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro v _
    apply Finset.sum_le_sum
    intro u hu
    obtain ⟨hu,huv⟩ := Finset.mem_filter.mp hu
    exact pair_growth hn hs (hp u hu) huv
  have hh : (∑ v ∈ F, ∑ u ∈ F, (1 + eps n s v u)) =
      (F.card:ℝ)^2 + ∑ v ∈ F, ∑ u ∈ F, eps n s v u := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sq]
  rw [hh] at hsym
  have hi : ((s:ℝ)-1)*(s/2)*((fracN n F)^2 + (∑ v ∈ F, ∑ u ∈ F, eps n s v u)/(n:ℝ)^2) =
      C / 2 * ((F.card:ℝ)^2 + ∑ v ∈ F, ∑ u ∈ F, eps n s v u) := by
    unfold C fracN; field_simp
  rw [hi]
  nlinarith only [h0, mul_le_mul_of_nonneg_left hsym hc]

theorem lower_gain {n : ℝ} {s : ℕ} {F : Finset ℕ} (hn : 24 ≤ n) (hs : s=2 ∨ s=3) (hp : posSpeeds F) :
    fracN n F - excess n F -
      s/2*((fracN n F)^2 + (∑ v ∈ F, ∑ u ∈ F, eps n s v u)/(n:ℝ)^2) ≤
    (holes n F - volume.real (uncovered F (s*rad n))) / ((s:ℝ)-1) := by
  obtain ⟨hd, hd', hs1, hsd⟩ := expansion_radii hn hs
  have hg := Finset.sum_le_sum (s := Finset.range F.card)
    (fun k _ => excessMass_dilation F hp (k+2) hd.le hs1.le hsd.le)
  rw [← Finset.mul_sum, eq_sub_of_add_eq' (pairMass_excess F (rad n)).symm,
    eq_sub_of_add_eq' (pairMass_excess F (s*rad n)).symm] at hg
  have h₁ := excessMass_one F hp hd.le hd'.le
  have h₂ := excessMass_one F hp (by positivity) hsd.le
  have hf : fracN n F = 2*rad n*F.card := by unfold fracN rad; field_simp
  rw [le_div_iff₀ (by linarith : (0:ℝ) < s-1)]
  unfold holes excess
  have hu := sum_growth hn hs hp
  rw [hf] at hu ⊢
  linarith only [hg,h₁,h₂,hu]

theorem obtainShell {n : ℝ} {V : Finset ℕ} (hn : 24 ≤ n) (hp : posSpeeds V)
    (hG : GainBound n V) : shellBound n V := by
  intro F U hV hFU hU
  have hpF : posSpeeds F := fun v hv => hp v (hV ▸ Finset.mem_union_left U hv)
  have hl := (lower_gain hn (s := 2) (Or.inl rfl) hpF).trans (hG 2 F U (Or.inl rfl) hV hFU hU)
  have hdis : Disjoint F U := Finset.disjoint_left.mpr fun v hv hu => (hFU v hv v hu).false
  have hsum : F.card + U.card = V.card := by rw [← Finset.card_union_of_disjoint hdis, hV]
  have hrc : (F.card:ℝ) + U.card = V.card := by exact_mod_cast hsum
  have htot : (∑ v ∈ F, ∑ u ∈ U, (1 - (u:ℝ)/v + shellLoss n 2 v u)) / n^2 +
      (∑ v ∈ F, ∑ u ∈ U, (1 + (u:ℝ)/v - shellLoss n 2 v u)) / n^2 =
      2*fracN n F*(fracN n V-fracN n F) := by
    rw [← add_div]
    simp_rw [← Finset.sum_add_distrib,
      show ∀ a b : ℝ, 1 - a + b + (1 + a - b) = 2 by intros; ring]
    rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, eq_sub_of_add_eq' hrc]
    unfold fracN
    field_simp
  have he : excess n V = fracN n V - 1 + holes n V := by
    have h := expansion_radii hn (s:=2) (Or.inl rfl)
    rw [excess, excessMass_one V hp h.1.le h.2.1.le]
    unfold holes rad fracN
    ring
  rw [he,show ∀ a : ℝ, a / (2*n^2) = a / n^2 / 2 by intro a; ring] at hl
  norm_num only [Nat.cast_ofNat, div_one, one_mul] at hl
  rw [mul_div_assoc (2:ℝ)]
  linarith only [htot,hl]

end LonelyRunner.DoubleGap
