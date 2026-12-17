module

public import Gain55.Bounds
public import Gain55.Kernels

@[expose] public section

/-!
The exact form (9) of a prime shift, and the resulting upper bound on S_Q. A pair is
exceptional when both speeds fail divisibility by p^k. All other pairs of nonmultiples
of p^(k+1) have first level i = 1 in (8).
-/

open MeasureTheory Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

private theorem shift_unit_sum {p : ℕ} (hp : 0 < p) (k : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ unitSet p (k+1), f j) =
      (∑ j ∈ range (p^k*p), f j) - ∑ j ∈ range (p^k), f (p*j) := by
  have hj : (∑ j ∈ range (p^k), f (p*j)) = ∑ j ∈ range (p^(k+1)) with p ∣ j, f j := by
    have himg : (range (p^k)).image (p * ·) = {j ∈ range (p^(k+1)) | p ∣ j} := by
      ext j
      simp only [mem_image, mem_range, mem_filter, pow_succ']
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(Nat.mul_lt_mul_left hp).mpr hi, dvd_mul_right _ _⟩
      · rintro ⟨hj, i, rfl⟩
        exact ⟨i, (Nat.mul_lt_mul_left hp).mp hj, rfl⟩
    rw [← himg, sum_image fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp h]
  rw [hj, ← pow_succ, eq_sub_iff_add_eq, add_comm]
  exact sum_filter_add_sum_filter_not _ _ _

theorem shiftKernel_symm (p : ℕ) (x y : ℝ) : shiftKernel p x y = shiftKernel p y x := by
  unfold shiftKernel
  rw [abs_sub_comm, add_comm x y, mul_assoc, mul_assoc _ y x, mul_comm x y]

private theorem shift_relative (p : ℕ) (x y : ℝ) :
    relative p (x/2) (y/2) = shiftKernel p x y := by
  have ho (t : ℝ) : shiftD p |t| = shiftD p t := by
    have hphi (s : ℝ) : fractPhi (-s) = fractPhi s := variance_neg s
    rcases abs_choice t with h|h <;> rw [h]
    unfold shiftD
    rw [mul_neg, hphi, hphi]
  have h2 : |x-y|/2 = |y/2-x/2| := by rw [← sub_div, abs_div, abs_two, abs_sub_comm]
  unfold relative shiftKernel
  rw [h2, ho, ← add_div, show (p:ℝ)*(p-1)*(4*(x/2)*(y/2)) = p*(p-1)*x*y by ring]
  rfl

private theorem shift_oriented {p k v u : ℕ} {n : ℝ} (hn : 2 ≤ n) (hp : p.Prime)
    (hv : 0 < v) (hu : 0 < u) (hv' : ¬ p^(k+1) ∣ v) (hu' : ¬ p^(k+1) ∣ u) (hk : p^k ∣ u) :
    (∑ j ∈ unitSet p (k+1), cross v u (rad n) (((j:ℝ)/(p:ℝ)^(k+1) : ℝ) : UnitAddCircle)) =
      ((unitSet p (k+1)).card:ℝ) *
        (1 + shiftKernel p (pairingX n v u) (pairingY n v u)) / n^2 := by
  set g := v.gcd u
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hv
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have hn0 : (0:ℝ) < n := by linarith
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  obtain ⟨b, hb⟩ : g ∣ v := Nat.gcd_dvd_left _ _
  obtain ⟨a, ha⟩ : g ∣ u := Nat.gcd_dvd_right _ _
  obtain ⟨c, hc⟩ := hk
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hab : b.Coprime a := by
    have h := Nat.coprime_div_gcd_div_gcd hg
    rwa [show v / v.gcd u = b from Nat.div_eq_of_eq_mul_right hg hb,
      show u / v.gcd u = a from Nat.div_eq_of_eq_mul_right hg ha] at h
  have hcp : p.Coprime c := by
    refine hp.coprime_iff_not_dvd.mpr fun ⟨c', hc'⟩ => hu' ⟨c', ?_⟩
    rw [hc, hc']; ring
  have hbp : b.Coprime p := by
    refine (hp.coprime_iff_not_dvd.mpr fun ⟨b', hb'⟩ => ?_).symm
    obtain ⟨m, v', hpv, hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hv.ne' p hp.ne_one
    have hmk : m ≤ k := by
      by_contra! h
      exact hv' ((pow_dvd_pow p h).trans ⟨v', hm⟩)
    have hmg : p^m ∣ g :=
      Nat.dvd_gcd ⟨v', hm⟩ ((pow_dvd_pow p hmk).trans ⟨c, hc⟩)
    have h : p^m*p ∣ p^m*v' := by
      rw [← hm, hb, hb']
      exact Nat.mul_dvd_mul hmg (dvd_mul_right _ _)
    exact hpv (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos m) h)
  have hd : 0 < rad n := by unfold rad; positivity
  have hd' : rad n < 1/2 := by unfold rad; rw [div_lt_div_iff₀] <;> linarith
  have hrel : a*g = c*p^k := by rw [mul_comm a, ← ha, hc, mul_comm]
  have h₁ := full_shift ha0 hb0 hp.pos (pow_pos hp.pos k) hg hab hbp hcp hrel hd.le hd'
  have h₂ := full_shift ha0 hb0 one_pos (pow_pos hp.pos k) hg hab (Nat.coprime_one_right b)
    (Nat.coprime_one_left c) hrel hd.le hd'
  have hs := scaled_difference hp.two_le (show (0:ℝ) < a by exact_mod_cast ha0)
    (show (0:ℝ) < b by exact_mod_cast hb0) hd
  have hx : pairingX n v u = a/n := by
    unfold pairingX
    rw [show (u:ℝ) = g*a by exact_mod_cast ha]
    change _/(n*(g:ℝ)) = _
    field_simp
  have hy : pairingY n v u = b/n := by
    unfold pairingY
    rw [show (v:ℝ) = g*b by exact_mod_cast hb]
    change _/(n*(g:ℝ)) = _
    field_simp
  have hr : relative p (a*rad n) (b*rad n) =
      shiftKernel p (pairingX n v u) (pairingY n v u) := by
    rw [← shift_relative, hx, hy]
    unfold rad
    congr 1 <;> field_simp
  rw [← hr, units_size hp k, shift_unit_sum hp.pos, show v = b*g by rw [hb, mul_comm],
    show u = a*g by rw [ha, mul_comm]]
  rw [mul_one] at h₂
  have e₁ (j : ℕ) : (j:ℝ)/(p:ℝ)^(k+1) = j/(((p^k:ℕ):ℝ)*p) := by rw [pow_succ]; push_cast; rfl
  have e₂ (j : ℕ) : ((p*j:ℕ):ℝ)/(p:ℝ)^(k+1) = j/(((p^k:ℕ):ℝ)*((1:ℕ):ℝ)) := by
    rw [pow_succ]; push_cast; field_simp
  simp_rw [e₂, e₁]
  rw [h₁, h₂]
  change _ - (p:ℝ) * (4*rad n^2 + _) = _ at hs
  have h : gridFormula a b (p*rad n) - p*gridFormula a b (rad n) =
      1/n^2*p*(p-1)*(1 + relative p (a*rad n) (b*rad n)) := by
    rw [show 1/n^2 = 4*rad n^2 by unfold rad; field_simp; ring]
    exact hs
  push_cast
  rw [one_mul, div_one, eq_add_of_sub_eq h]
  field_simp
  ring

/-- Display (9): an average over unit shifts when the larger p-valuation is exactly k. -/
theorem shift_exact {p k v u : ℕ} {n : ℝ} (hn : 2 ≤ n) (hp : p.Prime) (hv : 0 < v) (hu : 0 < u)
    (hv' : ¬ p^(k+1) ∣ v) (hu' : ¬ p^(k+1) ∣ u) (hk : p^k ∣ v ∨ p^k ∣ u) :
    (∑ j ∈ unitSet p (k+1), cross v u (rad n) (((j:ℝ)/(p:ℝ)^(k+1) : ℝ) : UnitAddCircle)) =
      ((unitSet p (k+1)).card:ℝ) *
        (1 + shiftKernel p (pairingX n v u) (pairingY n v u)) / n^2 := by
  rcases hk with hk|hk
  · simp_rw [cross_symm v u]
    rw [shift_oriented hn hp hu hv hu' hv' hk, (pairing_swap n v u).1, (pairing_swap n v u).2,
      shiftKernel_symm]
  · exact shift_oriented hn hp hv hu hv' hu' hk

/-- The sum of the shift kernel over the ordered pairs in W which are not exceptional. -/
def regularShift (n : ℝ) (V : Finset ℕ) (p k : ℕ) : ℝ :=
  (∑ v ∈ exc (p^(k+1)) V, ∑ w ∈ exc (p^(k+1)) V, if p^k ∣ v ∨ p^k ∣ w then
    shiftKernel p (pairingX n v w) (pairingY n v w) else 0)/n^2

variable {n : ℝ} {V : Finset ℕ} {p : ℕ}

/-- The nonmultiples of p^k are among those of p^(k+1). -/
theorem exc_pow_subset (V : Finset ℕ) (p k : ℕ) : exc (p^k) V ⊆ exc (p^(k+1)) V :=
  fun _ hv => mem_filter.mpr ⟨(mem_filter.mp hv).1,
    fun h => (mem_filter.mp hv).2 ((pow_dvd_pow p k.le_succ).trans h)⟩

/-- A double sum over W which is constant on the exceptional pairs. -/
theorem sum_exceptional (V : Finset ℕ) (p k : ℕ) (f : ℕ → ℕ → ℝ) (c : ℝ) :
    (∑ v ∈ exc (p^(k+1)) V, ∑ w ∈ exc (p^(k+1)) V, if p^k ∣ v ∨ p^k ∣ w then f v w else c) =
      (∑ v ∈ exc (p^(k+1)) V, ∑ w ∈ exc (p^(k+1)) V, if p^k ∣ v ∨ p^k ∣ w then f v w else 0) +
        c*((exc (p^k) V).card:ℝ)^2 := by
  have h : c*((exc (p^k) V).card:ℝ)^2 = ∑ v ∈ exc (p^(k+1)) V, ∑ w ∈ exc (p^(k+1)) V,
      if p^k ∣ v ∨ p^k ∣ w then 0 else c := by
    have hs : ∀ g : ℕ → ℝ, (∑ v ∈ exc (p^(k+1)) V, if p^k ∣ v then 0 else g v) =
        ∑ v ∈ exc (p^k) V, g v := fun g => by
      rw [← sum_subset (exc_pow_subset V p k) fun v hv hv' => ite_eq_left (by_contra fun h =>
        hv' (mem_filter.mpr ⟨(mem_filter.mp hv).1, h⟩))]
      exact sum_congr rfl fun v hv => ite_eq_right (mem_filter.mp hv).2
    have hi (v w : ℕ) : (if p^k ∣ v ∨ p^k ∣ w then 0 else c) =
        if p^k ∣ v then 0 else if p^k ∣ w then 0 else c := by split_ifs <;> tauto
    simp_rw [hi]
    have hz (v : ℕ) : (∑ w ∈ exc (p^(k+1)) V, if p^k ∣ v then 0 else if p^k ∣ w then 0 else c) =
        if p^k ∣ v then 0 else ∑ w ∈ exc (p^k) V, c := by
      split_ifs
      · exact sum_const_zero
      · exact hs _
    simp_rw [hz]
    rw [hs]
    simp only [sum_const, nsmul_eq_mul]
    ring
  rw [h, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun w _ => by split_ifs <;> ring

/-- (8) on exceptional pairs and (9) on all other pairs. -/
theorem Almost.shift_regular (H : Almost n V) (hp : p.Prime) (k : ℕ) :
    S n V p (k+1) ≤ (fracN n (exc (p^(k+1)) V))^2 +
      (fracN n (exc (p^k) V))^2/((p:ℝ)-1) + regularShift n V p k := by
  set W := exc (p^(k+1)) V
  set I := unitSet p (k+1)
  have hn : 2 ≤ n := by linarith [H.large]
  have hw (v) (hv : v ∈ W) : 0 < v ∧ ¬ p^(k+1) ∣ v :=
    ⟨H.pos v (mem_filter.mp hv).1, (mem_filter.mp hv).2⟩
  have hpair (v) (hv : v ∈ W) (u) (hu : u ∈ W) :
      (∑ j ∈ I, av (arc n v * shift (offset p (k+1) j) (arc n u))) ≤
        I.card * ((1 + if p^k ∣ v ∨ p^k ∣ u then
          shiftKernel p (pairingX n v u) (pairingY n v u) else 1/((p:ℝ)-1))/n^2) := by
    simp_rw [av_arc_mul]
    split_ifs with h
    · rw [← mul_div_assoc]
      exact (shift_exact hn hp (hw v hv).1 (hw u hu).1 (hw v hv).2 (hw u hu).2 h).le
    · rw [← mul_div_assoc]
      refine (H.shift_bound p _ v u hp (Nat.succ_pos k) (hw v hv).1 (hw u hu).1
        (hw v hv).2 (hw u hu).2).trans ?_
      gcongr
      exact min_le_left _ _
  rw [S, div_le_iff₀ (units_pos hp k)]
  calc (∑ j ∈ I, av (X n W * shift (offset p (k+1) j) (X n W)))
      ≤ ∑ v ∈ W, ∑ u ∈ W, I.card * ((1 + if p^k ∣ v ∨ p^k ∣ u then
          shiftKernel p (pairingX n v u) (pairingY n v u) else 1/((p:ℝ)-1))/n^2) := by
        simp only [X, map_sum, sum_mul, mul_sum]
        rw [sum_comm]
        refine (sum_le_sum fun u hu => ?_).trans_eq sum_comm
        rw [sum_comm]
        exact sum_le_sum fun v hv => hpair v hv u hu
    _ = _ := by
        simp_rw [← mul_sum, ← sum_div, sum_add_distrib]
        rw [sum_exceptional]
        simp only [sum_const, nsmul_eq_mul, mul_one]
        unfold regularShift fracN
        ring

end LonelyRunner.Gain55
