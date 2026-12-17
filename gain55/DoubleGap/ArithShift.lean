module

public import DoubleGap.ArithCore

@[expose] public section

/-! A single translation chosen by averaging, and a lower bound for weighted hits. -/

open MeasureTheory
noncomputable section
namespace LonelyRunner.DoubleGap.CommonShift

def WX (n : ℝ) (V : Finset ℕ) (w : ℕ → ℝ) : SF :=
  ∑ v ∈ V, w v • arc n v

def mass (n : ℝ) (V : Finset ℕ) (w : ℕ → ℝ) : ℝ := (∑ v ∈ V, w v) / n

theorem WX_one (n : ℝ) (V : Finset ℕ) : WX n V (fun _ => 1) = X n V := by
  simp [WX, X]

theorem mass_one (n : ℝ) (V : Finset ℕ) : mass n V (fun _ => 1) = fracN n V := by
  simp [mass, fracN]

theorem av_WX {n : ℝ} {V : Finset ℕ} (hn : 1 ≤ n) (hp : posSpeeds V) (w : ℕ → ℝ) :
    av (WX n V w) = mass n V w := by
  rw [WX, map_sum, mass, Finset.sum_div]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [map_smul, smul_eq_mul, av_arc hn (hp v hv)]
  ring

theorem WX_range {V : Finset ℕ} {w : ℕ → ℝ} (n : ℝ)
    (hw : ∀ v ∈ V, 0 ≤ w v ∧ w v ≤ 1) (t) : 0 ≤ WX n V w t ∧ WX n V w t ≤ X n V t := by
  simp only [WX, X, sf_sum_apply, smul_apply, smul_eq_mul]
  exact ⟨Finset.sum_nonneg fun v hv => mul_nonneg (hw v hv).1 (arc_nn n v t),
    Finset.sum_le_sum fun v hv => mul_le_of_le_one_left (arc_nn n v t) (hw v hv).2⟩

theorem av_WX_pair (n : ℝ) (V W : Finset ℕ) (f g : ℕ → ℝ) (z : UnitAddCircle) :
    av (WX n V f * shift z (WX n W g)) =
      ∑ v ∈ V, ∑ u ∈ W, (f v * g u) * av (arc n v * shift z (arc n u)) := by
  simp only [WX, map_sum, map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, smul_eq_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _

/-- A single shift can be chosen for any one weighted bilinear statistic. -/
theorem choose_shift {n : ℝ} {p h : ℕ} {V W : Finset ℕ} {f g : ℕ → ℝ}
    (hsh : ShiftBound n) (hp : p.Prime) (hh : 0 < h)
    (hv : ∀ v ∈ V, 0 < v ∧ ¬ p^h ∣ v ∧ 0 ≤ f v)
    (hu : ∀ u ∈ W, 0 < u ∧ ¬ p^h ∣ u ∧ 0 ≤ g u)
    (e : ℕ → ℕ → ℝ)
    (he : ∀ v u, min (1/((p:ℝ)-1)) (err v u) ≤ e v u) :
    ∃ z : UnitAddCircle, (∀ v : ℕ, p^h ∣ v → v • z = 0) ∧
      av (WX n V f * shift z (WX n W g)) ≤
      (∑ v ∈ V, ∑ u ∈ W, f v * g u * (1 + e v u)) / (n:ℝ)^2 := by
  let I := unitSet p h
  have hi : I.Nonempty := by
    exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (one_lt_pow₀ hp.one_lt hh.ne'),
      hp.not_dvd_one⟩⟩
  let B := (∑ v ∈ V, ∑ u ∈ W, f v * g u * (1 + e v u)) / (n:ℝ)^2
  have hs : (∑ j ∈ I, av (WX n V f * shift (offset p h j) (WX n W g))) ≤ ∑ _j ∈ I, B := by
    simp_rw [av_WX_pair]
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul]
    unfold B
    rw [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hvm
    rw [Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hum
    rw [← Finset.mul_sum]
    simp_rw [av_arc_mul]
    have bound := hsh p h v u hp hh (hv v hvm).1 (hu u hum).1
      (hv v hvm).2.1 (hu u hum).2.1
    have hfg : 0 ≤ f v * g u := mul_nonneg (hv v hvm).2.2 (hu u hum).2.2
    refine (mul_le_mul_of_nonneg_left bound hfg).trans ?_
    change _ ≤ (I.card:ℝ) * (f v * g u * (1 + e v u) / (n:ℝ)^2)
    calc
      _ ≤ f v * g u * (I.card * (1 + e v u) / (n:ℝ)^2) := by
        apply mul_le_mul_of_nonneg_left _ hfg
        apply div_le_div_of_nonneg_right _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_left (add_le_add_right (he v u) _) (by positivity)
      _ = _ := by ring
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le hi hs
  exact ⟨offset p h j, fun _ hq => offset_period hp hq, hj⟩

theorem choose_coarse {n : ℝ} {p h : ℕ} {V W : Finset ℕ}
    (hsh : ShiftBound n) (hp : p.Prime) (hh : 0 < h)
    (hv : ∀ v ∈ V, 0 < v ∧ ¬ p^h ∣ v)
    (hu : ∀ u ∈ W, 0 < u ∧ ¬ p^h ∣ u) :
    ∃ z : UnitAddCircle, (∀ v : ℕ, p^h ∣ v → v • z = 0) ∧
      av (X n V * shift z (X n W)) ≤
        (1+1/((p:ℝ)-1)) * fracN n V * fracN n W := by
  obtain ⟨z, hz, hle⟩ := choose_shift (V := V) (W := W)
    (f := fun _ => 1) (g := fun _ => 1) hsh hp hh
    (fun v h => ⟨(hv v h).1, (hv v h).2, zero_le_one⟩)
    (fun u h => ⟨(hu u h).1, (hu u h).2, zero_le_one⟩)
    (fun _ _ => 1/((p:ℝ)-1)) (fun _ _ => min_le_left _ _)
  rw [WX_one, WX_one] at hle
  refine ⟨z, hz, hle.trans_eq ?_⟩
  simp only [fracN, Finset.sum_const, nsmul_eq_mul]
  ring

/-- Test a weighted subset of the exceptional speeds at a translated point.
Each contribution lost at that point costs either an excess or a hole. -/
theorem lower_shift {n : ℝ} {Q : ℕ} {V U : Finset ℕ} {w : ℕ → ℝ} {z : UnitAddCircle}
    (hn : 1 ≤ n) (hp : posSpeeds V) (hu : U ⊆ exc Q V)
    (hw : ∀ v ∈ U, 0 ≤ w v ∧ w v ≤ 1) (hz : ∀ v : ℕ, Q ∣ v → v • z = 0) :
    mass n U w ≤ av (WX n U w * shift z (X n (exc Q V))) +
      excess n V + holes n V := by
  let W := exc Q V
  let F := WX n U w
  have hi (t) : X n (mult Q V) (t + z) = X n (mult Q V) t :=
    X_invariant n (fun v hv => hz v (Finset.mem_filter.mp hv).2) t
  have hpt : av F ≤ av (F * shift z (X n W) + surplus n V + (1 - shift z (cov n V))) := by
    apply av_mono
    intro t
    simp only [sub_apply, add_apply, mul_apply, shift_apply, one_sf]
    have hx : cov n V (t + z) ≤ 1 := min_le_left _ _
    rcases X_int n W (t+z) with h | h
    · have h1 := cov_le n V (t+z)
      have h2 : cov n V t ≤ 1 := min_le_left _ _
      have h3 := split_X n Q V t
      have h4 := split_X n Q V (t+z)
      rw [hi] at h4
      have h5 : F t ≤ X n W t := (WX_range n hw t).2.trans (X_mono n hu t)
      rw [h,mul_zero,surplus,sub_apply]
      unfold W at *
      linarith
    · have hm := le_mul_of_one_le_right (show 0 ≤ F t from (WX_range n hw t).1) h
      linarith [surplus_nn n V t]
  have hU : posSpeeds U := fun v hv => hp v (Finset.mem_filter.mp (hu hv)).1
  simp only [map_sub,map_add,av_shift,av_one,av_surplus,av_cov hn hp] at hpt
  unfold F W at hpt
  rw [av_WX hn hU] at hpt
  linarith

theorem prime_bound {p : ℕ} (hp : p.Prime) :
    1 + 1 / ((p : ℝ) - 1) ≤ 2 := by
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have : 1 / ((p:ℝ)-1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  linarith

theorem exc_dichotomy {n : ℝ} {p h : ℕ} {V : Finset ℕ}
    (hn : 1 ≤ n) (hc : fracN n V ≤ 1.02) (hv : posSpeeds V)
    (hD : holes n V ≤ 0.000001) (hsh : ShiftBound n) (hp : p.Prime) (hh : 0 < h) :
    fracN n (exc (p^h) V) ≤ 0.021 ∨ fracN n (mult (p^h) V) ≤ 1/(p:ℝ) + 0.041 := by
  let W := exc (p^h) V
  have hW (v) (hw : v ∈ W) : 0 < v ∧ ¬ p^h ∣ v := by
    exact ⟨hv v (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  obtain ⟨z, hz, hupper⟩ := choose_coarse hsh hp hh hW hW
  have hlow := lower_shift (w := fun _ => 1) hn hv (Finset.Subset.refl (exc (p^h) V))
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) hz
  rw [mass_one, WX_one] at hlow
  let a := fracN n W
  let c := 1+1/((p:ℝ)-1)
  have hineq : a - 0.020002 ≤ c * a * a := by
    change a ≤ av (X n W * shift z (X n W)) + excess n V + holes n V at hlow
    rw [excess_formula hn hv] at hlow
    change av (X n W * shift z (X n W)) ≤ c * a * a at hupper
    linarith
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hh1 : c * (1-1/(p:ℝ)) = 1 := by
    unfold c; field_simp; ring
  have hc2 : c ≤ 2 := prime_bound hp
  have hc0 : 0 < c := by unfold c; positivity
  have he := split_frac n (p^h) V
  by_cases h : a ≤ 0.021
  · exact Or.inl h
  right
  by_contra! hq
  have ht : 0 < 1-1/(p:ℝ)-0.021-a := by
    change fracN n (mult _ V) + a = fracN n V at he
    linarith
  have hs := mul_pos hc0 (mul_pos (sub_pos.mpr (lt_of_not_ge h)) ht)
  nlinarith only [hs, hineq, hc2, hh1, congrArg (fun x : ℝ => a*x) hh1]

end LonelyRunner.DoubleGap.CommonShift
