module

public import DoubleGap.Setup

@[expose] public section

/-! Simple functions and translations for the prime-power argument. -/

open MeasureTheory Set
noncomputable section
namespace LonelyRunner.DoubleGap.CommonShift

abbrev SF := SimpleFunc UnitAddCircle ℝ

def av : SF →ₗ[ℝ] ℝ where
  toFun f := ∫ t, f t
  map_add' f g := integral_add f.integrable_of_isFiniteMeasure g.integrable_of_isFiniteMeasure
  map_smul' c f := integral_smul c f

theorem av_mono {F G : SF} (h : ∀ t, F t ≤ G t) : av F ≤ av G :=
  integral_mono F.integrable_of_isFiniteMeasure G.integrable_of_isFiniteMeasure h

@[simp] theorem one_sf (t : UnitAddCircle) : (1 : SF) t = 1 := rfl
@[simp] theorem zero_sf (t : UnitAddCircle) : (0 : SF) t = 0 := rfl
@[simp] theorem av_one : av 1 = 1 := by
  change (∫ _ : UnitAddCircle, (1 : ℝ)) = 1
  simp [Measure.real]

def ev (t : UnitAddCircle) : SF →ₗ[ℝ] ℝ where
  toFun f := f t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sf_sum_apply {ι : Type} {I : Finset ι} {f : ι → SF} (t : UnitAddCircle) :
    (∑ i ∈ I, f i) t = ∑ i ∈ I, f i t :=
  map_sum (ev t) f I

def shift (z : UnitAddCircle) : SF →ₗ[ℝ] SF where
  toFun f := f.comp (fun t => t + z) (measurable_id.add_const z)
  map_add' _ _ := SimpleFunc.ext fun _ => rfl
  map_smul' _ _ := SimpleFunc.ext fun _ => rfl

@[simp] theorem shift_apply (z : UnitAddCircle) (f : SF) (t : UnitAddCircle) :
    shift z f t = f (t + z) := rfl

@[simp] theorem av_shift (z : UnitAddCircle) (f : SF) : av (shift z f) = av f :=
  integral_add_right_eq_self f z

theorem av_mul_shift {z : UnitAddCircle} {f : SF} (g : SF)
    (hf : ∀ t, f (t + z) = f t) : av (f * shift z g) = av (f * g) := by
  rw [← av_shift z (f * g)]
  congr 1
  exact SimpleFunc.ext fun t => by simp only [mul_apply, shift_apply, hf]

def arc (n : ℝ) (v : ℕ) : SF :=
  SimpleFunc.piecewise (badArc v (rad n)) (measurableSet_badArc _ _) 1 0

theorem arc_apply (n : ℝ) (v : ℕ) (t : UnitAddCircle) :
    arc n v t = (badArc v (rad n)).indicator (fun _ => (1 : ℝ)) t := by
  by_cases h : t ∈ badArc v (rad n) <;> simp [arc, h]

theorem arc_nn (n : ℝ) (v : ℕ) (t : UnitAddCircle) : 0 ≤ arc n v t := by
  rw [arc_apply]
  exact indicator_nonneg (fun _ _ => zero_le_one) _

theorem rad_bounds {n : ℝ} (hn : 1 ≤ n) : 0 ≤ rad n ∧ rad n ≤ 1/2 := by
  unfold rad
  have h : 1 ≤ (n : ℝ) := hn
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

theorem av_arc {n : ℝ} {v : ℕ} (hn : 1 ≤ n) (hv : 0 < v) : av (arc n v) = 1 / (n:ℝ) := by
  change (∫ t, arc n v t) = _
  have hd := rad_bounds hn
  simp_rw [arc_apply]
  rw [integral_indicator (measurableSet_badArc _ _), setIntegral_const, smul_eq_mul,
    mul_one, Measure.real, volume_badArc hv, min_eq_right (by linarith [hd.2]),
    ENNReal.toReal_ofReal (by linarith [hd.1])]
  unfold rad
  ring

def offset (p h j : ℕ) : UnitAddCircle := (((j:ℝ)/(p:ℝ)^h : ℝ) : UnitAddCircle)

theorem av_arc_mul (n : ℝ) (p h v u j : ℕ) :
    av (arc n v * shift (offset p h j) (arc n u)) =
      volume.real (badArc v (rad n) ∩ (move p h j ⁻¹' badArc u (rad n))) := by
  let L := badArc v (rad n) ∩ (move p h j ⁻¹' badArc u (rad n))
  have hL : MeasurableSet L :=
    (measurableSet_badArc _ _).inter ((measurableSet_badArc _ _).preimage
      (measurable_id.add_const (offset p h j)))
  have he (t : UnitAddCircle) : (arc n v * shift (offset p h j) (arc n u)) t =
      L.indicator (fun _ => (1 : ℝ)) t := by
    simp only [mul_apply, shift_apply, arc_apply]
    by_cases hv : t ∈ badArc v (rad n) <;>
      by_cases hu : t + offset p h j ∈ badArc u (rad n) <;>
      simp [hv, hu, L, show move p h j t = t + offset p h j from rfl]
  change (∫ t, (arc n v * shift (offset p h j) (arc n u)) t) = volume.real L
  simp_rw [he]
  rw [integral_indicator hL, setIntegral_const, smul_eq_mul, mul_one]

theorem offset_period {p h j v : ℕ} (hp : p.Prime) (hv : p^h ∣ v) :
    v • offset p h j = 0 := by
  rcases hv with ⟨r, rfl⟩
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [offset, ← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
  refine ⟨(r : ℤ) * (j : ℤ), ?_⟩
  rw [zsmul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp

def X (n : ℝ) (V : Finset ℕ) : SF := ∑ v ∈ V, arc n v

theorem X_apply (n : ℝ) (V : Finset ℕ) (t) :
    X n V t = (hitCount V (rad n) t : ℝ) := by
  rw [X, sf_sum_apply, hitCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [arc_apply]
  by_cases h : t ∈ badArc v (rad n) <;> simp [h]

theorem X_nn (n : ℝ) (V : Finset ℕ) (t) : 0 ≤ X n V t := by
  rw [X_apply]; positivity

theorem X_int (n : ℝ) (V : Finset ℕ) (t) :
    X n V t = 0 ∨ 1 ≤ X n V t := by
  rw [X_apply]
  rcases Nat.eq_zero_or_pos (hitCount V (rad n) t) with h | h
  · simp [h]
  · right; exact_mod_cast h

theorem X_mono {A B : Finset ℕ} (n : ℝ) (h : A ⊆ B) (t) : X n A t ≤ X n B t := by
  rw [X, X, sf_sum_apply, sf_sum_apply]
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => arc_nn n i t

theorem av_X {n : ℝ} {V : Finset ℕ} (hn : 1 ≤ n) (hp : posSpeeds V) :
    av (X n V) = fracN n V := by
  rw [X, map_sum, Finset.sum_congr rfl (fun v hv => av_arc hn (hp v hv))]
  simp [fracN, div_eq_mul_inv]

def mult (Q : ℕ) (V : Finset ℕ) := V.filter fun v => Q ∣ v
def exc (Q : ℕ) (V : Finset ℕ) := V.filter fun v => ¬ Q ∣ v

theorem split_X (n : ℝ) (Q : ℕ) (V : Finset ℕ) (t) :
    X n (mult Q V) t + X n (exc Q V) t = X n V t := by
  simp only [X, mult, exc, sf_sum_apply]
  exact Finset.sum_filter_add_sum_filter_not V (fun v => Q ∣ v) _

theorem split_frac (n : ℝ) (Q : ℕ) (V : Finset ℕ) :
    fracN n (mult Q V) + fracN n (exc Q V) = fracN n V := by
  unfold fracN mult exc
  rw [← add_div, ← Nat.cast_add, Finset.card_filter_add_card_filter_not]

theorem X_invariant {z : UnitAddCircle} {A : Finset ℕ} (n : ℝ)
    (hz : ∀ v ∈ A, v • z = 0) (t : UnitAddCircle) : X n A (t + z) = X n A t := by
  rw [X, sf_sum_apply, sf_sum_apply]
  apply Finset.sum_congr rfl
  intro v hv
  have h : t + z ∈ badArc v (rad n) ↔ t ∈ badArc v (rad n) := by
    simp [badArc, smul_add, hz v hv]
  simp only [arc_apply]
  by_cases ht : t ∈ badArc v (rad n) <;> simp [h, ht]

def cov (n : ℝ) (V : Finset ℕ) : SF := (X n V).map (min 1)
def surplus (n : ℝ) (V : Finset ℕ) : SF := X n V - cov n V

theorem cov_apply (n : ℝ) (V : Finset ℕ) (t) : cov n V t = min 1 (X n V t) := rfl

theorem cov_int (n : ℝ) (V : Finset ℕ) (t) :
    cov n V t = 0 ∨ cov n V t = 1 := by
  rcases X_int n V t with h | h
  · simp [cov_apply, h]
  · exact Or.inr (min_eq_left h)

theorem cov_le (n : ℝ) (V : Finset ℕ) (t) : cov n V t ≤ X n V t := min_le_right _ _

theorem cov_mono {A B : Finset ℕ} (n : ℝ) (h : A ⊆ B) (t) : cov n A t ≤ cov n B t :=
  min_le_min_left _ (X_mono n h t)

theorem surplus_nn (n : ℝ) (V : Finset ℕ) (t) : 0 ≤ surplus n V t :=
  sub_nonneg.mpr (cov_le n V t)

theorem av_surplus (n : ℝ) (V : Finset ℕ) :
    av (surplus n V) = excess n V := by
  have he (t) : surplus n V t = ((hitCount V (rad n) t - 1 : ℕ) : ℝ) := by
    simp only [surplus, sub_apply, cov_apply, X_apply]
    rcases Nat.eq_zero_or_pos (hitCount V (rad n) t) with h | h
    · simp [h]
    · rw [min_eq_left (by exact_mod_cast h : (1:ℝ) ≤ _), Nat.cast_sub h, Nat.cast_one]
  change (∫ t, surplus n V t) = _
  simp_rw [he]
  change excessMass V (rad n) 1 = _
  rfl

theorem excess_formula {n : ℝ} {V : Finset ℕ} (hn : 1 ≤ n) (hp : posSpeeds V) :
    excess n V = fracN n V - 1 + holes n V := by
  have hd := rad_bounds hn
  rw [excess, excessMass_one V hp hd.1 hd.2]
  unfold holes rad fracN
  ring

theorem av_cov {n : ℝ} {V : Finset ℕ} (hn : 1 ≤ n) (hp : posSpeeds V) :
    av (cov n V) = 1 - holes n V := by
  have he := av_surplus n V
  rw [surplus, map_sub, av_X hn hp, excess_formula hn hp] at he
  linarith

theorem av_cov' {n : ℝ} {V : Finset ℕ} (hn : 1 ≤ n) (hp : posSpeeds V) :
    av (cov n V) = fracN n V - excess n V := by
  rw [av_cov hn hp, excess_formula hn hp]
  ring

end LonelyRunner.DoubleGap.CommonShift
