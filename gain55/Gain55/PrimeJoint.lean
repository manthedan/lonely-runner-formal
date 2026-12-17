module

public import Gain55.TableTests

@[expose] public section

/-!
Section 5 for p ∈ {2,3,5,7}: the inequality (17) from the joint test of a table, and the bound
on q - C from its values at eight vertices. The vertex values are compared in ℚ.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {p : ℕ}

/-! ### The shift inside the nonmultiples -/

/-- The kernel bounds on pairs of nonmultiples of p^(k+1), with the exceptional pairs apart. -/
theorem Almost.regularShift_inner (H : Almost n V) (k : ℕ) {K : ℝ → ℝ → ℝ} {κ u d : ℝ}
    (hK : ShiftCaps K p κ u d) :
    kernelSum n K (exc (p^(k+1)) V) (exc (p^(k+1)) V) + κ*regularShift n V p k ≤
      d*(fracN n (exc (p^(k+1)) V))^2 + (u-d)*(fracN n (exc (p^k) V))^2 := by
  set W := exc (p^(k+1)) V
  have hW : W ⊆ V := filter_subset _ _
  have hn := H.nz
  let T (v w : ℕ) := K (pairingX n v w) (pairingY n v w)
  let R (v w : ℕ) := shiftKernel p (pairingX n v w) (pairingY n v w)
  have h₂ : (∑ v ∈ W, ∑ w ∈ W, T v w) ≤
      ∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then d - κ*R v w else u := by
    refine sum_le_sum fun v hv => sum_le_sum fun w hw => ?_
    have hq := pairing_pos hn (H.pos v (hW hv)) (H.pos w (hW hw))
    split_ifs
    · linarith [hK.second _ _ hq.1 hq.2]
    · exact hK.first _ _ hq.1 hq.2
  rw [sum_exceptional] at h₂
  have h₃ : (∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then d - κ*R v w else 0) =
      d*(W.card:ℝ)^2 - d*((exc (p^k) V).card:ℝ)^2 -
        κ*∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then R v w else 0 := by
    have hd := sum_exceptional V p k (fun _ _ => d) d
    simp only [ite_self, sum_const, nsmul_eq_mul] at hd
    rw [show d*(W.card:ℝ)^2 = W.card*(W.card*d) by ring, hd, add_sub_cancel_right, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by split_ifs <;> ring
  have hfin : (∑ v ∈ W, ∑ w ∈ W, T v w) +
      κ*(∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then R v w else 0) ≤
      d*(W.card:ℝ)^2 + (u-d)*((exc (p^k) V).card:ℝ)^2 := by linarith
  have h := div_le_div_of_nonneg_right hfin (sq_nonneg n)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · unfold kernelSum regularShift; ring
  · unfold fracN; field_simp

/-! ### Display (17) -/

/-- The mass H of (15). -/
def JointTable.extra (t : JointTable) : ℝ := jointH t.p (tableMass t.B) (tableMass t.E)

/-- The kernel bounds (16) of a joint table, in millionths. -/
structure JointTable.Bounds (t : JointTable) : Prop where
  caps : ShiftCaps (kernelK (tableProfile t.W) t.r) t.p (t.k/1000000) (t.u/1000000) (t.d/1000000)
  mixed : ∀ x y, 0 < x → 0 < y → pairingR (tableProfile t.W) 1 t.r x y +
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      t.m/1000000
  inner : ∀ x y, 0 < x → 0 < y →
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000)
  higher : ∀ x y, 0 < x → 0 < y →
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000)

/-- The charge T_r of (17) at J₀. -/
def jointCharge (r : ℕ) (h J₀ c : ℝ) : ℝ :=
  if r = 1 then 2*0.055 - J₀ + h*c else 0.055 + h*min 0.055 c

/-- The joint test before the shift is added, with the errors kept. -/
private theorem Almost.joint_summed (H : Almost n V) {t : JointTable} (ht : t ∈ jointTables)
    (hb : t.Bounds) (k : ℕ) :
    fracN n (exc (t.p^(k+1)) V) +
        (tableMass t.B + tableMass t.E) * fracN n (mult (t.p^(k+1)) V) ≤
      (if t.r = 1 then 2*0.055 - J n V + 2*holes n V +
          t.extra * charge n V (mult (t.p^(k+1)) V)
        else 0.055 + holes n V +
          t.extra * min (0.055 + holes n V) (charge n V (mult (t.p^(k+1)) V))) + 0.00000324 +
      kernelSum n (kernelK (tableProfile t.W) t.r) (exc (t.p^(k+1)) V) (exc (t.p^(k+1)) V) +
      t.m/1000000 * fracN n (exc (t.p^(k+1)) V) * fracN n (mult (t.p^(k+1)) V) +
      t.l/1000000 * (fracN n (mult (t.p^(k+1)) V))^2 := by
  obtain ⟨-, hp, hr⟩ := jointTables_steep t ht
  obtain ⟨vW, vB, vE⟩ := jointTables_valid t ht
  have hW := tableProfile_pairing vW
  rw [jointTables_mass t ht] at hW
  have hB := tableProfile_pairing vB
  have hE := tableProfile_pairing vE
  obtain ⟨he₁, he₂⟩ := H.joint_errors ht (t.p^(k+1))
  have hA : posSpeeds (mult (t.p^(k+1)) V) := fun v hv => H.pos v (filter_subset _ _ hv)
  have hX : posSpeeds (exc (t.p^(k+1)) V) := fun v hv => H.pos v (filter_subset _ _ hv)
  have hin := jointEntry_sum_le H.nz hA hb.inner hb.higher
  have hmix := kernelSum_le_mass H.nz hX hA hb.mixed
  rw [← kernelSum_cross] at hmix
  unfold JointTable.extra
  rw [← kernelSum_kernelK]
  rcases hr with h|h
  · have hj := H.joint_test_one hp k hW hB hE
    have he := he₁ h
    simp only [h, Nat.cast_one, ite_true] at hin hmix hj he ⊢
    linarith
  · have hj := H.joint_test_two hp k hW hB hE
    have he := he₂ h
    simp only [h, Nat.cast_ofNat, OfNat.ofNat_ne_one, ite_false] at hin hmix hj he ⊢
    linarith

/-- The numerical data of a table at a mass q of multiples and a charge c, for the difference of
the two sides of (17). It is used in ℝ and evaluated in ℚ. -/
def jointMargin {F : Type*} [Field F] [LinearOrder F] (p r : ℕ) (β ε κ u d m l J₀ q c : F) : F :=
  (211/200-q) + (β+ε)*q + κ*((211/200-q) - 11/200 - (211/200-q)^2 + max 0 (c - 11/200 + J₀)) -
    d*(211/200-q)^2 - m*(211/200-q)*q - l*q^2 -
    (63/1000)^2*(max 0 (u-d) + κ/((p:F)-1)) -
    (if r = 1 then 11/100 - J₀ + max 0 (max (p*β-1) (p*ε/((p:F)-1)-1))*c
      else 11/200 + max 0 (max (p*β-1) (p*ε/((p:F)-1)-1))*min (11/200) c) - 1/200000

/-- The margin of (17) for a table, over any field. -/
def JointTable.margin (F : Type*) [Field F] [LinearOrder F] (t : JointTable) (J₀ q c : F) : F :=
  jointMargin t.p t.r ((t.B.getD (tablePieces t.B) 0 : ℕ)/1000000)
    ((t.E.getD (tablePieces t.E) 0 : ℕ)/1000000) (t.k/1000000) (t.u/1000000) (t.d/1000000)
    (t.m/1000000) (t.l/1000000) J₀ q c

theorem JointTable.margin_cast (t : JointTable) (J₀ q c : ℚ) :
    ((t.margin ℚ J₀ q c : ℚ) : ℝ) = t.margin ℝ J₀ q c := by
  unfold JointTable.margin jointMargin
  split_ifs <;> push_cast <;> rfl

private theorem jointTables_small :
    ∀ t ∈ jointTables, 0 < t.k ∧ t.k ≤ 4000000 ∧ t.p*t.B.getD (tablePieces t.B) 0 ≤ 5000000 ∧
      t.p*t.E.getD (tablePieces t.E) 0 ≤ 5000000*(t.p-1) ∧ t.m < t.k+t.d+t.l := by decide +kernel

theorem JointTable.extra_range {t : JointTable} (ht : t ∈ jointTables) :
    0 ≤ t.extra ∧ t.extra ≤ 4 := by
  obtain ⟨-, hp, -⟩ := jointTables_steep t ht
  obtain ⟨-, -, hB, hE, -⟩ := jointTables_small t ht
  have hp1 : (0:ℝ) < (t.p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hB' : (t.p:ℝ)*(t.B.getD (tablePieces t.B) 0 : ℕ) ≤ 5000000 := by exact_mod_cast hB
  have hE' : ((t.p*t.E.getD (tablePieces t.E) 0 : ℕ) : ℝ) ≤ (5000000*(t.p-1) : ℕ) := by
    exact_mod_cast hE
  push_cast [Nat.cast_sub hp.one_lt.le] at hE'
  refine ⟨le_max_left _ _, max_le (by norm_num) (max_le ?_ ?_)⟩
  · rw [tableMass]; linarith
  · rw [tableMass, sub_le_iff_le_add, div_le_iff₀ hp1]; linarith

/-- Display (17): the margin is at most zero at q, C' = min(C, 2η-J₀). -/
theorem Almost.joint_inequality (H : Almost n V) {t : JointTable} (ht : t ∈ jointTables)
    (hb : t.Bounds) (k : ℕ) {J₀ : ℝ} (hJ : J₀ ≤ J n V)
    (hz : fracN n (exc (t.p^k) V) ≤ 0.063) :
    t.margin ℝ J₀ (fracN n (mult (t.p^(k+1)) V))
      (min (charge n V (mult (t.p^(k+1)) V)) (2*0.055 - J₀)) ≤ 0 := by
  obtain ⟨-, hp, hr⟩ := jointTables_steep t ht
  obtain ⟨hk0, hk4, -, -, -⟩ := jointTables_small t ht
  have hp1 : (0:ℝ) < (t.p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hκ : 0 < (t.k:ℝ)/1000000 := by positivity
  have hκ4 : (t.k:ℝ)/1000000 ≤ 4 := by
    have : (t.k:ℝ) ≤ 4000000 := by exact_mod_cast hk4
    rw [div_le_iff₀ (by norm_num)]; linarith
  have hsum := H.joint_summed ht hb k
  have hreg := H.regularShift_inner (p := t.p) k hb.caps
  have hshift := H.shift_regular hp k
  have hlow := H.shift_lower hp k
  have hex := H.mult_excess (mult (t.p^(k+1)) V)
  have hm : fracN n (exc (t.p^(k+1)) V) = 1.055 - fracN n (mult (t.p^(k+1)) V) := by
    linarith [split_frac n (t.p^(k+1)) V, H.mass]
  have hC : charge n V (mult (t.p^(k+1)) V) ≤ 0.11 + 2*holes n V - J n V :=
    (charge_mono n V (filter_subset _ _)).trans H.charge_bound
  have hC0 := charge_nn n V (mult (t.p^(k+1)) V)
  have hδ0 : 0 ≤ holes n V := MeasureTheory.measureReal_nonneg
  have hδ := H.loss
  obtain ⟨hH0, hH4⟩ := JointTable.extra_range ht
  have hz0 : 0 ≤ fracN n (exc (t.p^k) V) := div_nonneg (Nat.cast_nonneg _) H.nz.le
  have hz2 : (fracN n (exc (t.p^k) V))^2 ≤ 0.063^2 := pow_le_pow_left₀ hz0 hz 2
  set z2 := (fracN n (exc (t.p^k) V))^2
  have hz2' : 0 ≤ z2 := sq_nonneg _
  have hzd : z2/((t.p:ℝ)-1) ≤ 0.063^2/((t.p:ℝ)-1) := div_le_div_of_nonneg_right hz2 hp1.le
  have hud : ((t.u:ℝ)/1000000 - t.d/1000000)*z2 ≤
      max 0 ((t.u:ℝ)/1000000 - t.d/1000000)*0.063^2 :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 _) hz2').trans
      (mul_le_mul_of_nonneg_left hz2 (le_max_left _ _))
  rw [hm] at hsum hreg hshift hlow
  set q := fracN n (mult (t.p^(k+1)) V)
  set C := charge n V (mult (t.p^(k+1)) V)
  set δ := holes n V
  set D := excess n (mult (t.p^(k+1)) V)
  set Z := regularShift n V t.p k
  set c := min C (2*0.055 - J₀) with hc
  have hc1 : c ≤ C := min_le_left _ _
  have hc2 : C ≤ c + 2*δ := by
    rw [hc]
    rcases min_cases C (2*0.055 - J₀) with h|h <;> linarith
  -- the lower bound on D at C'
  have hD : max 0 (c - 11/200 + J₀) - δ ≤ D := by
    refine sub_le_iff_le_add.mpr (max_le ?_ ?_)
    · linarith [(le_max_left _ _).trans hex]
    · linarith [(le_max_right _ _).trans hex]
  -- the charge at C'
  have hT : (if t.r = 1 then 2*0.055 - J n V + 2*δ + t.extra*C
        else 0.055 + δ + t.extra*min (0.055+δ) C) ≤
      (if t.r = 1 then 11/100 - J₀ + t.extra*c else 11/200 + t.extra*min (11/200) c) + 10*δ := by
    split_ifs
    · nlinarith [mul_le_mul_of_nonneg_left hc2 hH0]
    · have : min (0.055+δ) C ≤ min (11/200) c + 2*δ := by
        rw [← min_add_add_right]
        refine le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans hc2)
      nlinarith [mul_le_mul_of_nonneg_left this hH0]
  -- add κ times the shift inequality
  have hZ : (1.055-q) - 0.055 + (max 0 (c - 11/200 + J₀) - δ) - 2*δ -
      (1.055-q)^2 - 0.063^2/((t.p:ℝ)-1) ≤ Z := by linarith
  have hZκ := mul_le_mul_of_nonneg_left hZ hκ.le
  have hκδ : (t.k:ℝ)/1000000*δ ≤ 4*δ := mul_le_mul_of_nonneg_right hκ4 hδ0
  have he : t.extra = max 0 (max ((t.p:ℝ)*((t.B.getD (tablePieces t.B) 0 : ℕ)/1000000)-1)
      (t.p*((t.E.getD (tablePieces t.E) 0 : ℕ)/1000000)/((t.p:ℝ)-1)-1)) := rfl
  unfold JointTable.margin jointMargin
  rw [← he]
  simp only [tableMass] at hsum
  have hdiv : (0.063:ℝ)^2/((t.p:ℝ)-1) = (63/1000)^2/((t.p:ℝ)-1) := by norm_num
  rw [hdiv] at hZκ
  have hdk : (t.k:ℝ)/1000000*((63/1000)^2/((t.p:ℝ)-1)) =
      (63/1000)^2*((t.k:ℝ)/1000000/((t.p:ℝ)-1)) := by ring
  norm_num at hsum hreg hZκ hδ hud ⊢
  linarith

/-! ### The vertices -/

/-- A concave quadratic is positive between two points where it is positive. -/
private theorem concave_pos {A B C x₀ x₁ x : ℝ} (hA : 0 ≤ A) (h₀ : x₀ ≤ x) (h₁ : x ≤ x₁)
    (hx₀ : 0 < -A*x₀^2 + B*x₀ + C) (hx₁ : 0 < -A*x₁^2 + B*x₁ + C) :
    0 < -A*x^2 + B*x + C := by
  rcases eq_or_lt_of_le (h₀.trans h₁) with h|h
  · rw [show x = x₀ by linarith]; exact hx₀
  have hid : (x₁-x₀)*(-A*x^2 + B*x + C) = (x₁-x)*(-A*x₀^2 + B*x₀ + C) +
      (x-x₀)*(-A*x₁^2 + B*x₁ + C) + A*((x₁-x)*(x-x₀)*(x₁-x₀)) := by ring
  have hpos : 0 < (x₁-x)*(-A*x₀^2 + B*x₀ + C) + (x-x₀)*(-A*x₁^2 + B*x₁ + C) := by
    rcases eq_or_lt_of_le h₀ with h'|h'
    · rw [← h']; simp only [sub_self, zero_mul, add_zero]; exact mul_pos (by linarith) hx₀
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hx₀.le) (mul_pos (by linarith) hx₁)
  have hA' : 0 ≤ A*((x₁-x)*(x-x₀)*(x₁-x₀)) :=
    mul_nonneg hA (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
  exact pos_of_mul_pos_right (hid ▸ by linarith) (by linarith : (0:ℝ) ≤ x₁-x₀)

/-- The trapezoid α+c ≤ q ≤ e, c₀ ≤ c ≤ c₁ for a function concave in q and affine in c. -/
private theorem trapezoid_pos {A B s g α e c₀ c₁ c q : ℝ} (hA : 0 ≤ A) (hc₀ : c₀ ≤ c)
    (hc₁ : c ≤ c₁) (hq : α + c ≤ q) (he : q ≤ e)
    (h₁ : 0 < -A*(α+c₀)^2 + B*(α+c₀) + (s*c₀+g)) (h₂ : 0 < -A*(α+c₁)^2 + B*(α+c₁) + (s*c₁+g))
    (h₃ : 0 < -A*e^2 + B*e + (s*c₀+g)) (h₄ : 0 < -A*e^2 + B*e + (s*c₁+g)) :
    0 < -A*q^2 + B*q + (s*c+g) := by
  refine concave_pos hA hq he ?_ ?_
  · have h := concave_pos (B := B - 2*A*α + s) (C := -A*α^2 + B*α + g) hA hc₀ hc₁
      (by linarith) (by linarith)
    linarith
  · have h := concave_pos (A := 0) (B := s) (C := -A*e^2 + B*e + g) le_rfl hc₀ hc₁
      (by linarith) (by linarith)
    linarith

/-- The eight strict inequalities that certify the cap α for a table at J₀. -/
def JointTable.Certifies (t : JointTable) (J₀ α : ℚ) : Prop :=
  0 ≤ J₀ ∧ J₀ ≤ 11/200 ∧ α + 11/100 - J₀ ≤ 59/500 + 1/t.p ∧
    ∀ c ∈ [0, 11/200 - J₀, 11/200, 11/100 - J₀],
      0 < t.margin ℚ J₀ (α+c) c ∧ 0 < t.margin ℚ J₀ (59/500+1/t.p) c

instance (t : JointTable) (J₀ α : ℚ) : Decidable (t.Certifies J₀ α) := by
  unfold JointTable.Certifies; infer_instance

/-- The margin is concave in q and affine in c between successive break points. -/
private theorem margin_shape {r : ℕ} (β ε κ u d m l J₀ : ℝ) (p : ℕ) :
    ∃ B s₁ g₁ s₂ g₂ s₃ g₃ : ℝ, ∀ q c : ℝ, 0 ≤ J₀ →
      (c ≤ 11/200 - J₀ → jointMargin p r β ε κ u d m l J₀ q c =
        -(κ+d+l-m)*q^2 + B*q + (s₁*c+g₁)) ∧
      (11/200 - J₀ ≤ c → c ≤ 11/200 → jointMargin p r β ε κ u d m l J₀ q c =
        -(κ+d+l-m)*q^2 + B*q + (s₂*c+g₂)) ∧
      (11/200 ≤ c → jointMargin p r β ε κ u d m l J₀ q c =
        -(κ+d+l-m)*q^2 + B*q + (s₃*c+g₃)) := by
  set h := max 0 (max (p*β-1) (p*ε/((p:ℝ)-1)-1)) with hh
  set e := (63/1000)^2*(max 0 (u-d) + κ/((p:ℝ)-1)) with he
  let G : ℝ := 211/200 + κ*(1 - (211/200)^2) - d*(211/200)^2 - e - 1/200000
  by_cases hr : r = 1
  · refine ⟨-1 + β + ε + κ*(-1+211/100) + d*(211/100) - m*(211/200),
      -h, G - (11/100-J₀), κ-h, G - (11/100-J₀) + κ*(J₀-11/200),
      κ-h, G - (11/100-J₀) + κ*(J₀-11/200), fun q c hJ => ⟨fun h₁ => ?_, fun h₁ _ => ?_, fun h₁ => ?_⟩⟩
    all_goals unfold jointMargin; rw [← hh, ← he, ite_eq_left hr]
    · rw [max_eq_left (by linarith : c - 11/200 + J₀ ≤ 0)]; simp only [G]; ring
    · rw [max_eq_right (by linarith : 0 ≤ c - 11/200 + J₀)]; simp only [G]; ring
    · rw [max_eq_right (by linarith : 0 ≤ c - 11/200 + J₀)]; simp only [G]; ring
  · refine ⟨-1 + β + ε + κ*(-1+211/100) + d*(211/100) - m*(211/200),
      -h, G - 11/200, κ-h, G - 11/200 + κ*(J₀-11/200),
      κ, G - 11/200 - h*(11/200) + κ*(J₀-11/200),
      fun q c hJ => ⟨fun h₁ => ?_, fun h₁ h₂ => ?_, fun h₁ => ?_⟩⟩
    all_goals unfold jointMargin; rw [← hh, ← he, ite_eq_right hr]
    · rw [max_eq_left (by linarith : c - 11/200 + J₀ ≤ 0),
        min_eq_right (by linarith : c ≤ 11/200)]
      simp only [G]; ring
    · rw [max_eq_right (by linarith : 0 ≤ c - 11/200 + J₀), min_eq_right h₂]
      simp only [G]; ring
    · rw [max_eq_right (by linarith : 0 ≤ c - 11/200 + J₀), min_eq_left h₁]
      simp only [G]; ring

/-- The cap α_p for p ≤ 7: a certified table bounds q - C on the strip J₀ ≤ J. -/
theorem Almost.joint_cap (H : Almost n V) {t : JointTable} (ht : t ∈ jointTables)
    (hb : t.Bounds) {J₀ α : ℚ} (hα : t.Certifies J₀ α) (k : ℕ) (hJ : (J₀:ℝ) ≤ J n V)
    (hz : fracN n (exc (t.p^k) V) ≤ 0.063)
    (hq : fracN n (mult (t.p^(k+1)) V) ≤ 0.118 + 1/t.p) :
    fracN n (mult (t.p^(k+1)) V) - charge n V (mult (t.p^(k+1)) V) ≤ α := by
  have hm := H.joint_inequality ht hb k hJ hz
  obtain ⟨-, -, -, -, hquad⟩ := jointTables_small t ht
  have hA : (0:ℝ) ≤ t.k/1000000 + t.d/1000000 + t.l/1000000 - t.m/1000000 := by
    have : (t.m:ℝ) ≤ t.k + t.d + t.l := by exact_mod_cast hquad.le
    linarith
  have hC0 := charge_nn n V (mult (t.p^(k+1)) V)
  obtain ⟨hJ₀, hJ₁, hend, hv⟩ := hα
  have hJ₀' : (0:ℝ) ≤ J₀ := by exact_mod_cast hJ₀
  have hJ₁' : (J₀:ℝ) ≤ 11/200 := by
    have : ((J₀:ℚ):ℝ) ≤ ((11/200:ℚ):ℝ) := by exact_mod_cast hJ₁
    push_cast at this; exact this
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at hv
  have hcast {x c : ℚ} (h : 0 < t.margin ℚ J₀ x c) : 0 < t.margin ℝ J₀ x c := by
    rw [← t.margin_cast]; exact_mod_cast h
  obtain ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩, ⟨a₃, b₃⟩, ⟨a₄, b₄⟩⟩ := hv
  replace a₁ := hcast a₁
  replace a₂ := hcast a₂
  replace a₃ := hcast a₃
  replace a₄ := hcast a₄
  replace b₁ := hcast b₁
  replace b₂ := hcast b₂
  replace b₃ := hcast b₃
  replace b₄ := hcast b₄
  push_cast at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  set q := fracN n (mult (t.p^(k+1)) V)
  set C := charge n V (mult (t.p^(k+1)) V)
  set c := min C (2*0.055 - (J₀:ℝ)) with hc
  have hc0 : 0 ≤ c := le_min hC0 (by linarith)
  have hc1 : c ≤ 11/100 - J₀ := (min_le_right _ _).trans (by norm_num)
  have hcC : c ≤ C := min_le_left _ _
  by_contra! hcon
  have hqα : (α:ℝ) + c ≤ q := by linarith
  have hqe : q ≤ 59/500 + 1/t.p := hq.trans (by norm_num)
  obtain ⟨B, s₁, g₁, s₂, g₂, s₃, g₃, hs⟩ := margin_shape (r := t.r)
    ((t.B.getD (tablePieces t.B) 0 : ℕ)/1000000) ((t.E.getD (tablePieces t.E) 0 : ℕ)/1000000)
    (t.k/1000000) (t.u/1000000) (t.d/1000000) (t.m/1000000) (t.l/1000000) (J₀:ℝ) t.p
  unfold JointTable.margin at hm a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
  refine absurd hm (not_le.mpr ?_)
  rcases le_total c (11/200 - J₀) with h|h
  · rw [(hs _ _ hJ₀').1 h]
    rw [(hs _ _ hJ₀').1 (by linarith)] at a₁ b₁
    rw [(hs _ _ hJ₀').1 le_rfl] at a₂ b₂
    exact trapezoid_pos hA hc0 h hqα hqe a₁ a₂ b₁ b₂
  rcases le_total c (11/200) with h'|h'
  · rw [(hs _ _ hJ₀').2.1 h h']
    rw [(hs _ _ hJ₀').2.1 le_rfl (by linarith)] at a₂ b₂
    rw [(hs _ _ hJ₀').2.1 (by linarith) le_rfl] at a₃ b₃
    exact trapezoid_pos hA h h' hqα hqe a₂ a₃ b₂ b₃
  · rw [(hs _ _ hJ₀').2.2 h']
    rw [(hs _ _ hJ₀').2.2 le_rfl] at a₃ b₃
    rw [(hs _ _ hJ₀').2.2 (by linarith)] at a₄ b₄
    exact trapezoid_pos hA h' hc1 hqα hqe a₃ a₄ b₃ b₄

end LonelyRunner.Gain55
