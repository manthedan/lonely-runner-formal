module

public import Paper1WeightedSigns.Torus
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# The degree-three cubature on the quarter grid of `𝕋⁶` (Proposition 5.4 (ii))

A random point is built as in the manuscript. A triple `(q₀, q_{1/2}, q_±)` equals `(0,1,4)`,
`(0,4,1)`, `(3,1,1)` with probabilities `2/3`, `1/6`, `1/6`. Five entries, of which `q₀` are `0`,
`q_{1/2}` are `1/2` and `q_±` are independent fair choices from `±1/4`, are put in uniformly random
order, and a sixth entry `0` is inserted at a uniformly random position.

The proof follows the manuscript: the five free entries have moments `γ_{|supp n|}` with
`γ_s = (-1)ˢ / C(5, s)` for `|n|₁ ≤ 3` (`free_moment`), and inserting the zero gives
`((6 - s) γ_s + s γ_{s-1}) / 6 = 0` for `1 ≤ s ≤ 3`.
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open MeasureTheory UnitAddTorus Finset

/-! ### Characters on the quarter grid -/

theorem fourier_half (l : ℤ) :
    AddCircle.fourier l (((1 / 2 : ℝ) : UnitAddCircle)) = (-1 : ℂ) ^ l := by
  rw [AddCircle.fourier_coe_apply]
  conv_rhs => rw [← Complex.exp_pi_mul_I, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

theorem fourier_quarter (l : ℤ) :
    AddCircle.fourier l (((1 / 4 : ℝ) : UnitAddCircle)) = Complex.I ^ l := by
  rw [AddCircle.fourier_coe_apply]
  conv_rhs => rw [← Complex.exp_pi_div_two_mul_I, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

theorem fourier_neg_quarter (l : ℤ) :
    AddCircle.fourier l (((-1 / 4 : ℝ) : UnitAddCircle)) = (-Complex.I) ^ l := by
  rw [AddCircle.fourier_coe_apply]
  conv_rhs => rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

/-- The point of `ℝ / ℤ` for a class (`0`, `1/2` or `±1/4`) and a sign. -/
def pt (c : Fin 3) (s : Bool) : UnitAddCircle :=
  ![0, ((1 / 2 : ℝ) : UnitAddCircle),
    if s then ((1 / 4 : ℝ) : UnitAddCircle) else ((-1 / 4 : ℝ) : UnitAddCircle)] c

theorem four_nsmul_pt (c : Fin 3) (s : Bool) : 4 • pt c s = 0 := by
  have h (a : ℝ) (k : ℤ) (ha : 4 * a = k) : 4 • (a : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simp [← ha]⟩
  fin_cases c
  · exact smul_zero _
  · exact h _ 2 (by norm_num)
  · cases s
    · exact h _ (-1) (by norm_num)
    · exact h _ 1 (by norm_num)

/-- Mean value of `e(ℓ y)` over a class: `1`, `(-1)^ℓ`, `cos(πℓ/2)` for the three classes. The
second argument is the type of `ℓ`: zero, odd, or `±2`. -/
def V (c κ : Fin 3) : ℤ := ![![1, 1, 1], ![1, -1, 1], ![1, 0, -1]] c κ

/-- The type of a frequency `|ℓ| ≤ 3`. -/
def freqType (l : ℤ) : Fin 3 := if l = 0 then 0 else if l.natAbs = 2 then 2 else 1

theorem sum_sign (c : Fin 3) (l : ℤ) (hl : l.natAbs ≤ 3) :
    ∑ s : Bool, AddCircle.fourier l (pt c s) = 2 * (V c (freqType l) : ℂ) := by
  have h₁ : -3 ≤ l := by omega
  have h₂ : l ≤ 3 := by omega
  have i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have im1 : Complex.I ^ (-1 : ℤ) = -Complex.I := by simp
  have im2 : Complex.I ^ (-2 : ℤ) = -1 := by rw [zpow_neg]; norm_cast; simp
  have im3 : Complex.I ^ (-3 : ℤ) = Complex.I := by rw [zpow_neg]; norm_cast; rw [i3]; simp
  have jm1 : (-Complex.I) ^ (-1 : ℤ) = Complex.I := by simp
  have jm2 : (-Complex.I) ^ (-2 : ℤ) = -1 := by rw [zpow_neg]; norm_cast; simp
  have jm3 : (-Complex.I) ^ (-3 : ℤ) = -Complex.I := by
    rw [zpow_neg]; norm_cast; rw [Odd.neg_pow (by decide), i3]; simp
  have j3 : (-Complex.I) ^ 3 = Complex.I := by rw [Odd.neg_pow (by decide), i3]; simp
  rw [Fintype.sum_bool]
  fin_cases c
  · simp only [pt, V, Fin.zero_eta, Matrix.cons_val_zero, AddCircle.fourier_eval_zero]
    interval_cases l <;> norm_num [freqType]
  · change AddCircle.fourier l (((1 / 2 : ℝ) : UnitAddCircle)) +
      AddCircle.fourier l (((1 / 2 : ℝ) : UnitAddCircle)) = _
    rw [fourier_half]
    interval_cases l <;> norm_num [freqType, V, zpow_neg]
  · change AddCircle.fourier l (((1 / 4 : ℝ) : UnitAddCircle)) +
      AddCircle.fourier l (((-1 / 4 : ℝ) : UnitAddCircle)) = _
    rw [fourier_quarter, fourier_neg_quarter]
    interval_cases l
    · rw [im3, jm3]; norm_num [freqType, V]
    · rw [im2, jm2]; norm_num [freqType, V]
    · rw [im1, jm1]; norm_num [freqType, V]
    · norm_num [freqType, V]
    · norm_num [freqType, V]
    · norm_cast; norm_num [freqType, V]
    · norm_cast; rw [i3, j3]; norm_num [freqType, V]

/-! ### The five free entries -/

/-- The classes of the five free entries before shuffling, for the triples `(q₀, q_{1/2}, q_±)`
equal to `(0,1,4)`, `(0,4,1)`, `(3,1,1)`. Class `0` is the point `0`, class `1` is `1/2`, class `2`
is `±1/4`. -/
def classes : Fin 3 → Fin 5 → Fin 3 := ![![1, 2, 2, 2, 2], ![1, 1, 1, 1, 2], ![0, 0, 0, 1, 2]]

/-- The probabilities of the three triples. -/
def prob : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]

/-- The five free entries for the triple `t`, the order `π` and the signs `s`. -/
def freePt (t : Fin 3) (π : Equiv.Perm (Fin 5)) (s : Fin 5 → Bool) : UnitAddTorus (Fin 5) :=
  fun j => pt (classes t (π j)) (s j)

/-- `γ_s = (-1)ˢ / C(5, s)`: equation (2.2) for `m = 6`. -/
def gammaSix (s : ℕ) : ℝ := (-1) ^ s / (Nat.choose 5 s : ℝ)

/-- The sums `∑_π ∏ⱼ V(class of entry j, type of nⱼ)` over the `120` orders of the entries. -/
def orderSum (t : Fin 3) (k : Fin 5 → Fin 3) : ℤ :=
  ∑ π : Equiv.Perm (Fin 5), ∏ j, V (classes t (π j)) (k j)

/-- The number of positions of class `x`. -/
def count {n : ℕ} (c : Fin n → Fin 3) (x : Fin 3) : ℕ := ∑ p, if c p = x then 1 else 0

/-- The same sum computed by drawing the entries one at a time without replacement, when `a`, `b`,
`c` entries of the classes `0`, `1`, `2` are left. -/
def drawSum : (n : ℕ) → (Fin n → Fin 3) → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | n + 1, k, a, b, c =>
    a * V 0 (k 0) * (if a = 0 then 0 else drawSum n (fun j => k j.succ) (a - 1) b c) +
    b * V 1 (k 0) * (if b = 0 then 0 else drawSum n (fun j => k j.succ) a (b - 1) c) +
    c * V 2 (k 0) * (if c = 0 then 0 else drawSum n (fun j => k j.succ) a b (c - 1))

theorem count_swap {n : ℕ} (c : Fin (n + 1) → Fin 3) (p : Fin (n + 1)) (x : Fin 3) :
    count (fun a : Fin n => c (Equiv.swap 0 p a.succ)) x =
      count c x - if c p = x then 1 else 0 := by
  have h : count c x = (if c p = x then 1 else 0) +
      count (fun a : Fin n => c (Equiv.swap 0 p a.succ)) x := by
    rw [count, ← Equiv.sum_comp (Equiv.swap 0 p), Fin.sum_univ_succ, Equiv.swap_apply_left, count]
  omega

/-- A sum over all orders equals the sum over successive draws. -/
theorem sum_perm_eq_drawSum : (n : ℕ) → (c k : Fin n → Fin 3) →
    ∑ π : Equiv.Perm (Fin n), ∏ j, V (c (π j)) (k j) =
      drawSum n k (count c 0) (count c 1) (count c 2)
  | 0, _, _ => by simp [drawSum]
  | n + 1, c, k => by
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
    have h (p : Fin (n + 1)) : ∑ e : Equiv.Perm (Fin n),
        ∏ j, V (c (Equiv.Perm.decomposeFin.symm (p, e) j)) (k j) =
        ∑ x, if c p = x then V x (k 0) * drawSum n (fun j => k j.succ)
          (count c 0 - if x = 0 then 1 else 0) (count c 1 - if x = 1 then 1 else 0)
          (count c 2 - if x = 2 then 1 else 0) else 0 := by
      rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]
      simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
        Equiv.Perm.decomposeFin_symm_apply_succ, ← Finset.mul_sum]
      rw [sum_perm_eq_drawSum n (fun a => c (Equiv.swap 0 p a.succ)) fun j => k j.succ]
      simp only [count_swap]
    have hx (x : Fin 3) (y : ℤ) : (∑ p, if c p = x then y else 0) = count c x * y := by
      rw [count, Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have h0 (m : ℕ) (u v : ℤ) : (m : ℤ) * (u * v) = m * u * if m = 0 then 0 else v := by
      split_ifs with hm <;> simp [hm, mul_assoc]
    rw [Finset.sum_congr rfl fun p _ => h p, Finset.sum_comm]
    simp only [hx, Fin.sum_univ_three, drawSum, h0]
    simp

/-- The table of moments in units of `1/720`, evaluated by the kernel from the draws. -/
theorem draw_table : ∀ k : Fin 5 → Fin 3, ∑ j, (k j).val ≤ 3 →
    4 * drawSum 5 k 0 1 4 + drawSum 5 k 0 4 1 + drawSum 5 k 3 1 1 =
      ![720, -144, 72, -72, 0, 0] (Fin.ofNat 6 (univ.filter fun j => k j ≠ 0).card) := by
  decide +kernel

/-- The table of moments in the proof of Proposition 5.4 (ii), in units of `1/720`. -/
theorem order_table (k : Fin 5 → Fin 3) (hk : ∑ j, (k j).val ≤ 3) :
    4 * orderSum 0 k + orderSum 1 k + orderSum 2 k =
      ![720, -144, 72, -72, 0, 0] (Fin.ofNat 6 (univ.filter fun j => k j ≠ 0).card) := by
  rw [orderSum, orderSum, orderSum, sum_perm_eq_drawSum, sum_perm_eq_drawSum, sum_perm_eq_drawSum]
  exact draw_table k hk

theorem l1_le {m : ℕ} (n : Fin m → ℤ) (i : Fin m) : (n i).natAbs ≤ l1 n :=
  Finset.single_le_sum (f := fun i => (n i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem suppCard_le_l1 {m : ℕ} (n : Fin m → ℤ) : suppCard n ≤ l1 n := suppCard_le n

/-- Equation (2.5) for `m = 6`, `d = 3`: the five free entries have moments `γ_{|supp n|}`. -/
theorem free_moment (n : Fin 5 → ℤ) (hl : l1 n ≤ 3) :
    ∑ t, ∑ π, ∑ s, ((prob t / 3840 : ℝ) : ℂ) * mFourier n (freePt t π s) =
      (gammaSix (suppCard n) : ℂ) := by
  have hle (j : Fin 5) : (n j).natAbs ≤ 3 := (l1_le n j).trans hl
  have hs (t : Fin 3) (π : Equiv.Perm (Fin 5)) : ∑ s : Fin 5 → Bool, mFourier n (freePt t π s)
      = 32 * ∏ j, (V (classes t (π j)) (freqType (n j)) : ℂ) := by
    change ∑ s : Fin 5 → Bool, ∏ j, AddCircle.fourier (n j) (pt (classes t (π j)) (s j)) = _
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ)
      fun j s => AddCircle.fourier (n j) (pt (classes t (π j)) s),
      Finset.prod_congr rfl fun j _ => sum_sign _ (n j) (hle j), Finset.prod_mul_distrib]
    norm_num
  have ht (t : Fin 3) : ∑ π, ∑ s, ((prob t / 3840 : ℝ) : ℂ) * mFourier n (freePt t π s) =
      ((prob t / 120 : ℝ) : ℂ) * (orderSum t fun j => freqType (n j) : ℤ) := by
    simp only [← Finset.mul_sum, hs, orderSum]
    push_cast
    ring
  have hk0 (l : ℤ) : freqType l ≠ 0 ↔ l ≠ 0 := by
    unfold freqType; split_ifs with h h' <;> simp [h]
  have hkle (l : ℤ) : (freqType l).val ≤ l.natAbs := by
    unfold freqType; split_ifs <;> simp <;> omega
  have hsum : ∑ j, (freqType (n j)).val ≤ 3 := (Finset.sum_le_sum fun j _ => hkle (n j)).trans hl
  have h := order_table (fun j => freqType (n j)) hsum
  simp only [hk0] at h
  change _ = ![720, -144, 72, -72, 0, 0] (Fin.ofNat 6 (suppCard n)) at h
  have hc : suppCard n ≤ 3 := (suppCard_le_l1 n).trans hl
  rw [Finset.sum_congr rfl fun t _ => ht t, Fin.sum_univ_three]
  simp only [prob, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have h' := congrArg (fun q : ℤ => (q : ℂ)) h
  push_cast at h'
  have e : ((2 / 3 / 120 : ℝ) : ℂ) * (orderSum 0 fun j => freqType (n j) : ℤ) +
      ((1 / 6 / 120 : ℝ) : ℂ) * (orderSum 1 fun j => freqType (n j) : ℤ) +
      ((1 / 6 / 120 : ℝ) : ℂ) * (orderSum 2 fun j => freqType (n j) : ℤ) =
      1 / 720 * ((![720, -144, 72, -72, 0, 0] (Fin.ofNat 6 (suppCard n)) : ℤ) : ℂ) := by
    rw [← h']; push_cast; ring
  rw [e]
  generalize suppCard n = s at hc ⊢
  interval_cases s <;> norm_num [gammaSix, Nat.choose, Fin.ofNat]

/-! ### Inserting the pinned coordinate -/

theorem char_insertNth (i : Fin 6) (n : Fin 6 → ℤ) (y : UnitAddTorus (Fin 5)) :
    mFourier n (Fin.insertNth (α := fun _ => UnitAddCircle) i 0 y) =
      mFourier (i.removeNth n) y := by
  change ∏ j, AddCircle.fourier (n j) (Fin.insertNth (α := fun _ => UnitAddCircle) i 0 y j) =
    ∏ j, AddCircle.fourier (n (i.succAbove j)) (y j)
  rw [Fin.prod_univ_succAbove _ i]
  simp

theorem l1_removeNth (i : Fin 6) (n : Fin 6 → ℤ) : l1 (i.removeNth n) ≤ l1 n := by
  rw [l1, l1, Fin.sum_univ_succAbove _ i]
  exact Nat.le_add_left _ _

/-- `∑ᵢ γ(|supp n without i|) = (6 - s) γ_s + s γ_{s-1} = 0` for `1 ≤ s = |supp n| ≤ 3`. -/
theorem sum_gammaSix (n : Fin 6 → ℤ) (h0 : n ≠ 0) (hl : l1 n ≤ 3) :
    ∑ i : Fin 6, gammaSix (suppCard (i.removeNth n)) = 0 := by
  have hs3 : suppCard n ≤ 3 := (suppCard_le_l1 n).trans hl
  have hs1 : 1 ≤ suppCard n := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨mem_univ i, hi⟩⟩
  have hi (i : Fin 6) : gammaSix (suppCard (i.removeNth n)) =
      if n i ≠ 0 then gammaSix (suppCard n - 1) else gammaSix (suppCard n) := by
    have := suppCard_removeNth i n
    split_ifs at this ⊢ <;> congr 1 <;> omega
  have hc : (univ.filter fun i => ¬ n i ≠ 0).card = 6 - suppCard n := by
    have := Finset.card_filter_add_card_filter_not (s := univ) (fun i => n i ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin] at this
    change suppCard n + _ = 6 at this
    omega
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hc, ← suppCard]
  generalize suppCard n = s at hs1 hs3 ⊢
  interval_cases s <;> norm_num [gammaSix, Nat.choose]

/-- **The quarter-grid measure on `𝕋⁶`**: the law of the random point described at the top of
this file. Given the triple `t`, each of the `6 · 120 · 32 = 23040` choices of the pinned position
`i`, the order `π` and the signs `s` is equally likely. -/
def quarterLaw : Measure (UnitAddTorus (Fin 6)) :=
  ∑ i : Fin 6, ∑ t : Fin 3, ∑ π : Equiv.Perm (Fin 5), ∑ s : Fin 5 → Bool,
    ENNReal.ofReal (prob t / 23040) •
      Measure.dirac (Fin.insertNth (α := fun _ => UnitAddCircle) i 0 (freePt t π s))

theorem prob_nonneg (t : Fin 3) : 0 ≤ prob t := by fin_cases t <;> norm_num [prob]

instance : IsFiniteMeasure quarterLaw := by
  unfold quarterLaw
  have (i : Fin 6) (t : Fin 3) (π : Equiv.Perm (Fin 5)) (s : Fin 5 → Bool) :
      IsFiniteMeasure (ENNReal.ofReal (prob t / 23040) •
        Measure.dirac (Fin.insertNth (α := fun _ => UnitAddCircle) i 0 (freePt t π s))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  infer_instance

theorem integral_quarterLaw (F : UnitAddTorus (Fin 6) → ℂ) :
    ∫ x, F x ∂quarterLaw = ∑ i : Fin 6, ∑ t, ∑ π, ∑ s, ((prob t / 23040 : ℝ) : ℂ) *
      F (Fin.insertNth (α := fun _ => UnitAddCircle) i 0 (freePt t π s)) := by
  have hi (i : Fin 6) (t : Fin 3) (π : Equiv.Perm (Fin 5)) (s : Fin 5 → Bool) :
      Integrable F (ENNReal.ofReal (prob t / 23040) •
        Measure.dirac (Fin.insertNth (α := fun _ => UnitAddCircle) i 0 (freePt t π s))) :=
    (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top
  have h1 (i t π) := integrable_finsetSum_measure.mpr fun s (_ : s ∈ univ) => hi i t π s
  have h2 (i t) := integrable_finsetSum_measure.mpr fun π (_ : π ∈ univ) => h1 i t π
  have h3 (i) := integrable_finsetSum_measure.mpr fun t (_ : t ∈ univ) => h2 i t
  rw [quarterLaw, integral_finsetSum_measure fun i _ => h3 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum_measure fun t _ => h2 i t]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum_measure fun π _ => h1 i t π]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [integral_finsetSum_measure fun s _ => hi i t π s]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (div_nonneg (prob_nonneg t) (by norm_num)), Complex.real_smul]

theorem integral_char_quarterLaw (n : Fin 6 → ℤ) (hl : l1 n ≤ 3) :
    ∫ x, mFourier n x ∂quarterLaw =
      1 / 6 * ((∑ i : Fin 6, gammaSix (suppCard (i.removeNth n)) : ℝ) : ℂ) := by
  rw [integral_quarterLaw, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← free_moment _ ((l1_removeNth i n).trans hl)]
  simp only [Finset.mul_sum, char_insertNth]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun π _ =>
    Finset.sum_congr rfl fun s _ => ?_
  push_cast; ring

/-- `quarterLaw` is a probability measure. -/
instance : IsProbabilityMeasure quarterLaw := by
  have h := integral_char_quarterLaw 0 (by simp [l1])
  have h0 (i : Fin 6) : suppCard (i.removeNth (0 : Fin 6 → ℤ)) = 0 := by
    simp [suppCard, Fin.removeNth]
  simp only [h0, mFourier_zero, one_apply, integral_const, Complex.real_smul,
    mul_one] at h
  norm_num [gammaSix] at h
  refine ⟨?_⟩
  have h' : quarterLaw.real Set.univ = 1 := by exact_mod_cast h
  rw [Measure.real] at h'
  rw [← ENNReal.ofReal_toReal (measure_ne_top quarterLaw Set.univ), h', ENNReal.ofReal_one]

/-- Almost every point of `quarterLaw` lies on a hyperplane `xᵢ = 0` and on the grid
`{0, 1/4, 1/2, 3/4}⁶`. -/
theorem quarterLaw_support : ∀ᵐ x ∂quarterLaw, (∃ i, x i = 0) ∧ ∀ i, 4 • x i = 0 := by
  unfold quarterLaw
  simp only [ae_finsetSum_measure_iff]
  intro i _ t _ π _ s _
  refine Measure.ae_smul_measure ?_ _
  rw [ae_dirac_eq]
  refine ⟨⟨i, by simp⟩, fun j => ?_⟩
  refine Fin.succAboveCases i ?_ (fun l => ?_) j
  · simp
  · rw [Fin.insertNth_apply_succAbove]
    exact four_nsmul_pt _ _

/-- **Proposition 5.4 (ii), the cubature**: `quarterLaw` has the Fourier moments of Haar measure for
every frequency with `|n|₁ ≤ 3`. -/
theorem quarterLaw_moment (n : Fin 6 → ℤ) (hl : l1 n ≤ 3) :
    ∫ x, mFourier n x ∂quarterLaw = ∫ x, mFourier n x ∂haar 6 := by
  rw [integral_char_haar]
  split_ifs with h0
  · subst h0
    simp only [mFourier_zero, one_apply]
    simp
  · rw [integral_char_quarterLaw n hl, sum_gammaSix n h0 hl]; simp

/-- The cubature formula: `quarterLaw` integrates every trigonometric polynomial of degree at most
three like Haar measure. -/
theorem quarterLaw_integral {F : UnitAddTorus (Fin 6) → ℂ} (hF : F ∈ trigSpan 6 3) :
    ∫ x, F x ∂quarterLaw = ∫ x, F x ∂haar 6 :=
  integral_eq_haar quarterLaw
    (fun n h0 hl => by rw [quarterLaw_moment n hl, integral_char_haar, ite_eq_right h0]) hF

/-- **Proposition 5.4 (ii)**: `d*(6, r) ≥ 4` for all radii `r ≥ 0`. -/
theorem four_le_dStar_six (r : Fin 6 → ℝ) (hr : ∀ i, 0 ≤ r i) : 4 ≤ dStar 6 r :=
  lt_dStar_of_measure (d := 3) quarterLaw (quarterLaw_support.mono fun _ h => h.1)
    (fun n h0 hl => by rw [quarterLaw_moment n hl, integral_char_haar, ite_eq_right h0]) r hr

/-- `d*(6, 0) ≥ 4`. -/
theorem four_le_dStar_six_zero : 4 ≤ dStar 6 fun _ => 0 := four_le_dStar_six _ fun _ => le_rfl

end Paper1Signs
