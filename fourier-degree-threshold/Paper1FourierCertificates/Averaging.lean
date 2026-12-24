module

public import Paper1FourierCertificates.Functional
public import Paper1FourierCertificates.Beta
public import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Option

/-! # Coordinate substitutions and the averaging identity over the faces `xᵢ = 0`

The recurrence (2.4) is used here exactly as in the proof of Proposition 2.2 (a) ⇒ (b): for every
trigonometric polynomial `P` on `𝕋ᵏ⁺¹` of degree at most `k`,
`(k + 1) ∫ P = ∑ᵢ Λ_{k+1}(P|_{xᵢ = 0})`. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus

variable {m k : ℕ}

/-- The point with coordinates `x_{φ j}`, or `0` where `φ j = none`. -/
def subst (φ : Fin k → Option (Fin m)) (x : UnitAddTorus (Fin m)) : UnitAddTorus (Fin k) :=
  fun j => (φ j).elim 0 x

/-- The frequency pulled back along `subst`. -/
def pull (φ : Fin k → Option (Fin m)) (n : Fin k → ℤ) : Fin m → ℤ :=
  fun i => ∑ j with φ j = some i, n j

theorem fourier_sum {ι : Type*} (s : Finset ι) (n : ι → ℤ) (x : UnitAddCircle) :
    AddCircle.fourier (∑ j ∈ s, n j) x = ∏ j ∈ s, AddCircle.fourier (n j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.fourier_add, ih]

theorem char_subst (φ : Fin k → Option (Fin m)) (n : Fin k → ℤ) (x : UnitAddTorus (Fin m)) :
    mFourier n (subst φ x) = mFourier (pull φ n) x := by
  change ∏ j, AddCircle.fourier (n j) (subst φ x j) = ∏ i, AddCircle.fourier (pull φ n i) (x i)
  rw [← Finset.prod_fiberwise (s := Finset.univ) (g := φ), Fintype.prod_option]
  have h0 : ∏ j with φ j = none, AddCircle.fourier (n j) (subst φ x j) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [subst, (Finset.mem_filter.mp hj).2]
  rw [h0, one_mul]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pull, fourier_sum]
  exact Finset.prod_congr rfl fun j hj => by simp [subst, (Finset.mem_filter.mp hj).2]

theorem l1_pull (φ : Fin k → Option (Fin m)) (n : Fin k → ℤ) : l1 (pull φ n) ≤ l1 n := by
  calc l1 (pull φ n) ≤ ∑ i, ∑ j with φ j = some i, (n j).natAbs :=
        Finset.sum_le_sum fun i _ => Int.natAbs_sum_le _ _
    _ ≤ ∑ o : Option (Fin m), ∑ j with φ j = o, (n j).natAbs := by
        rw [Fintype.sum_option]; exact Nat.le_add_left _ _
    _ = l1 n := Finset.sum_fiberwise _ _ _

theorem subst_mem {d : ℕ} (φ : Fin k → Option (Fin m)) {F : UnitAddTorus (Fin k) → ℂ}
    (hF : F ∈ trigSpan k d) : (fun x => F (subst φ x)) ∈ trigSpan m d := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    simp only [char_subst]
    exact char_mem_span ((l1_pull φ n).trans hn)
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul a _ _ h => exact Submodule.smul_mem _ a h

/-- The point of the face `xᵢ = 0` with remaining coordinates `y`. -/
def face (i : Fin (k + 1)) (y : UnitAddTorus (Fin k)) : UnitAddTorus (Fin (k + 1)) :=
  Fin.insertNth (α := fun _ => UnitAddCircle) i 0 y

theorem face_eq (i : Fin (k + 1)) (y : UnitAddTorus (Fin k)) :
    face i y = subst (Fin.insertNth (α := fun _ => Option (Fin k)) i none some) y := by
  ext j
  refine Fin.succAboveCases i ?_ (fun l => ?_) j <;> simp [face, subst]

theorem char_face (i : Fin (k + 1)) (n : Fin (k + 1) → ℤ) (y : UnitAddTorus (Fin k)) :
    mFourier n (face i y) = mFourier (i.removeNth n) y := by
  change ∏ j, AddCircle.fourier (n j) (face i y j) = ∏ j, AddCircle.fourier (n (i.succAbove j)) (y j)
  rw [Fin.prod_univ_succAbove _ i]
  simp [face]

theorem suppCard_removeNth (i : Fin (k + 1)) (n : Fin (k + 1) → ℤ) :
    suppCard n = (if n i ≠ 0 then 1 else 0) + suppCard (i.removeNth n) := by
  rw [suppCard, suppCard, Finset.card_filter, Finset.card_filter]
  exact Fin.sum_univ_succAbove (fun j => if n j ≠ 0 then 1 else 0) i

theorem suppCard_le_l1 (n : Fin m → ℤ) : suppCard n ≤ l1 n := by
  rw [suppCard, Finset.card_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · exact Int.natAbs_pos.mpr h
  · exact Nat.zero_le _

theorem suppCard_eq_zero {n : Fin m → ℤ} : suppCard n = 0 ↔ n = 0 := by
  simp [suppCard, Finset.filter_eq_empty_iff, funext_iff]

/-- The recurrence (2.4), summed over the position of the inserted zero. -/
theorem sum_gamma_removeNth (n : Fin (k + 1) → ℤ) (h : suppCard n ≤ k) :
    ∑ i : Fin (k + 1), gamma (k + 1) (suppCard (i.removeNth n)) = if n = 0 then (k + 1 : ℚ) else 0 := by
  have hi (i : Fin (k + 1)) : gamma (k + 1) (suppCard (i.removeNth n)) =
      if n i ≠ 0 then gamma (k + 1) (suppCard n - 1) else gamma (k + 1) (suppCard n) := by
    have := suppCard_removeNth i n
    split_ifs at this ⊢ <;> congr 1 <;> omega
  have hc : ((Finset.univ.filter fun i => ¬ n i ≠ 0).card : ℚ) = (k + 1 : ℚ) - suppCard n := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => n i ≠ 0)
    rw [Finset.card_univ, Fintype.card_fin] at this
    have : ((suppCard n + (Finset.univ.filter fun i => ¬ n i ≠ 0).card : ℕ) : ℚ) = (k + 1 : ℕ) := by
      exact_mod_cast this
    push_cast at this
    linarith
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_ite, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul, hc, ← suppCard]
  split_ifs with hn
  · rw [suppCard_eq_zero.mpr hn]; simp [gamma_zero]
  · have h1 : 1 ≤ suppCard n := Nat.one_le_iff_ne_zero.mpr (mt suppCard_eq_zero.mp hn)
    have := gamma_recurrence (m := k + 1) h1 h
    push_cast at this
    linarith

/-- For `P` of degree at most `k` on `𝕋ᵏ⁺¹`, `(k + 1) ∫ P` is the sum of `Λ_{k+1}` over the faces. -/
theorem averaging {P : UnitAddTorus (Fin (k + 1)) → ℂ} (hP : P ∈ trigSpan (k + 1) k) :
    ∑ i, wsum (fun n => (gamma (k + 1) (suppCard n) : ℂ)) (fun y => P (face i y))
      = (k + 1) * ∫ x, P x ∂haar (k + 1) := by
  rw [integral_eq_wsum]
  have hf {F : UnitAddTorus (Fin (k + 1)) → ℂ} (hF : F ∈ trigSpan (k + 1) k) (i : Fin (k + 1)) :
      (fun y => F (face i y)) ∈ Trig k := by
    simp only [face_eq]
    exact trigSpan_le _ (subst_mem _ hF)
  induction hP using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, hn, rfl⟩ := h
    simp only [char_face]
    simp only [wsum_char]
    have := congrArg (fun q : ℚ => (q : ℂ))
      (sum_gamma_removeNth n ((suppCard_le_l1 n).trans hn))
    push_cast at this
    rw [this]
    split_ifs <;> simp
  | zero => simp only [Pi.zero_apply]; simp only [← Pi.zero_def, wsum_zero]; simp
  | add F G hF hG h₁ h₂ =>
    rw [wsum_add _ (trigSpan_le _ hF) (trigSpan_le _ hG), mul_add, ← h₁, ← h₂,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => wsum_add _ (hf hF i) (hf hG i)
  | smul a F hF h =>
    rw [wsum_smul, mul_left_comm, ← h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => wsum_smul _ a fun y => F (face i y)

end Paper1
