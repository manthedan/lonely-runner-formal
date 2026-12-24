module

public import Paper1FourierCertificates.Monomials
public import Paper1FourierCertificates.Criterion
public import Paper1FourierCertificates.Cubature
public import Paper1FourierCertificates.Monotone
import Mathlib.Tactic.FinCases

/-! # The exact certificates of Proposition 5.4 and the resulting values of `d*`

The coordinates `u₁, …, u₆` of the paper are `u (x 0), …, u (x 5)` here. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

/-- `f = (u₁ - u₂)² (1 + 4(u₁ + u₂) - 2(u₃ + u₄ + u₅ + u₆))²` on `𝕋⁶`. -/
def f7 (x : UnitAddTorus (Fin 6)) : ℝ :=
  (u (x 0) - u (x 1)) ^ 2 *
    (1 + 4 * (u (x 0) + u (x 1)) - 2 * (u (x 2) + u (x 3) + u (x 4) + u (x 5))) ^ 2

/-- `f = (1 + u₁)(1 - 2u₁ + u₂ + u₃ + u₄)²` on `𝕋⁴`. -/
def f5 (x : UnitAddTorus (Fin 4)) : ℝ :=
  (1 + u (x 0)) * (1 - 2 * u (x 0) + u (x 1) + u (x 2) + u (x 3)) ^ 2

/-- The separator of Proposition 5.4 (i): `3 - 2∑uᵢ - ∑uᵢ² + 2∑_{i<l} uᵢu_l` on `𝕋³`. -/
def P3 (x : UnitAddTorus (Fin 3)) : ℝ :=
  3 - 2 * ∑ i, u (x i) - ∑ i, u (x i) ^ 2 + 2 * ∑ i, ∑ l with i < l, u (x i) * u (x l)

/-- The monomial expansion of `f7`; `f7_table` proves it. -/
def table7 : List (ℤ × (Fin 6 → ℕ)) := [
  (1, ![2, 0, 0, 0, 0, 0]), (-2, ![1, 1, 0, 0, 0, 0]), (1, ![0, 2, 0, 0, 0, 0]),
  (8, ![3, 0, 0, 0, 0, 0]), (-8, ![2, 1, 0, 0, 0, 0]), (-4, ![2, 0, 1, 0, 0, 0]),
  (-4, ![2, 0, 0, 1, 0, 0]), (-4, ![2, 0, 0, 0, 1, 0]), (-4, ![2, 0, 0, 0, 0, 1]),
  (-8, ![1, 2, 0, 0, 0, 0]), (8, ![1, 1, 1, 0, 0, 0]), (8, ![1, 1, 0, 1, 0, 0]),
  (8, ![1, 1, 0, 0, 1, 0]), (8, ![1, 1, 0, 0, 0, 1]), (8, ![0, 3, 0, 0, 0, 0]),
  (-4, ![0, 2, 1, 0, 0, 0]), (-4, ![0, 2, 0, 1, 0, 0]), (-4, ![0, 2, 0, 0, 1, 0]),
  (-4, ![0, 2, 0, 0, 0, 1]), (16, ![4, 0, 0, 0, 0, 0]), (-16, ![3, 0, 1, 0, 0, 0]),
  (-16, ![3, 0, 0, 1, 0, 0]), (-16, ![3, 0, 0, 0, 1, 0]), (-16, ![3, 0, 0, 0, 0, 1]),
  (-32, ![2, 2, 0, 0, 0, 0]), (16, ![2, 1, 1, 0, 0, 0]), (16, ![2, 1, 0, 1, 0, 0]),
  (16, ![2, 1, 0, 0, 1, 0]), (16, ![2, 1, 0, 0, 0, 1]), (4, ![2, 0, 2, 0, 0, 0]),
  (8, ![2, 0, 1, 1, 0, 0]), (8, ![2, 0, 1, 0, 1, 0]), (8, ![2, 0, 1, 0, 0, 1]),
  (4, ![2, 0, 0, 2, 0, 0]), (8, ![2, 0, 0, 1, 1, 0]), (8, ![2, 0, 0, 1, 0, 1]),
  (4, ![2, 0, 0, 0, 2, 0]), (8, ![2, 0, 0, 0, 1, 1]), (4, ![2, 0, 0, 0, 0, 2]),
  (16, ![1, 2, 1, 0, 0, 0]), (16, ![1, 2, 0, 1, 0, 0]), (16, ![1, 2, 0, 0, 1, 0]),
  (16, ![1, 2, 0, 0, 0, 1]), (-8, ![1, 1, 2, 0, 0, 0]), (-16, ![1, 1, 1, 1, 0, 0]),
  (-16, ![1, 1, 1, 0, 1, 0]), (-16, ![1, 1, 1, 0, 0, 1]), (-8, ![1, 1, 0, 2, 0, 0]),
  (-16, ![1, 1, 0, 1, 1, 0]), (-16, ![1, 1, 0, 1, 0, 1]), (-8, ![1, 1, 0, 0, 2, 0]),
  (-16, ![1, 1, 0, 0, 1, 1]), (-8, ![1, 1, 0, 0, 0, 2]), (16, ![0, 4, 0, 0, 0, 0]),
  (-16, ![0, 3, 1, 0, 0, 0]), (-16, ![0, 3, 0, 1, 0, 0]), (-16, ![0, 3, 0, 0, 1, 0]),
  (-16, ![0, 3, 0, 0, 0, 1]), (4, ![0, 2, 2, 0, 0, 0]), (8, ![0, 2, 1, 1, 0, 0]),
  (8, ![0, 2, 1, 0, 1, 0]), (8, ![0, 2, 1, 0, 0, 1]), (4, ![0, 2, 0, 2, 0, 0]),
  (8, ![0, 2, 0, 1, 1, 0]), (8, ![0, 2, 0, 1, 0, 1]), (4, ![0, 2, 0, 0, 2, 0]),
  (8, ![0, 2, 0, 0, 1, 1]), (4, ![0, 2, 0, 0, 0, 2])]

/-- The monomial expansion of `f5`; `f5_table` proves it. -/
def table5 : List (ℤ × (Fin 4 → ℕ)) := [
  (1, ![0, 0, 0, 0]), (-3, ![1, 0, 0, 0]), (2, ![0, 1, 0, 0]), (2, ![0, 0, 1, 0]),
  (2, ![0, 0, 0, 1]), (-2, ![1, 1, 0, 0]), (-2, ![1, 0, 1, 0]), (-2, ![1, 0, 0, 1]),
  (1, ![0, 2, 0, 0]), (2, ![0, 1, 1, 0]), (2, ![0, 1, 0, 1]), (1, ![0, 0, 2, 0]),
  (2, ![0, 0, 1, 1]), (1, ![0, 0, 0, 2]), (4, ![3, 0, 0, 0]), (-4, ![2, 1, 0, 0]),
  (-4, ![2, 0, 1, 0]), (-4, ![2, 0, 0, 1]), (1, ![1, 2, 0, 0]), (2, ![1, 1, 1, 0]),
  (2, ![1, 1, 0, 1]), (1, ![1, 0, 2, 0]), (2, ![1, 0, 1, 1]), (1, ![1, 0, 0, 2])]

/-- The monomial expansion of `P3`; `P3_table` proves it. -/
def table3 : List (ℤ × (Fin 3 → ℕ)) := [
  (3, ![0, 0, 0]), (-2, ![1, 0, 0]), (-2, ![0, 1, 0]), (-2, ![0, 0, 1]), (-1, ![2, 0, 0]),
  (2, ![1, 1, 0]), (2, ![1, 0, 1]), (-1, ![0, 2, 0]), (2, ![0, 1, 1]), (-1, ![0, 0, 2])]

/-! ### Elementary properties of `u = cos 2πx` -/

theorem abs_u_le (x : UnitAddCircle) : |u x| ≤ 1 := by
  have h := Complex.abs_re_le_norm (AddCircle.fourier 1 x)
  rwa [AddCircle.fourier_apply, Circle.norm_coe] at h

theorem u_zero : u 0 = 1 := by simp [u]

theorem isTrigPoly_u {m : ℕ} (i : Fin m) :
    IsTrigPoly 1 fun x : UnitAddTorus (Fin m) => u (x i) := by
  have hc (l : ℤ) (hl : l.natAbs = 1) :
      (fun x : UnitAddTorus (Fin m) => AddCircle.fourier l (x i)) ∈ trigSpan m 1 := by
    have : (fun x : UnitAddTorus (Fin m) => AddCircle.fourier l (x i))
        = ⇑(mFourier (Pi.single i l : Fin m → ℤ)) := by
      ext x
      refine (Eq.trans (Finset.prod_eq_single i (fun j _ hj => ?_)
        fun h => absurd (mem_univ i) h) ?_).symm
      · rw [Pi.single_eq_of_ne hj, AddCircle.fourier_zero]
      · rw [Pi.single_eq_same]
    rw [this]
    refine char_mem_span (le_of_eq ?_)
    rw [l1, Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; rfl)
      fun h => absurd (mem_univ i) h, Pi.single_eq_same, hl]
  have : (fun x : UnitAddTorus (Fin m) => ((u (x i) : ℝ) : ℂ)) = (1 / 2 : ℂ) •
      ((fun x => AddCircle.fourier 1 (x i)) + fun x => AddCircle.fourier (-1) (x i)) := by
    ext x
    rw [Pi.smul_apply, Pi.add_apply, u_ofReal, smul_eq_mul]
    ring
  rw [IsTrigPoly, this]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (hc 1 rfl) (hc (-1) rfl))

/-! ### The certificate for `m = 7` -/

theorem f7_nonneg (x : UnitAddTorus (Fin 6)) : 0 ≤ f7 x := by unfold f7; positivity

/-- `f7` has degree at most `4`. -/
theorem f7_trig : IsTrigPoly 4 f7 := by
  have h i := isTrigPoly_u (m := 6) i
  exact ((h 0).sub (h 1)).sq.mul (((IsTrigPoly.const 1 1).add
    (((h 0).add (h 1)).const_mul 4)).sub
      ((((h 2).add (h 3)).add (h 4)).add (h 5) |>.const_mul 2)).sq

theorem f7_table (x : UnitAddTorus (Fin 6)) : f7 x = tableVal table7 x := by
  simp only [tableVal, table7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono,
    Fin.prod_univ_six, Matrix.cons_val, f7]
  push_cast
  ring

/-- `∑ₙ f̂7(n) t^{|supp n|} = 13 + 13t - 58t² + 128t³ - 96t⁴`. -/
theorem f7_psi (t : ℂ) : wsum (fun n => t ^ suppCard n) (fun x => (f7 x : ℂ))
    = ∑ s : Fin 5, (![13, 13, -58, 128, -96] : Fin 5 → ℂ) s * t ^ (s : ℕ) := by
  have e : ∑ s : Fin 5, (![13, 13, -58, 128, -96] : Fin 5 → ℂ) s * t ^ (s : ℕ)
      = 13 + 13 * t - 58 * t ^ 2 + 128 * t ^ 3 - 96 * t ^ 4 := by
    simp [Fin.sum_univ_five]; ring
  simp only [f7_table]
  rw [(psi_table table7 t).2, e]
  simp only [table7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_six, Matrix.cons_val, psi1_zero, psi1_one, psi1_two, psi1_three, psi1_four]
  push_cast
  ring

/-- `(a₀, …, a₄) = (13, 13, -58, 128, -96)`. -/
theorem f7_supportSum (s : Fin 5) :
    supportSum s f7 = (![13, 13, -58, 128, -96] : Fin 5 → ℂ) s := by
  rw [supportSum_eq, wsum_of_psi (trigSpan_le _ f7_trig) _ f7_psi fun j => if j = s then 1 else 0]
  simp [Fin.val_inj]

/-- `∫ f7 = 13`. -/
theorem f7_integral : ∫ x, f7 x ∂haar 6 = 13 := by
  have h := integral_eq_wsum (F := fun x => (f7 x : ℂ))
  have e : (fun n : Fin 6 → ℤ => if n = 0 then (1 : ℂ) else 0)
      = fun n => if suppCard n = 0 then 1 else 0 := by
    ext n; simp only [suppCard_eq_zero]
  rw [e, ← supportSum_eq, integral_complex_ofReal] at h
  have := f7_supportSum 0
  simp only [Fin.val_zero, Matrix.cons_val_zero] at this
  rw [this] at h
  exact_mod_cast h

/-- `Λ₇(f7) = -35/6`. -/
theorem f7_Lam : Lam f7 = -35 / 6 := by
  rw [Lam_eq, wsum_of_psi (trigSpan_le _ f7_trig) _ f7_psi fun s => (gamma (6 + 1) s : ℂ)]
  norm_num [Fin.sum_univ_five, gamma, Nat.choose]

/-- `d*(7, 0) ≤ 4`. -/
theorem dStar_seven_le : dStar 7 (fun _ => 0) ≤ 4 :=
  dStar_le_of_certificate (k := 6) (d := 4) (by norm_num) f7_trig f7_nonneg
    (by rw [f7_Lam]; norm_num)

/-! ### The certificate for `m = 5` -/

theorem f5_nonneg (x : UnitAddTorus (Fin 4)) : 0 ≤ f5 x :=
  mul_nonneg (by linarith [(abs_le.mp (abs_u_le (x 0))).1]) (sq_nonneg _)

/-- `f5` has degree at most `3`. -/
theorem f5_trig : IsTrigPoly 3 f5 := by
  have h i := isTrigPoly_u (m := 4) i
  exact ((IsTrigPoly.const 1 1).add (h 0)).mul ((((IsTrigPoly.const 1 1).sub
    ((h 0).const_mul 2)).add (h 1)).add (h 2) |>.add (h 3)).sq

theorem f5_table (x : UnitAddTorus (Fin 4)) : f5 x = tableVal table5 x := by
  simp only [tableVal, table5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono,
    Fin.prod_univ_four, Matrix.cons_val, f5]
  push_cast
  ring

/-- `∑ₙ f̂5(n) t^{|supp n|} = 5/2 + 4t - (9/2)t² + 6t³`. -/
theorem f5_psi (t : ℂ) : wsum (fun n => t ^ suppCard n) (fun x => (f5 x : ℂ))
    = ∑ s : Fin 4, (![5 / 2, 4, -9 / 2, 6] : Fin 4 → ℂ) s * t ^ (s : ℕ) := by
  have e : ∑ s : Fin 4, (![5 / 2, 4, -9 / 2, 6] : Fin 4 → ℂ) s * t ^ (s : ℕ)
      = 5 / 2 + 4 * t - 9 / 2 * t ^ 2 + 6 * t ^ 3 := by
    simp [Fin.sum_univ_four]; ring
  simp only [f5_table]
  rw [(psi_table table5 t).2, e]
  simp only [table5, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_four, Matrix.cons_val, psi1_zero, psi1_one, psi1_two, psi1_three]
  push_cast
  ring

/-- `(a₀, …, a₃) = (5/2, 4, -9/2, 6)`. -/
theorem f5_supportSum (s : Fin 4) :
    supportSum s f5 = (![5 / 2, 4, -9 / 2, 6] : Fin 4 → ℂ) s := by
  rw [supportSum_eq, wsum_of_psi (trigSpan_le _ f5_trig) _ f5_psi fun j => if j = s then 1 else 0]
  simp [Fin.val_inj]

/-- `∫ f5 = 5/2`. -/
theorem f5_integral : ∫ x, f5 x ∂haar 4 = 5 / 2 := by
  have h := integral_eq_wsum (F := fun x => (f5 x : ℂ))
  have e : (fun n : Fin 4 → ℤ => if n = 0 then (1 : ℂ) else 0)
      = fun n => if suppCard n = 0 then 1 else 0 := by
    ext n; simp only [suppCard_eq_zero]
  rw [e, ← supportSum_eq, integral_complex_ofReal] at h
  have := f5_supportSum 0
  simp only [Fin.val_zero, Matrix.cons_val_zero] at this
  rw [this] at h
  exact Complex.ofReal_injective (by rw [h]; norm_num)

/-- `Λ₅(f5) = -3/4`. -/
theorem f5_Lam : Lam f5 = -3 / 4 := by
  rw [Lam_eq, wsum_of_psi (trigSpan_le _ f5_trig) _ f5_psi fun s => (gamma (4 + 1) s : ℂ)]
  norm_num [Fin.sum_univ_four, gamma, Nat.choose]

/-- `d*(5, 0) ≤ 3`. -/
theorem dStar_five_le : dStar 5 (fun _ => 0) ≤ 3 :=
  dStar_le_of_certificate (k := 4) (d := 3) (by norm_num) f5_trig f5_nonneg
    (by rw [f5_Lam]; norm_num)

/-! ### The separators for `m = 3` and `m = 2` -/

theorem P3_expand (x : UnitAddTorus (Fin 3)) : P3 x = 3 - 2 * (u (x 0) + u (x 1) + u (x 2))
    - (u (x 0) ^ 2 + u (x 1) ^ 2 + u (x 2) ^ 2)
    + 2 * (u (x 0) * u (x 1) + u (x 0) * u (x 2) + u (x 1) * u (x 2)) := by
  have : ∑ i, ∑ l with i < l, u (x i) * u (x l)
      = u (x 0) * u (x 1) + u (x 0) * u (x 2) + u (x 1) * u (x 2) := by
    simp only [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [Fin.lt_def]
  rw [P3, this, Fin.sum_univ_three, Fin.sum_univ_three]

/-- `P3` has degree at most `2`. -/
theorem P3_trig : IsTrigPoly 2 P3 := by
  have h i := isTrigPoly_u (m := 3) i
  have h2 : IsTrigPoly 2 fun x : UnitAddTorus (Fin 3) => u (x 0) + u (x 1) + u (x 2) :=
    trigSpan_mono (by norm_num) (((h 0).add (h 1)).add (h 2))
  rw [show P3 = _ from funext P3_expand]
  exact (((IsTrigPoly.const 2 3).sub (h2.const_mul 2)).sub
    (((h 0).sq.add (h 1).sq).add (h 2).sq)).add
    ((((h 0).mul (h 1)).add ((h 0).mul (h 2))).add ((h 1).mul (h 2)) |>.const_mul 2)

theorem P3_table (x : UnitAddTorus (Fin 3)) : P3 x = tableVal table3 x := by
  simp only [tableVal, table3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, mono,
    Fin.prod_univ_three, Matrix.cons_val, P3_expand]
  push_cast
  ring

/-- `∫ P3 = 3/2`. -/
theorem P3_integral : ∫ x, P3 x ∂haar 3 = 3 / 2 := by
  have h := integral_eq_wsum (F := fun x => (P3 x : ℂ))
  have e : (fun n : Fin 3 → ℤ => if n = 0 then (1 : ℂ) else 0) = fun n => 0 ^ suppCard n := by
    ext n; simp only [zero_pow_eq, suppCard_eq_zero]
  rw [e, integral_complex_ofReal] at h
  simp only [P3_table] at h ⊢
  rw [(psi_table table3 0).2] at h
  simp only [table3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Fin.prod_univ_three, Matrix.cons_val, psi1_zero, psi1_one, psi1_two] at h
  have h' : ((∫ x, tableVal table3 x ∂haar 3 : ℝ) : ℂ) = ((3 / 2 : ℝ) : ℂ) := by
    rw [table3, h]; norm_num
  exact_mod_cast h'

/-- On `x₁ = 0` the separator is `-(u₂ - u₃)²`, and similarly on the other two faces. -/
theorem P3_face (x : UnitAddTorus (Fin 3)) :
    (x 0 = 0 → P3 x = -(u (x 1) - u (x 2)) ^ 2) ∧ (x 1 = 0 → P3 x = -(u (x 0) - u (x 2)) ^ 2) ∧
      (x 2 = 0 → P3 x = -(u (x 0) - u (x 1)) ^ 2) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> rw [P3_expand, h, u_zero] <;> ring

/-- The separator is a test of degree at most `2`. -/
theorem P3_isTest : IsTest (fun _ => 0) P3 where
  mean_pos := by rw [P3_integral]; norm_num
  nonpos := by
    rintro x ⟨i, hi⟩
    have hx : x i = 0 := norm_le_zero_iff.mp hi
    obtain ⟨h0, h1, h2⟩ := P3_face x
    fin_cases i
    · rw [h0 hx]; exact neg_nonpos.mpr (sq_nonneg _)
    · rw [h1 hx]; exact neg_nonpos.mpr (sq_nonneg _)
    · rw [h2 hx]; exact neg_nonpos.mpr (sq_nonneg _)

/-! ### Proposition 5.4 -/

/-- `d*(3, 0) = 2`. -/
theorem dStar_three : dStar 3 (fun _ => 0) = 2 :=
  le_antisymm (iInf₂_le 2 ⟨P3, P3_trig, P3_isTest⟩) (two_le_dStar 1 _ fun _ => le_rfl)

/-- `d*(2, 0) = 2`. -/
theorem dStar_two : dStar 2 (fun _ => 0) = 2 :=
  le_antisymm ((dStar_mono 2).trans dStar_three.le) (two_le_dStar 0 _ fun _ => le_rfl)

/-- `d*(6, 0) = 4`. -/
theorem dStar_six : dStar 6 (fun _ => 0) = 4 :=
  le_antisymm ((dStar_mono 6).trans dStar_seven_le) (four_le_dStar_six _ fun _ => le_rfl)

/-- `d*(7, 0) = 4`. -/
theorem dStar_seven : dStar 7 (fun _ => 0) = 4 :=
  le_antisymm dStar_seven_le (dStar_six.ge.trans (dStar_mono 6))

/-- `2 ≤ d*(4, 0) ≤ d*(5, 0) ≤ 3`. -/
theorem dStar_four_five : 2 ≤ dStar 4 (fun _ => 0) ∧
    dStar 4 (fun _ => 0) ≤ dStar 5 (fun _ => 0) ∧ dStar 5 (fun _ => 0) ≤ 3 :=
  ⟨two_le_dStar 2 _ fun _ => le_rfl, dStar_mono 4, dStar_five_le⟩

end Paper1
