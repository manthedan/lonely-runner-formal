module

public import Gain55.ArrangeCertMain
public import Gain55.ExteriorChecks
public import Gain55.HighDefs

@[expose] public section

/-!
The bounds (6) for the main profile and (7) for the auxiliary profile. The bounded boxes of §9 are
polygons, cut into the triangles of `ArrangeCertMain`. Outside of the boxes the bounds are those of
`ExteriorChecks`.
-/

noncomputable section
namespace LonelyRunner.Gain55

variable {x y : ℝ}

local macro "sides" : tactic => `(tactic| (norm_num [arrDet, arrSide]; try linarith))

/-! ### The main profile -/

private theorem main_ok (cap : ℕ) :
    (arrMainK cap).Valid ∧ (arrMainR cap).Valid ∧ (arrMainS cap).Valid := by
  have h : (arrMainK 0).Valid := by decide +kernel
  exact ⟨h, ⟨h.1, h.2.1, h.2.2.1, by simp [arrMainR]⟩, ⟨h.1, h.2.1, by simp [arrMainS], h.2.2.2⟩⟩

private theorem main_value (hx : 0 < x) (hy : 0 < y) {cap : ℕ} {A B C : ArrPt} {s : ArrTree}
    (h : (arrMainK cap).check A B C s = true) (hi : ArrIn A B C x y) :
    kernelK mainF 1 x y ≤ cap/2000000 := by
  have h := ArrTest.value_le (main_ok cap).1 h hx hy (Or.inl rfl) hi
  have e {x y : ℝ} := extRows_one (a := mainTable) (q := 1) (x := x) (y := y)
  simp only [ext_main_mass, Rat.cast_one] at e
  simp only [ArrTest.value, arrMainK, Nat.cast_one, Bool.false_eq_true, ite_false, e,
    Nat.cast_zero, zero_div, zero_mul, add_zero] at h
  rw [kernelK, mainF]
  linarith

private theorem main_row (hx : 0 < x) (hy : 0 < y) {cap : ℕ} {A B C : ArrPt} {s : ArrTree}
    (h : (arrMainR cap).check A B C s = true) (hi : ArrIn A B C x y) :
    pairingR mainF 1 1 x y ≤ cap/1000000 := by
  have h := ArrTest.value_le (main_ok cap).2.1 h hx hy (Or.inl rfl) hi
  have e {x y : ℝ} := extRows_one (a := mainTable) (q := 1) (x := x) (y := y)
  simp only [ext_main_mass, Rat.cast_one] at e
  have z : extRows 1 [] y x = 0 := rfl
  rw [mainF]
  simpa only [ArrTest.value, arrMainR, Nat.cast_one, Bool.false_eq_true, ite_false, e,
    Nat.cast_zero, zero_div, zero_mul, add_zero, z] using h

private theorem main_reverse (hx : 0 < x) (hy : 0 < y) {cap : ℕ} {A B C : ArrPt} {s : ArrTree}
    (h : (arrMainS cap).check A B C s = true) (hi : ArrIn A B C x y) :
    pairingR mainF 1 1 y x ≤ cap/1000000 := by
  have h := ArrTest.value_le (main_ok cap).2.2 h hx hy (Or.inl rfl) hi
  have e {x y : ℝ} := extRows_one (a := mainTable) (q := 1) (x := x) (y := y)
  simp only [ext_main_mass, Rat.cast_one] at e
  have z : extRows 1 [] x y = 0 := rfl
  rw [mainF]
  simpa only [ArrTest.value, arrMainS, Nat.cast_one, Bool.false_eq_true, ite_false, e,
    Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add, z] using h

private theorem near (hx : 0 < x) (hxy : x ≤ y) (h : y ≤ 2/3) : kernelK mainF 1 x y ≤ 0.55 := by
  refine (main_value hx (hx.trans_le hxy) arr_main_near_1 (arrIn_of ?_ ?_ ?_ ?_)).trans
    (by norm_num) <;> sides

private theorem far (hx : 0 < x) (hxy : x ≤ y) (h : 4/3 ≤ x ∨ 4 ≤ y) :
    kernelK mainF 1 x y ≤ 0.627 := by
  have hy := hx.trans_le hxy
  by_cases hR : ExtRegion 14 30 4 14 x y
  · exact ext_main_kernel hx hxy hR
  simp only [ExtRegion, not_not] at hR
  push_cast at hR
  obtain ⟨h₁, h₂, h₃⟩ := hR
  rcases lt_or_ge y 4 with g|g
  · refine (main_value hx hy arr_main_far_1 (arrIn_of ?_ ?_ ?_ ?_)).trans (by norm_num)
    · sides
    · sides
    · have : 4/3 ≤ x := h.elim id fun h => by linarith
      sides
    · sides
  rcases le_or_gt y 14 with g'|g'
  · refine (arrIn_quad (A := ⟨0, 4, 1⟩) (B := ⟨4, 4, 1⟩) (C := ⟨14, 14, 1⟩) (D := ⟨0, 14, 1⟩)
      ?_ ?_ ?_ ?_ ?_ ?_).elim (fun h => (main_value hx hy arr_main_far_2 h).trans (by norm_num))
      fun h => (main_value hx hy arr_main_far_3 h).trans (by norm_num)
    all_goals sides
  · have : x ≤ 4 := h₃.elim id fun h => by linarith
    refine (arrIn_quad (A := ⟨0, 14, 1⟩) (B := ⟨4, 14, 1⟩) (C := ⟨4, 30, 1⟩) (D := ⟨0, 30, 1⟩)
      ?_ ?_ ?_ ?_ ?_ ?_).elim (fun h => (main_value hx hy arr_main_far_4 h).trans (by norm_num))
      fun h => (main_value hx hy arr_main_far_5 h).trans (by norm_num)
    all_goals sides

private theorem middle (hx : 0 < x) (hxy : x ≤ y) (h : 1.9 ≤ y) :
    kernelK mainF 1 x y ≤ 0.90 := by
  have hy := hx.trans_le hxy
  by_cases g : 4/3 ≤ x ∨ 4 ≤ y
  · exact (far hx hxy g).trans (by norm_num)
  push Not at g
  refine (arrIn_quad (A := ⟨0, 19, 10⟩) (B := ⟨40, 57, 30⟩) (C := ⟨4, 12, 3⟩) (D := ⟨0, 4, 1⟩)
    ?_ ?_ ?_ ?_ ?_ ?_).elim (fun h => (main_value hx hy arr_main_middle_1 h).trans (by norm_num))
    fun h => (main_value hx hy arr_main_middle_2 h).trans (by norm_num)
  all_goals sides

private theorem kernel (hx : 0 < x) (hxy : x ≤ y) : kernelK mainF 1 x y ≤ 1.0004 := by
  have hy := hx.trans_le hxy
  rcases le_total y (2/3) with g₁|g₁
  · exact (near hx hxy g₁).trans (by norm_num)
  rcases le_total 1.9 y with g₂|g₂
  · exact (middle hx hxy g₂).trans (by norm_num)
  rcases le_total (4/3) x with g₃|g₃
  · exact (far hx hxy (Or.inl g₃)).trans (by norm_num)
  rcases le_total y (2/3 + x/2) with g|g
  · refine (main_value hx hy arr_main_kernel_1 (arrIn_of ?_ ?_ ?_ ?_)).trans (by norm_num) <;> sides
  · refine (arrIn_quad (A := ⟨0, 2, 3⟩) (B := ⟨4, 4, 3⟩) (C := ⟨40, 57, 30⟩) (D := ⟨0, 19, 10⟩)
      ?_ ?_ ?_ ?_ ?_ ?_).elim (fun h => (main_value hx hy arr_main_kernel_2 h).trans (by norm_num))
      fun h => (main_value hx hy arr_main_kernel_3 h).trans (by norm_num)
    all_goals sides

/-- The bounds (6). -/
theorem mainBounds : MainBounds mainF where
  kernel _ _ hx hxy := kernel hx hxy
  far _ _ hx hxy h := far hx hxy h
  middle _ _ hx hxy h := middle hx hxy h
  near _ _ hx hxy h := near hx hxy h
  row x y hx hxy := by
    rcases le_total 14 y with g|g
    · exact (ext_main_rows hx hxy g).1.trans (by norm_num)
    · refine (main_row hx (hx.trans_le hxy) arr_main_row_1 (arrIn_of ?_ ?_ ?_ ?_)).trans
        (by norm_num) <;> sides
  reverse x y hx hxy := by
    rcases le_total 14 y with g|g
    · exact (ext_main_rows hx hxy g).2.1
    · refine (main_reverse hx (hx.trans_le hxy) arr_main_rev_1 (arrIn_of ?_ ?_ ?_ ?_)).trans
        (by norm_num) <;> sides
  mixed x y hx h hy := by
    rcases le_total 14 y with g|g
    · exact (ext_main_rows hx (by linarith) g).2.2 h
    · have hy' : 0 < y := by linarith
      refine (arrIn_quad (A := ⟨0, 2, 1⟩) (B := ⟨4, 6, 3⟩) (C := ⟨4, 42, 3⟩) (D := ⟨0, 14, 1⟩)
        ?_ ?_ ?_ ?_ ?_ ?_).elim (fun h => (main_row hx hy' arr_main_mixed_1 h).trans (by norm_num))
        fun h => (main_row hx hy' arr_main_mixed_2 h).trans (by norm_num)
      all_goals sides

/-! ### The auxiliary profile -/

private theorem aux_ok (cap : ℕ) :
    (arrAuxK cap).Valid ∧ (arrAuxR cap).Valid ∧ (arrAuxS cap).Valid := by
  have h : (arrAuxK 0).Valid := by decide +kernel
  exact ⟨h, ⟨h.1, h.2.1, h.2.2.1, by simp [arrAuxR]⟩, ⟨h.1, h.2.1, by simp [arrAuxS], h.2.2.2⟩⟩

private theorem aux_value (hx : 0 < x) (hxy : x ≤ y) {cap : ℕ} {A B C : ArrPt} {s : ArrTree}
    (h : (arrAuxK cap).check A B C s = true) (hi : ArrIn A B C x y) :
    kernelKPlus auxF x y ≤ cap/2000000 := by
  have h := ArrTest.value_le (aux_ok cap).1 h hx (hx.trans_le hxy) (Or.inl rfl) hi
  have e {x y : ℝ} := extRows_one (a := auxTable) (q := 1) (x := x) (y := y)
  simp only [ext_aux_mass, Rat.cast_one] at e
  simp only [ArrTest.value, arrAuxK, Nat.cast_one, ite_true, e, extRowsPlus_one,
    Nat.cast_zero, zero_div, zero_mul, add_zero] at h
  rw [kernelKPlus, ite_eq_left hxy, auxF]
  linarith

private theorem aux_row (hx : 0 < x) (hy : 0 < y) {cap : ℕ} {A B C : ArrPt} {s : ArrTree}
    (h : (arrAuxR cap).check A B C s = true) (hi : ArrIn A B C x y) :
    pairingR auxF 1 1 x y ≤ cap/1000000 := by
  have h := ArrTest.value_le (aux_ok cap).2.1 h hx hy (Or.inl rfl) hi
  have e {x y : ℝ} := extRows_one (a := auxTable) (q := 1) (x := x) (y := y)
  simp only [ext_aux_mass, Rat.cast_one] at e
  have z : extRowsPlus [] y x = 0 := rfl
  rw [auxF]
  simpa only [ArrTest.value, arrAuxR, Nat.cast_one, ite_true, e,
    Nat.cast_zero, zero_div, zero_mul, add_zero, z] using h

private theorem aux_reverse (hx : 0 < x) (hy : 0 < y) {cap : ℕ} {A B C : ArrPt} {s : ArrTree}
    (h : (arrAuxS cap).check A B C s = true) (hi : ArrIn A B C x y) :
    pairingRPlus auxF y x ≤ cap/1000000 := by
  have h := ArrTest.value_le (aux_ok cap).2.2 h hx hy (Or.inl rfl) hi
  have z : extRows 1 [] x y = 0 := rfl
  rw [auxF]
  simpa only [ArrTest.value, arrAuxS, Nat.cast_one, ite_true, extRowsPlus_one,
    Nat.cast_zero, zero_div, zero_mul, add_zero, zero_add, z] using h

/-- The bounds (7). -/
theorem auxBounds : AuxBounds auxF where
  kernel x y hx hxy := by
    by_cases hR : ExtRegion 14 18 14 18 x y
    · exact ext_aux_kernel hx hxy hR
    simp only [ExtRegion, not_not] at hR
    push_cast at hR
    obtain ⟨h₁, h₂, -⟩ := hR
    rcases le_total (9*x) (7*y) with g|g
    · refine (aux_value hx hxy arr_aux_kernel_2 (arrIn_of ?_ ?_ ?_ ?_)).trans
        (by norm_num) <;> sides
    · refine (aux_value hx hxy arr_aux_kernel_1 (arrIn_of ?_ ?_ ?_ ?_)).trans
        (by norm_num) <;> sides
  row x y hx hxy := by
    rcases le_total 14 y with g|g
    · exact (ext_aux_rows hx hxy g).1.trans (by norm_num)
    · refine (aux_row hx (hx.trans_le hxy) arr_aux_row_1 (arrIn_of ?_ ?_ ?_ ?_)).trans
        (by norm_num) <;> sides
  reverse x y hx hxy := by
    rcases le_total 14 y with g|g
    · exact (ext_aux_rows hx hxy g).2.1
    · refine (aux_reverse hx (hx.trans_le hxy) arr_aux_rev_1 (arrIn_of ?_ ?_ ?_ ?_)).trans
        (by norm_num) <;> sides
  mixed x y hx h hy := by
    rcases le_total 14 y with g|g
    · exact (ext_aux_rows hx (by linarith) g).2.2 h
    · have hy' : 0 < y := by linarith
      refine (arrIn_quad (A := ⟨0, 2, 1⟩) (B := ⟨4, 6, 3⟩) (C := ⟨4, 42, 3⟩) (D := ⟨0, 14, 1⟩)
        ?_ ?_ ?_ ?_ ?_ ?_).elim (fun h => (aux_row hx hy' arr_aux_mixed_1 h).trans (by norm_num))
        fun h => (aux_row hx hy' arr_aux_mixed_2 h).trans (by norm_num)
      all_goals sides

end LonelyRunner.Gain55
