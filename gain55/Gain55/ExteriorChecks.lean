module

public import Gain55.ChargeCount
public import Gain55.ExteriorTables
public import Gain55.ProfileData

@[expose] public section

/-!
The unbounded part of §9 for the concrete tables. The finite checks of ExteriorTables run in the
kernel for the main test (6), the auxiliary test (7), the six joint triples in (16) and the eleven
primes of (18). Each gives its inequality for all 0 < x ≤ y outside the bounded box of §9.
-/

noncomputable section
namespace LonelyRunner.Gain55

variable {F B E : ℝ → ℝ} {α β ε r x y : ℝ} {p : ℕ}

/-! ### The row R_z as a sampled row -/

/-- The part of R_z on multiples of p, by homogeneity. -/
theorem ext_sample_mult (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) :
    quadSample (ExtKind.mult p).weight (quadRow F α r x y) x y = pairingR F α r (x/p) (y/p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h (k : ℕ) : (ExtKind.mult p).weight ((k:ℤ)+1) * quadRow F α r x y (2*((k:ℝ)+1)) =
      p * (if (p:ℤ) ∣ (k:ℤ)+1 then pairingH F α r x y (2*((k:ℝ)+1)) else 0) := by
    have e : (ExtKind.mult p).weight ((k:ℤ)+1) = if (p:ℤ) ∣ (k:ℤ)+1 then (p:ℝ) else 0 := rfl
    rw [e]
    split_ifs
    · rfl
    · simp
  rw [quadSample, tsum_congr h, tsum_mul_left, pairingH_multiples hp hx hy]
  field_simp

/-- The part of R_z on nonmultiples of p. -/
theorem ext_sample_non (hF : PairingProfile F α) (hp : 2 ≤ p) (hx : 0 < x) (hy : 0 < y) :
    quadSample (ExtKind.non p).weight (quadRow F α r x y) x y =
      (p*pairingR F α r x y - pairingR F α r (x/p) (y/p))/((p:ℝ)-1) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hp1 : (p:ℝ) - 1 ≠ 0 := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (3*x+y)
  have h0 (k : ℕ) (hk : k ∉ Finset.range M) : pairingH F α r x y (2*((k:ℝ)+1)) = 0 := by
    have : (M:ℝ) ≤ k := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hk)
    exact pairingH_of_large hF hx (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h (k : ℕ) : (ExtKind.non p).weight ((k:ℤ)+1) * quadRow F α r x y (2*((k:ℝ)+1)) =
      (p:ℝ)/((p:ℝ)-1) * (pairingH F α r x y (2*((k:ℝ)+1)) -
        (if (p:ℤ) ∣ (k:ℤ)+1 then pairingH F α r x y (2*((k:ℝ)+1)) else 0)) := by
    have e : (ExtKind.non p).weight ((k:ℤ)+1) =
        if (p:ℤ) ∣ (k:ℤ)+1 then 0 else (p:ℝ)/((p:ℝ)-1) := rfl
    rw [e]
    split_ifs
    · simp
    · rw [sub_zero]; rfl
  have hR : ∑' k : ℕ, pairingH F α r x y (2*((k:ℝ)+1)) = x*y*pairingR F α r x y := by
    rw [pairingR]
    field_simp
  rw [quadSample, tsum_congr h, tsum_mul_left, Summable.tsum_sub
    (summable_of_ne_finset_zero h0) (summable_of_ne_finset_zero (s := Finset.range M) fun k hk => by
      rw [h0 k hk, ite_self]), pairingH_multiples (by omega) hx hy, hR]
  field_simp

/-! ### The kernels of the tables as values of tests -/

variable {a b e : List ℕ} {q : ℚ}

theorem extRow_full : extRow q (a, .full) x y =
    pairingR (tableProfile a) (tableMass a) q x y := (pairingR_eq_sample ..).symm

theorem extRowPlus_full : extRowPlus (a, .full) x y = pairingRPlus (tableProfile a) x y :=
  (pairingRPlus_eq_sample ..).symm

theorem extRows_one : extRows q [(a, .full)] x y =
    pairingR (tableProfile a) (tableMass a) q x y := by
  simp [extRows, extRow_full]

theorem extRowsPlus_one : extRowsPlus [(a, .full)] x y = pairingRPlus (tableProfile a) x y := by
  simp [extRowsPlus, extRowPlus_full]

/-- The row R_o of §5. -/
theorem extRows_ro : extRows q [(b, .full), (e, .full)] x y =
    jointRo (tableProfile b) (tableProfile e) (tableMass b) (tableMass e) q x y := by
  simp [extRows, extRow_full, jointRo]

/-- The row R_z of §5. -/
theorem extRows_rz (he : TableValid e) (hp : 2 ≤ p) (hx : 0 < x) (hy : 0 < y) :
    extRows q [(b, .mult p), (e, .non p)] x y =
      jointRz p (tableProfile b) (tableProfile e) (tableMass b) (tableMass e) q x y := by
  simp only [extRows, extRow, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    jointRz]
  rw [ext_sample_mult (by omega) hx hy, ext_sample_non (tableProfile_pairing he) hp hx hy]

/-! ### The tests -/

/-- The test 2K ≤ 1.254 of (6). -/
def extMain : ExtTest where
  r := 1
  fwd := [(mainTable, .full)]
  rev := [(mainTable, .full)]
  plus := false
  p := 2
  k := 0
  cap := 1254/1000
  X := 14
  Y := 30
  X0 := 4
  Y0 := 14
  cells := 4

/-- The test 2K⁺ ≤ 2.002 of (7). -/
def extAux : ExtTest where
  r := 1
  fwd := [(auxTable, .full)]
  rev := [(auxTable, .full)]
  plus := true
  p := 2
  k := 0
  cap := 2002/1000
  X := 14
  Y := 18
  X0 := 14
  Y0 := 18
  cells := 4

/-- The bounded box X, Y, X₀, Y₀ of §9 for the joint tests at p. -/
def extBox : ℕ → ℕ × ℕ × ℕ × ℕ
  | 2 => (12, 36, 6, 12)
  | 3 => (14, 68, 8, 20)
  | 5 => (20, 88, 12, 30)
  | _ => (22, 102, 14, 32)

namespace JointTable
variable (t : JointTable)

def extTest (f g : List (List ℕ × ExtKind)) (k cap : ℕ) : ExtTest where
  r := t.r
  fwd := f
  rev := g
  plus := false
  p := t.p
  k := k/1000000
  cap := cap/1000000
  X := (extBox t.p).1
  Y := (extBox t.p).2.1
  X0 := (extBox t.p).2.2.1
  Y0 := (extBox t.p).2.2.2
  cells := 4

def extW : List (List ℕ × ExtKind) := [(t.W, .full)]
def extO : List (List ℕ × ExtKind) := [(t.B, .full), (t.E, .full)]
def extZ : List (List ℕ × ExtKind) := [(t.B, .mult t.p), (t.E, .non t.p)]

/-- The seven tests of (16) for pairs with x ≤ y. -/
def extTests : List ExtTest :=
  [t.extTest t.extW t.extW 0 (2*t.u), t.extTest t.extW t.extW (2*t.k) (2*t.d),
    t.extTest t.extW t.extZ 0 t.m, t.extTest t.extZ t.extW 0 t.m,
    t.extTest t.extO t.extO 0 (2*t.l), t.extTest t.extO t.extZ 0 (2*t.l),
    t.extTest t.extZ t.extO 0 (2*t.l)]

end JointTable

/-- The two tests of (18) for pairs with x ≤ y, with multiplier and cap in millionths. -/
def LargeTable.extTest (t : LargeTable) (k cap : ℕ) : ExtTest where
  r := 1
  fwd := [(t.F, .full)]
  rev := [(t.F, .full)]
  plus := true
  p := t.p
  k := k/1000000
  cap := cap/1000000
  X := 14
  Y := 16
  X0 := 14
  Y0 := 16
  cells := 4

theorem extMain_ok : extMain.Ok := by decide +kernel

theorem extAux_ok : extAux.Ok := by decide +kernel

theorem extJoint_ok : ∀ t ∈ jointTables, ∀ s ∈ t.extTests, s.Ok := by decide +kernel

theorem extLarge_ok : ∀ t ∈ largeTables,
    (t.extTest 0 (2*t.u)).Ok ∧ (t.extTest (2*t.k) (2*t.d)).Ok := by decide +kernel

private theorem mass_one (h : extMass a = 1) : tableMass a = 1 := by
  rw [← extMass_cast, h, Rat.cast_one]

/-! ### The main test (6) -/

theorem ext_main_mass : tableMass mainTable = 1 := mass_one (by decide +kernel)

/-- Outside the box of the main test K ≤ 0.627. -/
theorem ext_main_kernel (hx : 0 < x) (hxy : x ≤ y) (hR : ExtRegion 14 30 4 14 x y) :
    kernelK (tableProfile mainTable) 1 x y ≤ 0.627 := by
  have h := ExtTest.value_le extMain_ok hx hxy hR
  simp only [ExtTest.value, extMain, extRows_one, ext_main_mass, Bool.false_eq_true, ite_false]
    at h
  norm_num at h
  rw [kernelK]
  linarith

/-- The one-interval count R(x,y) ≤ (0.6x+1)/y used in (23). -/
theorem ext_main_row (hx : 0 < x) (hy : 0 < y) :
    pairingR (tableProfile mainTable) 1 1 x y ≤ (3/5*x+1)/y := by
  have hv := mainTable_valid
  have h := pairingR_le (r := ((1:ℚ):ℝ)) (tableProfile_quad hv) (tableMass_pos hv) (by norm_num)
    hx hy
  have hm : extMom mainTable 1 (tablePieces mainTable) ≤ 3/5 := by decide +kernel
  have hm' : (extMom mainTable 1 (tablePieces mainTable) : ℝ) ≤ 3/5 := by
    have := (Rat.cast_le (K := ℝ)).mpr hm
    norm_num at this ⊢
    exact this
  rw [← extMom_top hv, ext_main_mass, Rat.cast_one] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ hy.le)
  nlinarith

/-- The reverse row of the main test: R(y,x) ≤ 1 + 2.486/y. -/
theorem ext_main_reverse (hx : 0 < x) (hxy : x ≤ y) :
    pairingR (tableProfile mainTable) 1 1 y x ≤ 1 + 2.486/y := by
  have hv := mainTable_valid
  have h := pairingR_reverse_le (r := 1) (tableProfile_quad hv) (tableMass_pos hv) hx hxy
  have hm : extVar mainTable ≤ 2486/1000 := by decide +kernel
  have hm' : (extVar mainTable : ℝ) ≤ 2.486 := by
    have := (Rat.cast_le (K := ℝ)).mpr hm
    norm_num at this ⊢
    exact this
  rw [← extVar_cast hv.1, ext_main_mass] at h
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hm' (hx.le.trans hxy)))

theorem ext_main_large (hxy : x ≤ y) (hR : ExtRegion 14 30 4 14 x y) : 14 ≤ y := by
  by_contra! h
  refine hR ⟨?_, ?_, Or.inr ?_⟩ <;> push_cast <;> linarith

/-- The individual bounds of (6) for y ≥ 14, in particular outside the box. -/
theorem ext_main_rows (hx : 0 < x) (hxy : x ≤ y) (hy : 14 ≤ y) :
    pairingR (tableProfile mainTable) 1 1 x y ≤ 1 ∧
    pairingR (tableProfile mainTable) 1 1 y x ≤ 1.475 ∧
    (x ≤ 4/3 → pairingR (tableProfile mainTable) 1 1 x y ≤ 0.40) := by
  have hy0 : 0 < y := by linarith
  refine ⟨(ext_main_row hx hy0).trans ?_, (ext_main_reverse hx hxy).trans ?_,
    fun h => (ext_main_row hx hy0).trans ?_⟩
  · rw [div_le_one hy0]; linarith
  · have : 2.486/y ≤ 0.475 := by rw [div_le_iff₀ hy0]; linarith
    linarith
  · rw [div_le_iff₀ hy0]; linarith

/-- F(1/2) ≥ 0.41 for the main profile. -/
theorem ext_main_half : 0.41 ≤ tableProfile mainTable (1/2) := by
  have h := tableProfile_knot (m := 4) mainTable_valid (by decide)
  have e : tableKnot mainTable 4 = 1/2 := by norm_num [tableKnot, tablePieces, mainTable]
  rw [e] at h
  rw [h]
  norm_num [mainTable]

/-! ### The auxiliary test (7) -/

theorem ext_aux_mass : tableMass auxTable = 1 := mass_one (by decide +kernel)

/-- Outside the box of the auxiliary test K⁺ ≤ 1.001. -/
theorem ext_aux_kernel (hx : 0 < x) (hxy : x ≤ y) (hR : ExtRegion 14 18 14 18 x y) :
    kernelKPlus (tableProfile auxTable) x y ≤ 1.001 := by
  have h := ExtTest.value_le extAux_ok hx hxy hR
  simp only [ExtTest.value, extAux, extRows_one, extRowsPlus_one, ext_aux_mass, ite_true] at h
  norm_num at h
  rw [kernelKPlus, ite_eq_left hxy]
  linarith

/-- The one-interval count for the auxiliary profile, R(x,y) ≤ (0.64x+1)/y. -/
theorem ext_aux_row (hx : 0 < x) (hy : 0 < y) :
    pairingR (tableProfile auxTable) 1 1 x y ≤ (16/25*x+1)/y := by
  have hv := auxTable_valid
  have h := pairingR_le (r := ((1:ℚ):ℝ)) (tableProfile_quad hv) (tableMass_pos hv) (by norm_num)
    hx hy
  have hm : extMom auxTable 1 (tablePieces auxTable) ≤ 16/25 := by decide +kernel
  have hm' : (extMom auxTable 1 (tablePieces auxTable) : ℝ) ≤ 16/25 := by
    have := (Rat.cast_le (K := ℝ)).mpr hm
    norm_num at this ⊢
    exact this
  rw [← extMom_top hv, ext_aux_mass, Rat.cast_one] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ hy.le)
  nlinarith

/-- The reverse plus row of the auxiliary test: R⁺(y,x) ≤ 1 + 1.656/y. -/
theorem ext_aux_reverse (hx : 0 < x) (hxy : x ≤ y) :
    pairingRPlus (tableProfile auxTable) y x ≤ 1 + 1.656/y := by
  have hv := auxTable_valid
  have h := pairingRPlus_le (tableProfile_quad hv) hx hxy
  have hm : extVar auxTable ≤ 1656/1000 := by decide +kernel
  have hm' : (extVar auxTable : ℝ) ≤ 1.656 := by
    have := (Rat.cast_le (K := ℝ)).mpr hm
    norm_num at this ⊢
    exact this
  rw [← extVar_cast hv.1, ext_aux_mass] at h
  exact h.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hm' (hx.le.trans hxy)))

theorem ext_aux_large (hxy : x ≤ y) (hR : ExtRegion 14 18 14 18 x y) : 14 ≤ y := by
  by_contra! h
  refine hR ⟨?_, ?_, Or.inr ?_⟩ <;> push_cast <;> linarith

/-- The individual bounds of (7) for y ≥ 14, in particular outside the box. -/
theorem ext_aux_rows (hx : 0 < x) (hxy : x ≤ y) (hy : 14 ≤ y) :
    pairingR (tableProfile auxTable) 1 1 x y ≤ 1 ∧
    pairingRPlus (tableProfile auxTable) y x ≤ 1.38 ∧
    (x ≤ 4/3 → pairingR (tableProfile auxTable) 1 1 x y ≤ 0.58) := by
  have hy0 : 0 < y := by linarith
  refine ⟨(ext_aux_row hx hy0).trans ?_, (ext_aux_reverse hx hxy).trans ?_,
    fun h => (ext_aux_row hx hy0).trans ?_⟩
  · rw [div_le_one hy0]; linarith
  · have : 1.656/y ≤ 0.38 := by rw [div_le_iff₀ hy0]; linarith
    linarith
  · rw [div_le_iff₀ hy0]; linarith

/-! ### The joint tests (16) -/

namespace JointTable
variable {t : JointTable}

/-- The region outside the bounded box of §9 for the tests at p. -/
def Outside (t : JointTable) (x y : ℝ) : Prop :=
  ExtRegion (extBox t.p).1 (extBox t.p).2.1 (extBox t.p).2.2.1 (extBox t.p).2.2.2 x y

theorem ext_prime (ht : t ∈ jointTables) : 2 ≤ t.p := by
  have : ∀ t ∈ jointTables, 2 ≤ t.p := by decide +kernel
  exact this t ht

theorem ext_mass (ht : t ∈ jointTables) : tableMass t.W = 1 := by
  have : ∀ t ∈ jointTables, extMass t.W = 1 := by decide +kernel
  exact mass_one (this t ht)

private theorem value {f g : List (List ℕ × ExtKind)} {k cap : ℕ} (ht : t ∈ jointTables)
    (hs : t.extTest f g k cap ∈ t.extTests) (hx : 0 < x) (hxy : x ≤ y) (hR : t.Outside x y) :
    extRows t.r f x y + extRows t.r g y x + k/1000000 * shiftKernel t.p x y ≤ cap/1000000 := by
  have h := ExtTest.value_le (extJoint_ok t ht _ hs) hx hxy hR
  simpa [ExtTest.value, extTest] using h

variable (ht : t ∈ jointTables) (hx : 0 < x) (hxy : x ≤ y) (hR : t.Outside x y)
include ht hx hxy hR

/-- K_W ≤ u outside the box. -/
theorem ext_kernel : kernelK (tableProfile t.W) t.r x y ≤ t.u/1000000 := by
  have h := value ht (f := t.extW) (g := t.extW) (k := 0) (cap := 2*t.u) (by simp [extTests])
    hx hxy hR
  simp only [extW, extRows_one, ext_mass ht] at h
  push_cast at h
  rw [kernelK]
  linarith

/-- K_W + k R_p^sh ≤ d' outside the box. -/
theorem ext_shifted : kernelK (tableProfile t.W) t.r x y + t.k/1000000 * shiftKernel t.p x y ≤
    t.d/1000000 := by
  have h := value ht (f := t.extW) (g := t.extW) (k := 2*t.k) (cap := 2*t.d) (by simp [extTests])
    hx hxy hR
  simp only [extW, extRows_one, ext_mass ht] at h
  push_cast at h
  rw [kernelK]
  linarith

/-- R_W(x,y) + R_z(y,x) ≤ m outside the box. -/
theorem ext_mixed : pairingR (tableProfile t.W) 1 t.r x y +
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      t.m/1000000 := by
  have h := value ht (f := t.extW) (g := t.extZ) (k := 0) (cap := t.m) (by simp [extTests])
    hx hxy hR
  simp only [extW, extZ, extRows_one, ext_mass ht, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) (hx.trans_le hxy) hx] at h
  push_cast at h
  linarith

/-- R_z(x,y) + R_W(y,x) ≤ m outside the box. -/
theorem ext_mixed' :
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
      pairingR (tableProfile t.W) 1 t.r y x ≤ t.m/1000000 := by
  have h := value ht (f := t.extZ) (g := t.extW) (k := 0) (cap := t.m) (by simp [extTests])
    hx hxy hR
  simp only [extW, extZ, extRows_one, ext_mass ht, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) hx (hx.trans_le hxy)] at h
  push_cast at h
  linarith

/-- R_o(x,y) + R_o(y,x) ≤ 2l outside the box. -/
theorem ext_oo :
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000) := by
  have h := value ht (f := t.extO) (g := t.extO) (k := 0) (cap := 2*t.l) (by simp [extTests])
    hx hxy hR
  simp only [extO, extRows_ro] at h
  push_cast at h
  linarith

/-- R_o(x,y) + R_z(y,x) ≤ 2l outside the box. -/
theorem ext_oz :
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000) := by
  have h := value ht (f := t.extO) (g := t.extZ) (k := 0) (cap := 2*t.l) (by simp [extTests])
    hx hxy hR
  simp only [extO, extZ, extRows_ro, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) (hx.trans_le hxy) hx] at h
  push_cast at h
  linarith

/-- R_z(x,y) + R_o(y,x) ≤ 2l outside the box. -/
theorem ext_zo :
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000) := by
  have h := value ht (f := t.extZ) (g := t.extO) (k := 0) (cap := 2*t.l) (by simp [extTests])
    hx hxy hR
  simp only [extO, extZ, extRows_ro, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) hx (hx.trans_le hxy)] at h
  push_cast at h
  linarith

end JointTable

/-! ### The large primes (18) -/

namespace LargeTable
variable {t : LargeTable}

theorem ext_mass (ht : t ∈ largeTables) : tableMass t.F = 1 := by
  have : ∀ t ∈ largeTables, extMass t.F = 1 := by decide +kernel
  exact mass_one (this t ht)

variable (ht : t ∈ largeTables) (hx : 0 < x) (hxy : x ≤ y) (hR : ExtRegion 14 16 14 16 x y)
include ht hx hxy hR

/-- K⁺ ≤ u outside the box. -/
theorem ext_kernel : kernelKPlus (tableProfile t.F) x y ≤ t.u/1000000 := by
  have h := ExtTest.value_le (extLarge_ok t ht).1 hx hxy hR
  simp only [ExtTest.value, extTest, extRows_one, extRowsPlus_one, ext_mass ht, ite_true] at h
  push_cast at h
  rw [kernelKPlus, ite_eq_left hxy]
  linarith

/-- K⁺ + k R_p^sh ≤ d' outside the box. -/
theorem ext_shifted : kernelKPlus (tableProfile t.F) x y + t.k/1000000 * shiftKernel t.p x y ≤
    t.d/1000000 := by
  have h := ExtTest.value_le (extLarge_ok t ht).2 hx hxy hR
  simp only [ExtTest.value, extTest, extRows_one, extRowsPlus_one, ext_mass ht, ite_true] at h
  push_cast at h
  rw [kernelKPlus, ite_eq_left hxy]
  linarith

end LargeTable

end LonelyRunner.Gain55
