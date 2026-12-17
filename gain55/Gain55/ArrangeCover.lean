module

public import Gain55.ArrangeSound
public import Gain55.ExteriorChecks
public import Gain55.PrimeJoint

@[expose] public section

/-!
The bounds (18) and (16) from finite checks. The bounded boxes of §9 are cut into four triangles.
A table satisfies its bounds if each of its tests has a certificate on each triangle. Outside of
the boxes the bounds are those of `ExteriorChecks`.
-/

noncomputable section
namespace LonelyRunner.Gain55

variable {x y : ℝ}

namespace ArrTest

/-- The test has a certificate on the triangle ABC. -/
def Pass (t : ArrTest) (A B C : ArrPt) : Prop := ∃ s, t.check A B C s = true

/-- The test has certificates on 0 ≤ x ≤ y, x ≤ X, y ≤ Y, (x ≤ X₀ or y ≤ Y₀). -/
structure Box (t : ArrTest) (b : ℕ × ℕ × ℕ × ℕ) : Prop where
  h₁ : b.1 = b.2.2.2 ∨ t.Pass ⟨0, 0, 1⟩ ⟨b.1, b.1, 1⟩ ⟨b.1, b.2.2.2, 1⟩
  h₂ : t.Pass ⟨0, 0, 1⟩ ⟨b.1, b.2.2.2, 1⟩ ⟨0, b.2.2.2, 1⟩
  h₃ : b.2.1 = b.2.2.2 ∨ t.Pass ⟨0, b.2.2.2, 1⟩ ⟨b.2.2.1, b.2.2.2, 1⟩ ⟨b.2.2.1, b.2.1, 1⟩
  h₄ : b.2.1 = b.2.2.2 ∨ t.Pass ⟨0, b.2.2.2, 1⟩ ⟨b.2.2.1, b.2.1, 1⟩ ⟨0, b.2.1, 1⟩

/-- The inequality of a test in its box. -/
theorem box_le {t : ArrTest} (ht : t.Valid) {b : ℕ × ℕ × ℕ × ℕ} (hb : t.Box b) (hX : 0 < b.1)
    (hX0 : 0 < b.2.2.1) (hXY : b.1 ≤ b.2.2.2) (hY : b.2.2.2 ≤ b.2.1) (hx : 0 < x) (hxy : x ≤ y)
    (hR : ¬ExtRegion b.1 b.2.1 b.2.2.1 b.2.2.2 x y) : t.value x y ≤ t.cap/1000000 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb
  obtain ⟨X, Y, X0, Y0⟩ := b
  simp only at h₁ h₂ h₃ h₄ hX hX0 hXY hY
  simp only [ExtRegion, not_not] at hR
  obtain ⟨hxX, hyY, hR⟩ := hR
  have hy := hx.trans_le hxy
  have hX : (0:ℝ) < X := by exact_mod_cast hX
  have hX0 : (0:ℝ) < X0 := by exact_mod_cast hX0
  have hXY : (X:ℝ) ≤ Y0 := by exact_mod_cast hXY
  have hY : (Y0:ℝ) ≤ Y := by exact_mod_cast hY
  have go {A B C : ArrPt} (h : t.Pass A B C) (hi : ArrIn A B C x y) :
      t.value x y ≤ t.cap/1000000 := let ⟨_, h⟩ := h; value_le ht h hx hy (Or.inr hxy) hi
  rcases le_or_gt y Y0 with hy0|hy0
  · rcases le_total (x*Y0) (y*X) with h|h
    · refine go h₂ (arrIn_of ?_ ?_ ?_ ?_) <;> simp [arrDet, arrSide]
      · exact mul_pos hX (hX.trans_le hXY)
      · nlinarith
      · positivity
      · linarith
    · rcases hXY.eq_or_lt with e|e
      · have e' : X = Y0 := by exact_mod_cast e
        refine go h₂ (arrIn_of ?_ ?_ ?_ ?_) <;> simp [arrDet, arrSide]
        · exact mul_pos hX (hX.trans_le hXY)
        · nlinarith
        · positivity
        · rw [← e]; nlinarith
      · have h₁ := h₁.resolve_left fun h => e.ne (by exact_mod_cast h)
        refine go h₁ (arrIn_of ?_ ?_ ?_ ?_) <;> simp [arrDet, arrSide]
        · nlinarith
        · nlinarith
        · linarith
        · nlinarith
  · have hx0 := hR.resolve_right hy0.not_ge
    have e : (Y0:ℝ) < Y := hy0.trans_le hyY
    have e' : Y ≠ Y0 := fun h => e.ne (by exact_mod_cast h.symm)
    rcases le_total (x*(Y-Y0)) ((y-Y0)*X0) with h|h
    · refine go (h₄.resolve_left e') (arrIn_of ?_ ?_ ?_ ?_) <;> simp [arrDet, arrSide]
      · nlinarith
      · nlinarith
      · nlinarith
      · linarith
    · refine go (h₃.resolve_left e') (arrIn_of ?_ ?_ ?_ ?_) <;> simp [arrDet, arrSide]
      · nlinarith
      · nlinarith
      · nlinarith
      · nlinarith

end ArrTest

/-! ### The large primes -/

namespace LargeTable
variable {t : LargeTable}

/-- The test 2K⁺ + k R_p^sh ≤ cap. -/
def arrTest (t : LargeTable) (k cap : ℕ) : ArrTest :=
  ⟨1, t.p, k, cap, true, [(t.F, .full)], [(t.F, .full)]⟩

theorem arr_valid (ht : t ∈ largeTables) (k cap : ℕ) : (t.arrTest k cap).Valid := by
  have h : ∀ t ∈ largeTables, (t.arrTest 0 0).Valid := by decide +kernel
  exact h t ht

private theorem value (ht : t ∈ largeTables) {k cap : ℕ}
    (hb : (t.arrTest k cap).Box (14, 16, 14, 16)) (hx : 0 < x) (hxy : x ≤ y)
    (hR : ¬ExtRegion 14 16 14 16 x y) :
    2*kernelKPlus (tableProfile t.F) x y + k/1000000*shiftKernel t.p x y ≤ cap/1000000 := by
  have h := ArrTest.box_le (arr_valid ht k cap) hb (by norm_num) (by norm_num) (by norm_num)
    le_rfl hx hxy hR
  have e : 2*kernelKPlus (tableProfile t.F) x y =
      pairingR (tableProfile t.F) 1 1 x y + pairingRPlus (tableProfile t.F) y x := by
    rw [kernelKPlus, ite_eq_left hxy]; ring
  simp only [ArrTest.value, arrTest, Nat.cast_one, ite_true] at h
  rw [e]
  have e₁ := extRows_one (a := t.F) (q := 1) (x := x) (y := y)
  rw [Rat.cast_one, ext_mass ht] at e₁
  rw [← e₁, ← extRowsPlus_one]
  exact h

/-- (18) for a table, from certificates for its two tests. -/
theorem bounds_of (ht : t ∈ largeTables) (hu : (t.arrTest 0 (2*t.u)).Box (14, 16, 14, 16))
    (hd : (t.arrTest (2*t.k) (2*t.d)).Box (14, 16, 14, 16)) : t.Bounds := by
  have h₁ (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
      kernelKPlus (tableProfile t.F) x y ≤ t.u/1000000 := by
    by_cases hR : ExtRegion 14 16 14 16 x y
    · exact ext_kernel ht hx hxy hR
    · have := value ht hu hx hxy hR
      push_cast at this
      linarith
  have h₂ (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : kernelKPlus (tableProfile t.F) x y +
      t.k/1000000*shiftKernel t.p x y ≤ t.d/1000000 := by
    by_cases hR : ExtRegion 14 16 14 16 x y
    · exact ext_shifted ht hx hxy hR
    · have := value ht hd hx hxy hR
      push_cast at this
      linarith
  refine ⟨fun x y hx hy => ?_, fun x y hx hy => ?_⟩ <;> rcases le_or_gt x y with h|h
  · exact h₁ x y hx h
  · rw [kernelKPlus_symm _ h.ne']; exact h₁ y x hy h.le
  · exact h₂ x y hx h
  · rw [kernelKPlus_symm _ h.ne', shiftKernel_symm]; exact h₂ y x hy h.le

end LargeTable

/-! ### The joint tests -/

namespace JointTable
variable {t : JointTable}

/-- A test of (16) with the rows f and g. -/
def arrTest (t : JointTable) (f g : List (List ℕ × ExtKind)) (k cap : ℕ) : ArrTest :=
  ⟨t.r, t.p, k, cap, false, f, g⟩

/-- Certificates for the seven tests of a joint table for x ≤ y. -/
structure ArrPass (t : JointTable) : Prop where
  u : (t.arrTest t.extW t.extW 0 (2*t.u)).Box (extBox t.p)
  d : (t.arrTest t.extW t.extW (2*t.k) (2*t.d)).Box (extBox t.p)
  wz : (t.arrTest t.extW t.extZ 0 t.m).Box (extBox t.p)
  zw : (t.arrTest t.extZ t.extW 0 t.m).Box (extBox t.p)
  oo : (t.arrTest t.extO t.extO 0 (2*t.l)).Box (extBox t.p)
  oz : (t.arrTest t.extO t.extZ 0 (2*t.l)).Box (extBox t.p)
  zo : (t.arrTest t.extZ t.extO 0 (2*t.l)).Box (extBox t.p)

private theorem ok_kind {p r : ℕ} {plus : Bool} {a : List ℕ} {g g' : ExtKind}
    (h : ArrOK p r plus (a, g)) (hg : ArrKind p g') : ArrOK p r plus (a, g') :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hg⟩

theorem arr_ok (ht : t ∈ jointTables) : 0 < t.r ∧ ∀ c, c ∈ t.extW ∨ c ∈ t.extO ∨ c ∈ t.extZ →
    ArrOK t.p t.r false c := by
  have h : ∀ t ∈ jointTables, 0 < t.r ∧ ArrOK t.p t.r false (t.W, .full) ∧
      ArrOK t.p t.r false (t.B, .full) ∧ ArrOK t.p t.r false (t.E, .full) := by decide +kernel
  obtain ⟨hr, hW, hB, hE⟩ := h t ht
  refine ⟨hr, fun c hc => ?_⟩
  simp only [extW, extO, extZ, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl|(rfl|rfl)|rfl|rfl
  exacts [hW, hB, hE, ok_kind hB rfl, ok_kind hE rfl]

private theorem box_ok (ht : t ∈ jointTables) : 0 < (extBox t.p).1 ∧ 0 < (extBox t.p).2.2.1 ∧
    (extBox t.p).1 ≤ (extBox t.p).2.2.2 ∧ (extBox t.p).2.2.2 ≤ (extBox t.p).2.1 := by
  have : ∀ t ∈ jointTables, 0 < (extBox t.p).1 ∧ 0 < (extBox t.p).2.2.1 ∧
      (extBox t.p).1 ≤ (extBox t.p).2.2.2 ∧ (extBox t.p).2.2.2 ≤ (extBox t.p).2.1 := by
    decide +kernel
  exact this t ht

private theorem value (ht : t ∈ jointTables) {f g : List (List ℕ × ExtKind)} {k cap : ℕ}
    (hf : f = t.extW ∨ f = t.extO ∨ f = t.extZ) (hg : g = t.extW ∨ g = t.extO ∨ g = t.extZ)
    (hb : (t.arrTest f g k cap).Box (extBox t.p)) (hx : 0 < x) (hxy : x ≤ y)
    (hR : ¬t.Outside x y) :
    extRows t.r f x y + extRows t.r g y x + k/1000000*shiftKernel t.p x y ≤ cap/1000000 := by
  obtain ⟨b₁, b₂, b₃, b₄⟩ := box_ok ht
  have hv : (t.arrTest f g k cap).Valid := by
    refine ⟨ext_prime ht, (arr_ok ht).1, fun c hc => (arr_ok ht).2 c ?_,
      fun c hc => (arr_ok ht).2 c ?_⟩
    · rcases hf with rfl|rfl|rfl
      exacts [Or.inl hc, Or.inr (Or.inl hc), Or.inr (Or.inr hc)]
    · rcases hg with rfl|rfl|rfl
      exacts [Or.inl hc, Or.inr (Or.inl hc), Or.inr (Or.inr hc)]
  have h := ArrTest.box_le hv hb b₁ b₂ b₃ b₄ hx hxy hR
  simpa only [ArrTest.value, arrTest, Bool.false_eq_true, ite_false] using h

variable (ht : t ∈ jointTables) (H : t.ArrPass) (hx : 0 < x) (hxy : x ≤ y)
include ht H hx hxy

private theorem in_kernel : kernelK (tableProfile t.W) t.r x y ≤ t.u/1000000 := by
  by_cases hR : t.Outside x y
  · exact ext_kernel ht hx hxy hR
  have h := value ht (Or.inl rfl) (Or.inl rfl) H.u hx hxy hR
  simp only [extW, extRows_one, ext_mass ht] at h
  push_cast at h
  rw [kernelK]
  linarith

private theorem in_shifted : kernelK (tableProfile t.W) t.r x y +
    t.k/1000000*shiftKernel t.p x y ≤ t.d/1000000 := by
  by_cases hR : t.Outside x y
  · exact ext_shifted ht hx hxy hR
  have h := value ht (Or.inl rfl) (Or.inl rfl) H.d hx hxy hR
  simp only [extW, extRows_one, ext_mass ht] at h
  push_cast at h
  rw [kernelK]
  linarith

private theorem in_mixed : pairingR (tableProfile t.W) 1 t.r x y +
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      t.m/1000000 := by
  by_cases hR : t.Outside x y
  · exact ext_mixed ht hx hxy hR
  have h := value ht (Or.inl rfl) (Or.inr (Or.inr rfl)) H.wz hx hxy hR
  simp only [extW, extZ, extRows_one, ext_mass ht, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) (hx.trans_le hxy) hx] at h
  push_cast at h
  linarith

private theorem in_mixed' :
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
      pairingR (tableProfile t.W) 1 t.r y x ≤ t.m/1000000 := by
  by_cases hR : t.Outside x y
  · exact ext_mixed' ht hx hxy hR
  have h := value ht (Or.inr (Or.inr rfl)) (Or.inl rfl) H.zw hx hxy hR
  simp only [extW, extZ, extRows_one, ext_mass ht, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) hx (hx.trans_le hxy)] at h
  push_cast at h
  linarith

private theorem in_oo :
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000) := by
  by_cases hR : t.Outside x y
  · exact ext_oo ht hx hxy hR
  have h := value ht (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl)) H.oo hx hxy hR
  simp only [extO, extRows_ro] at h
  push_cast at h
  linarith

private theorem in_oz :
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000) := by
  by_cases hR : t.Outside x y
  · exact ext_oz ht hx hxy hR
  have h := value ht (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) H.oz hx hxy hR
  simp only [extO, extZ, extRows_ro, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) (hx.trans_le hxy) hx] at h
  push_cast at h
  linarith

private theorem in_zo :
    jointRz t.p (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r x y +
    jointRo (tableProfile t.B) (tableProfile t.E) (tableMass t.B) (tableMass t.E) t.r y x ≤
      2*(t.l/1000000) := by
  by_cases hR : t.Outside x y
  · exact ext_zo ht hx hxy hR
  have h := value ht (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) H.zo hx hxy hR
  simp only [extO, extZ, extRows_ro, extRows_rz (jointTables_valid t ht).2.2
    (ext_prime ht) hx (hx.trans_le hxy)] at h
  push_cast at h
  linarith

omit hx hxy in
/-- (16) for a table, from certificates for its seven tests. -/
theorem bounds_of : t.Bounds := by
  refine ⟨⟨fun x y hx hy => ?_, fun x y hx hy => ?_⟩, fun x y hx hy => ?_, fun x y hx hy => ?_,
    fun x y hx hy => ?_⟩ <;> rcases le_total x y with h|h
  · exact in_kernel ht H hx h
  · rw [kernelK_symm]; exact in_kernel ht H hy h
  · exact in_shifted ht H hx h
  · rw [kernelK_symm, shiftKernel_symm]; exact in_shifted ht H hy h
  · exact in_mixed ht H hx h
  · rw [add_comm]; exact in_mixed' ht H hy h
  · exact in_oo ht H hx h
  · rw [add_comm]; exact in_oo ht H hy h
  · exact in_oz ht H hx h
  · rw [add_comm]; exact in_zo ht H hy h

end JointTable

end LonelyRunner.Gain55
