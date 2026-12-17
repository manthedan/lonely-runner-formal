module

public import Gain55.Arrange

@[expose] public section

/-!
Soundness of the check of `Arrange`: the shift term of (9), the test of a triangle, the cuts, and
the resulting bound for a test on a triangle.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

variable {p r : ℕ} {plus : Bool} {c : List ℕ × ExtKind} {A B C : ArrPt} {x y μ₁ μ₂ μ₃ : ℝ}

/-! ### The shift term -/

/-- The form of p(p-1)t² - d_p(t) on m ≤ pt ≤ m+1, at T = 2tQ. -/
private def shiftLine (p m : ℕ) (T Q : ℝ) : ℝ :=
  (p*(m-m/p) : ℕ)*T - (m*(m+1) - p*(m/p*(m/p+1)) : ℕ)*Q

private theorem shiftLine_eq (p m : ℕ) (T Q : ℝ) : shiftLine p m T Q =
    p*(m - (m/p : ℕ))*T - ((m:ℝ)*(m+1) - p*((m/p : ℕ)*((m/p : ℕ)+1)))*Q := by
  have h1 : m/p ≤ m := Nat.div_le_self _ _
  have h2 : p*(m/p*(m/p+1)) ≤ m*(m+1) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_div_le _ _) (Nat.succ_le_succ h1)
  rw [shiftLine, Nat.cast_sub h2]
  push_cast [Nat.cast_sub h1]
  ring

private theorem shiftLine_succ (m : ℕ) (T Q : ℝ) :
    shiftLine p (m+1) T Q - shiftLine p m T Q = if p ∣ m+1 then 0 else p*T - 2*(m+1)*Q := by
  rw [shiftLine_eq, shiftLine_eq, Nat.succ_div]
  split_ifs with h
  · have h1 : p*(m/p+1) = m+1 := by
      have := Nat.mul_div_cancel' h
      rwa [Nat.succ_div, ite_eq_left h] at this
    have h1 : (p:ℝ)*((m/p : ℕ)+1) = m+1 := by exact_mod_cast h1
    push_cast
    linear_combination (2*Q)*h1
  · push_cast; ring

/-- The line of the right piece is the largest. -/
private theorem shiftLine_le {m : ℕ} {T Q : ℝ} (hQ : 0 ≤ Q) (h1 : 2*m*Q ≤ p*T)
    (h2 : p*T ≤ 2*(m+1)*Q) (j : ℕ) : shiftLine p j T Q ≤ shiftLine p m T Q := by
  refine arr_peak (f := fun j => shiftLine p j T Q) (n := j) (fun i hi => ?_) (fun i hi _ => ?_)
    le_rfl <;> have e := shiftLine_succ (p := p) i T Q <;> split_ifs at e with hd
  · exact (sub_eq_zero.mp e).ge
  · have hi : (i:ℝ) + 1 ≤ m := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right hi hQ
    linarith
  · exact (sub_eq_zero.mp e).le
  · have hi : (m:ℝ) ≤ i := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right hi hQ
    linarith

private theorem shiftD_line (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) :
    p*(p-1)*t^2 - shiftD p t = shiftLine p ⌊p*t⌋₊ (2*t) 1 := by
  have e : ⌊t⌋₊ = ⌊p*t⌋₊/p := (Nat.cast_mul_floor_div_cancel hp.ne' t).symm
  have f {a : ℝ} (ha : 0 ≤ a) : fractPhi a = (a-⌊a⌋₊)*(1-(a-⌊a⌋₊)) := by
    rw [fractPhi, Int.fract, ← natCast_floor_eq_intCast_floor ha]
  rw [shiftD, f ht, f (by positivity), shiftLine_eq, ← e]
  ring

private theorem shiftD_piece (hp : 0 < p) {t : ℝ} (ht : 0 ≤ t) (j : ℕ) :
    2*⌊p*t⌋₊*(1:ℝ) ≤ p*(2*t) ∧ p*(2*t) ≤ 2*(⌊p*t⌋₊+1)*1 ∧
    shiftLine p j (2*t) 1 ≤ p*(p-1)*t^2 - shiftD p t := by
  have h0 : 0 ≤ p*t := by positivity
  have h1 := Nat.floor_le h0
  have h2 := (Nat.lt_floor_add_one (p*t)).le
  refine ⟨by linarith, by linarith, ?_⟩
  rw [shiftD_line hp ht]
  exact shiftLine_le zero_le_one (by linarith) (by linarith) j

private theorem vertex_piece (hA : 1 ≤ A.q) (j : ℕ) :
    shiftLine p j (A.x+A.y) A.q ≤ shiftLine p (p*(A.x+A.y)/(2*A.q)) (A.x+A.y) A.q := by
  set m := p*(A.x+A.y)/(2*A.q) with hm
  have h1 : m*(2*A.q) ≤ p*(A.x+A.y) := Nat.div_mul_le_self _ _
  have h2 : p*(A.x+A.y) < (2*A.q)*(m+1) := Nat.lt_mul_div_succ _ (by omega)
  have h1 : ((m*(2*A.q) : ℕ) : ℝ) ≤ (p*(A.x+A.y) : ℕ) := Nat.cast_le.mpr h1
  have h2 : ((p*(A.x+A.y) : ℕ) : ℝ) ≤ ((2*A.q)*(m+1) : ℕ) := Nat.cast_le.mpr h2.le
  push_cast at h1 h2
  exact shiftLine_le (Nat.cast_nonneg _) (by linarith) (by linarith) j

/-- The vertex values of the shift term. -/
private theorem shift_spec (hp : 2 ≤ p) (k₂ : ℕ) (hA : 1 ≤ A.q) (hB : 1 ≤ B.q) (hC : 1 ≤ C.q) :
    ∃ s₁ s₂ s₃ : ℕ, (∀ b₁ b₂ b₃ k, arrShift p k₂ A B C b₁ b₂ b₃ k =
        k (b₁+k₂*s₁) (b₂+k₂*s₂) (b₃+k₂*s₃)) ∧
      ∀ x y μ₁ μ₂ μ₃ : ℝ, 0 < x → x ≤ y → ArrWt A B C x y μ₁ μ₂ μ₃ →
        p*(p-1)*(x*y)*(1 + shiftKernel p x y) ≤ μ₁*s₁ + μ₂*s₂ + μ₃*s₃ := by
  set j := p*((A.y+B.y+C.y) - (A.x+B.x+C.x))/(2*(A.q+B.q+C.q)) with hj
  let m (P : ArrPt) := p*(P.x+P.y)/(2*P.q)
  let s (P : ArrPt) := (p*(m P-m P/p)*(P.x+P.y) + (j*(j+1) - p*(j/p*(j/p+1)))*P.q +
    p*(j-j/p)*P.x) - ((m P*(m P+1) - p*(m P/p*(m P/p+1)))*P.q + p*(j-j/p)*P.y)
  refine ⟨s A, s B, s C, fun b₁ b₂ b₃ k => ?_, fun x y μ₁ μ₂ μ₃ hx hxy hw => ?_⟩
  · simp only [arrShift, arrPiece_eq, arrForce_eq]; rfl
  obtain ⟨h₁, h₂, h₃, hX, hY, hq⟩ := hw
  have hp0 : 0 < p := by omega
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hy := hx.trans_le hxy
  have hs (P : ArrPt) : shiftLine p (m P) (P.x+P.y) P.q - shiftLine p j (P.y-P.x) P.q ≤ s P := by
    refine le_trans (le_of_eq ?_) (arr_sub_le_cast _ _)
    rw [shiftLine, shiftLine]; push_cast; ring
  have e1 : p*(p-1)*(x*y)*(1 + shiftKernel p x y) =
      (p*(p-1)*((x+y)/2)^2 - shiftD p ((x+y)/2)) -
        (p*(p-1)*((y-x)/2)^2 - shiftD p ((y-x)/2)) := by
    rw [shiftKernel, abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ y-x)]
    have : (p:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  have e2 := (shiftD_piece hp0 (t := (y-x)/2) (by linarith) j).2.2
  have e3 (n : ℕ) : shiftLine p n (x+y) 1 = μ₁*shiftLine p n (A.x+A.y) A.q +
      μ₂*shiftLine p n (B.x+B.y) B.q + μ₃*shiftLine p n (C.x+C.y) C.q := by
    simp only [shiftLine]; rw [hX, hY]; linear_combination
      -((n*(n+1) - p*(n/p*(n/p+1)) : ℕ) : ℝ)*hq
  have e4 (n : ℕ) : shiftLine p n (y-x) 1 = μ₁*shiftLine p n (A.y-A.x) A.q +
      μ₂*shiftLine p n (B.y-B.x) B.q + μ₃*shiftLine p n (C.y-C.x) C.q := by
    simp only [shiftLine]; rw [hX, hY]; linear_combination
      -((n*(n+1) - p*(n/p*(n/p+1)) : ℕ) : ℝ)*hq
  rw [mul_div_cancel₀ _ two_ne_zero, e4] at e2
  rw [e1, shiftD_line hp0 (by linarith : 0 ≤ (x+y)/2), mul_div_cancel₀ _ two_ne_zero, e3]
  set n := ⌊p*((x+y)/2)⌋₊
  have f₁ := mul_le_mul_of_nonneg_left
    ((sub_le_sub_right (vertex_piece hA n) _).trans (hs A)) h₁
  have f₂ := mul_le_mul_of_nonneg_left
    ((sub_le_sub_right (vertex_piece hB n) _).trans (hs B)) h₂
  have f₃ := mul_le_mul_of_nonneg_left
    ((sub_le_sub_right (vertex_piece hC n) _).trans (hs C)) h₃
  linarith

/-! ### The test of a triangle -/

private theorem final_spec {D b₁ b₂ b₃ : ℕ} (h : arrFinal D A B C b₁ b₂ b₃ = true)
    (hw : ArrWt A B C x y μ₁ μ₂ μ₃) : μ₁*b₁ + μ₂*b₂ + μ₃*b₃ ≤ D*(x*y) := by
  simp only [arrFinal, arrPair, arrAnd_iff, arr_ble_iff, Nat.add_eq, Nat.mul_eq] at h
  obtain ⟨h₁, h₂, h₃, hX, hY, hq⟩ := hw
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆⟩ := h
  have c {P Q : ArrPt} {u v : ℕ} (h : u*Q.q + v*P.q ≤ D*(P.x*Q.y + Q.x*P.y)) :
      (u:ℝ)*Q.q + v*P.q ≤ D*(P.x*Q.y + Q.x*P.y) := by exact_mod_cast h
  have f₁ := mul_le_mul_of_nonneg_left (c e₁) (mul_nonneg h₁ h₁)
  have f₂ := mul_le_mul_of_nonneg_left (c e₂) (mul_nonneg h₂ h₂)
  have f₃ := mul_le_mul_of_nonneg_left (c e₃) (mul_nonneg h₃ h₃)
  have f₄ := mul_le_mul_of_nonneg_left (c e₄) (mul_nonneg h₁ h₂)
  have f₅ := mul_le_mul_of_nonneg_left (c e₅) (mul_nonneg h₂ h₃)
  have f₆ := mul_le_mul_of_nonneg_left (c e₆) (mul_nonneg h₁ h₃)
  have e : μ₁*b₁ + μ₂*b₂ + μ₃*b₃ =
      (μ₁*b₁ + μ₂*b₂ + μ₃*b₃)*(μ₁*A.q + μ₂*B.q + μ₃*C.q) := by rw [← hq, mul_one]
  rw [e, hX, hY]
  linarith

/-- The triangle contains the point (x,y). -/
def ArrIn (A B C : ArrPt) (x y : ℝ) : Prop := ∃ μ₁ μ₂ μ₃, ArrWt A B C x y μ₁ μ₂ μ₃

private theorem leaf_spec {f g : List (List ℕ × ExtKind)} (hf : ∀ c ∈ f, ArrOK p r false c)
    (hg : ∀ c ∈ g, ArrOK p r plus c) (hp : 2 ≤ p) (hr : 0 < r) {k cap : ℕ}
    (h : arrLeaf p k (2*(p*(p-1))*(cap+k)) (f.map (arrRowOf p r false))
      (g.map (arrRowOf p r plus)) A B C = true)
    (hx : 0 < x) (hy : 0 < y) (hxy : k = 0 ∨ x ≤ y) (hw : ArrIn A B C x y) :
    (f.map fun c => arrPart r false c x y).sum + (g.map fun c => arrPart r plus c y x).sum +
      k/1000000*shiftKernel p x y ≤ cap/1000000 := by
  obtain ⟨μ₁, μ₂, μ₃, hw⟩ := hw
  simp only [arrLeaf, arrAnd_iff, arr_ble_iff, arrMk_eq] at h
  obtain ⟨hA, hB, hC, h⟩ := h
  obtain ⟨s₁, s₂, s₃, e, hs⟩ := arrRows_spec hf hp hr hA hB hC
  obtain ⟨t₁, t₂, t₃, e', ht⟩ := arrRows_spec (A := ⟨A.y, A.x, A.q⟩) (B := ⟨B.y, B.x, B.q⟩)
    (C := ⟨C.y, C.x, C.q⟩) hg hp hr hA hB hC
  rw [e, e', arrSel_eq] at h
  have hs := hs x y μ₁ μ₂ μ₃ hx hy hw
  have ht := ht y x μ₁ μ₂ μ₃ hy hx ⟨hw.h₁, hw.h₂, hw.h₃, hw.y, hw.x, hw.q⟩
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hd : 0 < (p:ℝ)*(p-1)*(x*y) := mul_pos (mul_pos (by linarith) (by linarith))
    (mul_pos hx hy)
  have hD : ((2*(p*(p-1))*(cap+k) : ℕ) : ℝ) = 2*(p*(p-1))*(cap+k) := by
    push_cast [Nat.cast_sub (show 1 ≤ p by omega)]; ring
  set F := (f.map fun c => arrPart r false c x y).sum
  set G := (g.map fun c => arrPart r plus c y x).sum
  suffices h : p*(p-1)*(x*y)*(1000000*(F + G) + k*shiftKernel p x y) ≤ p*(p-1)*(x*y)*cap by
    have := le_of_mul_le_mul_left h hd
    linarith
  split_ifs at h with hk
  · obtain rfl : k = 0 := Nat.eq_of_beq_eq_true hk
    have h := final_spec h hw
    rw [hD] at h
    push_cast at h ⊢
    linarith
  · have hxy : x ≤ y := hxy.resolve_left fun h0 => hk (by rw [h0]; rfl)
    obtain ⟨u₁, u₂, u₃, e'', hu⟩ := shift_spec hp (2*k) hA hB hC
    have hu := mul_le_mul_of_nonneg_left (hu x y μ₁ μ₂ μ₃ hx hxy hw)
      (by positivity : (0:ℝ) ≤ 2*k)
    have h : arrShift p (2*k) A B C _ _ _ (arrFinal _ A B C) = true := h
    rw [e''] at h
    have h := final_spec h hw
    rw [hD] at h
    push_cast at h ⊢
    linarith

/-! ### Subdivisions -/

private theorem in_swap₂ (h : ArrIn A B C x y) : ArrIn B A C x y := by
  obtain ⟨μ₁, μ₂, μ₃, h₁, h₂, h₃, hX, hY, hq⟩ := h
  exact ⟨μ₂, μ₁, μ₃, h₂, h₁, h₃, by rw [hX]; ring, by rw [hY]; ring, by rw [hq]; ring⟩

private theorem in_swap₃ (h : ArrIn A B C x y) : ArrIn C B A x y := by
  obtain ⟨μ₁, μ₂, μ₃, h₁, h₂, h₃, hX, hY, hq⟩ := h
  exact ⟨μ₃, μ₂, μ₁, h₃, h₂, h₁, by rw [hX]; ring, by rw [hY]; ring, by rw [hq]; ring⟩

/-- D is the point iA + jB + kC. -/
private def IsMix (i j k : ℕ) (A B C D : ArrPt) : Prop := ∃ g : ℕ, 0 < g ∧
  D.x*g = i*A.x + j*B.x + k*C.x ∧ D.y*g = i*A.y + j*B.y + k*C.y ∧ D.q*g = i*A.q + j*B.q + k*C.q

private theorem mix_spec (i j k : ℕ) (A B C : ArrPt) (f : ArrPt → Bool) :
    ∃ D, arrMix i j k A B C f = f D ∧ IsMix i j k A B C D := by
  set X := i*A.x + j*B.x + k*C.x with hX
  set Y := i*A.y + j*B.y + k*C.y with hY
  set Q := i*A.q + j*B.q + k*C.q with hQ
  set g := Nat.gcd X (Nat.gcd Y Q) with hg
  have h1 : g ∣ X := Nat.gcd_dvd_left _ _
  have h2 : g ∣ Y := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have h3 : g ∣ Q := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  refine ⟨⟨X/g, Y/g, Q/g⟩, by simp only [arrMix, arrForce_eq, arrMk_eq]; rfl, ?_⟩
  rcases Nat.eq_zero_or_pos g with h|h
  · rw [h, zero_dvd_iff] at h1 h2 h3
    exact ⟨1, one_pos, by simp [h1, ← hX], by simp [h2, ← hY], by simp [h3, ← hQ]⟩
  · exact ⟨g, h, Nat.div_mul_cancel h1, Nat.div_mul_cancel h2, Nat.div_mul_cancel h3⟩

/-- The vertex with the least ratio of weights can be replaced by D. -/
private theorem in_replace {i j k : ℕ} {D : ArrPt} (hD : IsMix i j k A B C D) (hi : 0 < i)
    (hw : ArrWt A B C x y μ₁ μ₂ μ₃) (hj : μ₁*j ≤ μ₂*i) (hk : μ₁*k ≤ μ₃*i) : ArrIn D B C x y := by
  obtain ⟨g, -, e₁, e₂, e₃⟩ := hD
  obtain ⟨h₁, h₂, h₃, hX, hY, hq⟩ := hw
  have hi : (0:ℝ) < i := by exact_mod_cast hi
  have e₁ : (D.x:ℝ)*g = i*A.x + j*B.x + k*C.x := by exact_mod_cast e₁
  have e₂ : (D.y:ℝ)*g = i*A.y + j*B.y + k*C.y := by exact_mod_cast e₂
  have e₃ : (D.q:ℝ)*g = i*A.q + j*B.q + k*C.q := by exact_mod_cast e₃
  refine ⟨μ₁*g/i, μ₂ - μ₁*j/i, μ₃ - μ₁*k/i, by positivity,
    sub_nonneg.mpr ((div_le_iff₀ hi).mpr hj), sub_nonneg.mpr ((div_le_iff₀ hi).mpr hk), ?_, ?_, ?_⟩
  · rw [hX]; field_simp; linear_combination -μ₁*e₁
  · rw [hY]; field_simp; linear_combination -μ₁*e₂
  · rw [hq]; field_simp; linear_combination -μ₁*e₃

private theorem mix_swap₂ {i j k : ℕ} {D : ArrPt} (h : IsMix i j k A B C D) :
    IsMix j i k B A C D := by
  obtain ⟨g, h, e₁, e₂, e₃⟩ := h
  exact ⟨g, h, by rw [e₁]; ring, by rw [e₂]; ring, by rw [e₃]; ring⟩

private theorem mix_swap₃ {i j k : ℕ} {D : ArrPt} (h : IsMix i j k A B C D) :
    IsMix k j i C B A D := by
  obtain ⟨g, h, e₁, e₂, e₃⟩ := h
  exact ⟨g, h, by rw [e₁]; ring, by rw [e₂]; ring, by rw [e₃]; ring⟩

/-- A cut of the edge AB. -/
private theorem in_edge {i j : ℕ} {D : ArrPt} (hD : IsMix i j 0 A B C D) (hij : 1 ≤ i+j)
    (hw : ArrIn A B C x y) : ArrIn D B C x y ∨ ArrIn A D C x y := by
  obtain ⟨μ₁, μ₂, μ₃, hw⟩ := hw
  have hw' : ArrWt B A C x y μ₂ μ₁ μ₃ := ⟨hw.h₂, hw.h₁, hw.h₃, by rw [hw.x]; ring,
    by rw [hw.y]; ring, by rw [hw.q]; ring⟩
  have z {μ ν : ℝ} (h : 0 ≤ ν) (i : ℕ) : μ*(0:ℕ) ≤ ν*i := by
    rw [Nat.cast_zero, mul_zero]; positivity
  rcases Nat.eq_zero_or_pos i with rfl|hi
  · exact Or.inr (in_swap₂ (in_replace (mix_swap₂ hD) (by omega) hw' (z hw.h₁ j) (z hw.h₃ j)))
  rcases Nat.eq_zero_or_pos j with rfl|hj
  · exact Or.inl (in_replace hD hi hw (z hw.h₂ i) (z hw.h₃ i))
  rcases le_total (μ₁*j) (μ₂*i) with h|h
  · exact Or.inl (in_replace hD hi hw h (z hw.h₃ i))
  · exact Or.inr (in_swap₂ (in_replace (mix_swap₂ hD) hj hw' h (z hw.h₃ j)))

/-- A cut at an interior point. -/
private theorem in_inner {i j k : ℕ} {D : ArrPt} (hD : IsMix i j k A B C D) (hi : 1 ≤ i)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hw : ArrIn A B C x y) :
    ArrIn D B C x y ∨ ArrIn A D C x y ∨ ArrIn A B D x y := by
  obtain ⟨μ₁, μ₂, μ₃, hw⟩ := hw
  have hw₂ : ArrWt B A C x y μ₂ μ₁ μ₃ := ⟨hw.h₂, hw.h₁, hw.h₃, by rw [hw.x]; ring,
    by rw [hw.y]; ring, by rw [hw.q]; ring⟩
  have hw₃ : ArrWt C B A x y μ₃ μ₂ μ₁ := ⟨hw.h₃, hw.h₂, hw.h₁, by rw [hw.x]; ring,
    by rw [hw.y]; ring, by rw [hw.q]; ring⟩
  have hi' : (0:ℝ) < i := by exact_mod_cast hi
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have d {μ ν a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : μ/a ≤ ν/b) : μ*b ≤ ν*a :=
    (div_le_div_iff₀ ha hb).mp h
  rcases le_total (μ₁/i) (μ₂/j) with h|h
  · rcases le_total (μ₁/i) (μ₃/k) with h'|h'
    · exact Or.inl (in_replace hD hi hw (d hi' hj' h) (d hi' hk' h'))
    · exact Or.inr (Or.inr (in_swap₃ (in_replace (mix_swap₃ hD) hk hw₃ (d hk' hj' (h'.trans h))
        (d hk' hi' h'))))
  · rcases le_total (μ₂/j) (μ₃/k) with h'|h'
    · exact Or.inr (Or.inl (in_swap₂ (in_replace (mix_swap₂ hD) hj hw₂ (d hj' hi' h)
        (d hj' hk' h'))))
    · exact Or.inr (Or.inr (in_swap₃ (in_replace (mix_swap₃ hD) hk hw₃ (d hk' hj' h')
        (d hk' hi' (h'.trans h)))))

/-- The triangles of a subdivision cover the triangle. -/
private theorem check_spec {leaf : ArrPt → ArrPt → ArrPt → Bool} {t : ArrTree} {A B C : ArrPt}
    (h : arrCheck leaf t A B C = true) (hw : ArrIn A B C x y) :
    ∃ A B C, leaf A B C = true ∧ ArrIn A B C x y := by
  induction t generalizing A B C with
  | o => exact ⟨A, B, C, h, hw⟩
  | a i j s t ihs iht =>
    have h : arrAnd (Nat.ble 1 (i+j)) (arrMix i j 0 A B C fun D =>
      arrAnd (arrCheck leaf s D B C) (arrCheck leaf t A D C)) = true := h
    obtain ⟨D, e, hD⟩ := mix_spec i j 0 A B C fun D =>
      arrAnd (arrCheck leaf s D B C) (arrCheck leaf t A D C)
    rw [e] at h
    simp only [arrAnd_iff, arr_ble_iff] at h
    exact (in_edge hD h.1 hw).elim (ihs h.2.1) (iht h.2.2)
  | b i j s t ihs iht =>
    have h : arrAnd (Nat.ble 1 (i+j)) (arrMix 0 i j A B C fun D =>
      arrAnd (arrCheck leaf s A D C) (arrCheck leaf t A B D)) = true := h
    obtain ⟨D, e, hD⟩ := mix_spec 0 i j A B C fun D =>
      arrAnd (arrCheck leaf s A D C) (arrCheck leaf t A B D)
    rw [e] at h
    simp only [arrAnd_iff, arr_ble_iff] at h
    have hD : IsMix j i 0 C B A D := mix_swap₃ hD
    exact (in_edge hD (by omega) (in_swap₃ hw)).elim (fun h' => iht h.2.2 (in_swap₃ h'))
      fun h' => ihs h.2.1 (in_swap₃ h')
  | c i j s t ihs iht =>
    have h : arrAnd (Nat.ble 1 (i+j)) (arrMix j 0 i A B C fun D =>
      arrAnd (arrCheck leaf s D B C) (arrCheck leaf t A B D)) = true := h
    obtain ⟨D, e, hD⟩ := mix_spec j 0 i A B C fun D =>
      arrAnd (arrCheck leaf s D B C) (arrCheck leaf t A B D)
    rw [e] at h
    simp only [arrAnd_iff, arr_ble_iff] at h
    have hD : IsMix i j 0 C A B D := mix_swap₃ (mix_swap₂ hD)
    have hw' : ArrIn C A B x y := in_swap₃ (in_swap₂ hw)
    exact (in_edge hD h.1 hw').elim (fun h' => iht h.2.2 (in_swap₂ (in_swap₃ h')))
      fun h' => ihs h.2.1 (in_swap₂ (in_swap₃ h'))
  | d i j k s t u ihs iht ihu =>
    have h : arrAnd (Nat.ble 1 i) (arrAnd (Nat.ble 1 j) (arrAnd (Nat.ble 1 k)
      (arrMix i j k A B C fun D => arrAnd (arrCheck leaf s D B C)
        (arrAnd (arrCheck leaf t A D C) (arrCheck leaf u A B D))))) = true := h
    obtain ⟨D, e, hD⟩ := mix_spec i j k A B C fun D => arrAnd (arrCheck leaf s D B C)
        (arrAnd (arrCheck leaf t A D C) (arrCheck leaf u A B D))
    rw [e] at h
    simp only [arrAnd_iff, arr_ble_iff] at h
    exact (in_inner hD h.1 h.2.1 h.2.2.1 hw).elim (ihs h.2.2.2.1)
      (Or.elim · (iht h.2.2.2.2.1) (ihu h.2.2.2.2.2))

/-! ### Soundness -/

private theorem open_eq (p r : ℕ) (plus : Bool) (l : List (List ℕ × ExtKind))
    (k : List ArrRow → Bool) : arrOpen p r plus l k = k (l.map (arrRowOf p r plus)) := by
  induction l generalizing k with
  | nil => rfl
  | cons c l ih =>
    have e : arrOpen p r plus (c :: l) k = arrForce (tablePieces c.1) fun K =>
      arrForce (arrUpper c.1) fun U => arrForce (arrLower plus r c.1) fun L =>
      arrForce (arrIncs c.1) fun E => arrForce (arrWeight p c.2) fun w =>
      arrOpen p r plus l fun l => k (⟨K, U, L, E, w, c.2, r, plus⟩ :: l) := rfl
    rw [e]
    simp only [arrForce_eq, ih]
    rfl

namespace ArrTest

/-- The quantity bounded by a test, as in `ExtTest.value`. -/
def value (t : ArrTest) (x y : ℝ) : ℝ :=
  extRows t.r t.fwd x y + (if t.plus then extRowsPlus t.rev y x else extRows t.r t.rev y x) +
    t.k/1000000*shiftKernel t.p x y

/-- The conditions on the data of a test. -/
def Valid (t : ArrTest) : Prop := 2 ≤ t.p ∧ 0 < t.r ∧ (∀ c ∈ t.fwd, ArrOK t.p t.r false c) ∧
  ∀ c ∈ t.rev, ArrOK t.p t.r t.plus c

instance (t : ArrTest) : Decidable t.Valid := by unfold Valid; infer_instance

/-- A test that passes the check on a subdivision of ABC holds at every point of ABC. The shift
term requires x ≤ y. -/
theorem value_le {t : ArrTest} (ht : t.Valid) {s : ArrTree} (h : t.check A B C s = true)
    (hx : 0 < x) (hy : 0 < y) (hxy : t.k = 0 ∨ x ≤ y) (hw : ArrIn A B C x y) :
    t.value x y ≤ t.cap/1000000 := by
  obtain ⟨hp, hr, hf, hg⟩ := ht
  simp only [check, open_eq, arrForce_eq] at h
  obtain ⟨A, B, C, h, hw⟩ := check_spec h hw
  have h := leaf_spec hf hg hp hr h hx hy hxy hw
  refine le_trans (le_of_eq ?_) h
  rw [value]
  congr 2
  cases t.plus <;> rfl

end ArrTest

/-! ### Checks in parts

A large subdivision is checked in several theorems, to limit the memory. -/

variable {t : ArrTest} {i j k : ℕ} {s u v : ArrTree}

theorem arrCut_a (D : ArrPt) (h : Nat.ble 1 (i+j) = true)
    (hD : ∀ f, arrMix i j 0 A B C f = f D) (hs : t.check D B C s = true)
    (hu : t.check A D C u = true) : t.check A B C (.a i j s u) = true := by
  simp only [ArrTest.check, open_eq, arrForce_eq] at hs hu ⊢
  change arrAnd _ (arrMix i j 0 A B C _) = true
  rw [hD, arrAnd_iff, arrAnd_iff]
  exact ⟨h, hs, hu⟩

theorem arrCut_b (D : ArrPt) (h : Nat.ble 1 (i+j) = true)
    (hD : ∀ f, arrMix 0 i j A B C f = f D) (hs : t.check A D C s = true)
    (hu : t.check A B D u = true) : t.check A B C (.b i j s u) = true := by
  simp only [ArrTest.check, open_eq, arrForce_eq] at hs hu ⊢
  change arrAnd _ (arrMix 0 i j A B C _) = true
  rw [hD, arrAnd_iff, arrAnd_iff]
  exact ⟨h, hs, hu⟩

theorem arrCut_c (D : ArrPt) (h : Nat.ble 1 (i+j) = true)
    (hD : ∀ f, arrMix j 0 i A B C f = f D) (hs : t.check D B C s = true)
    (hu : t.check A B D u = true) : t.check A B C (.c i j s u) = true := by
  simp only [ArrTest.check, open_eq, arrForce_eq] at hs hu ⊢
  change arrAnd _ (arrMix j 0 i A B C _) = true
  rw [hD, arrAnd_iff, arrAnd_iff]
  exact ⟨h, hs, hu⟩

theorem arrCut_d (D : ArrPt) (h : arrAnd (Nat.ble 1 i) (arrAnd (Nat.ble 1 j) (Nat.ble 1 k)) = true)
    (hD : ∀ f, arrMix i j k A B C f = f D) (hs : t.check D B C s = true)
    (hu : t.check A D C u = true) (hv : t.check A B D v = true) :
    t.check A B C (.d i j k s u v) = true := by
  simp only [ArrTest.check, open_eq, arrForce_eq] at hs hu hv ⊢
  change arrAnd _ (arrAnd _ (arrAnd _ (arrMix i j k A B C _))) = true
  simp only [arrAnd_iff] at h
  rw [hD, arrAnd_iff, arrAnd_iff, arrAnd_iff, arrAnd_iff, arrAnd_iff]
  exact ⟨h.1, h.2.1, h.2.2, hs, hu, hv⟩

/-! ### Points of a triangle -/

/-- The edge function of PQ. -/
def arrSide (P Q : ArrPt) (x y : ℝ) : ℝ :=
  x*(P.y*Q.q - Q.y*P.q) - y*(P.x*Q.q - Q.x*P.q) + (P.x*Q.y - Q.x*P.y)

/-- Twice the area of ABC, up to the denominators. -/
def arrDet (A B C : ArrPt) : ℝ :=
  A.x*(B.y*C.q - C.y*B.q) - A.y*(B.x*C.q - C.x*B.q) + A.q*(B.x*C.y - C.x*B.y)

/-- A point on the inner side of the three edges lies in the triangle. -/
theorem arrIn_of (h : 0 < arrDet A B C) (h₁ : 0 ≤ arrSide B C x y) (h₂ : 0 ≤ arrSide C A x y)
    (h₃ : 0 ≤ arrSide A B x y) : ArrIn A B C x y := by
  refine ⟨_, _, _, div_nonneg h₁ h.le, div_nonneg h₂ h.le, div_nonneg h₃ h.le, ?_, ?_, ?_⟩ <;>
  · field_simp
    simp only [arrSide, arrDet]
    ring

/-- A point on the inner side of the four edges of ABCD lies in ABC or in ACD. -/
theorem arrIn_quad {D : ArrPt} (h : 0 < arrDet A B C) (h' : 0 < arrDet A C D)
    (h₁ : 0 ≤ arrSide A B x y) (h₂ : 0 ≤ arrSide B C x y) (h₃ : 0 ≤ arrSide C D x y)
    (h₄ : 0 ≤ arrSide D A x y) : ArrIn A B C x y ∨ ArrIn A C D x y := by
  have e : arrSide C A x y = -arrSide A C x y := by simp only [arrSide]; ring
  rcases le_total (arrSide A C x y) 0 with g|g
  · exact Or.inl (arrIn_of h h₂ (by rw [e]; linarith) h₁)
  · exact Or.inr (arrIn_of h' h₃ h₄ g)

end LonelyRunner.Gain55
