module

public import Gain55.RowsData

@[expose] public section

/-!
Section 8, "Lower bound". Each row of the parameter file is checked in ℚ: the lower bound z₀ for
the exceptional mass, the bound b₀ of (28) for one column of (20b), and the interval of (29)
for s. The soundness theorems extend the checks to the closed rectangle.
-/

noncomputable section
namespace LonelyRunner.Gain55

/-! ### Agreement with the rectangles of BoxData -/

/-- The rows are numbered by their lines. -/
theorem boxRows_lines : boxRows.map BoxRow.line = List.range' 1 472 := by decide +kernel

/-- Each leaf of the subdivision is the row with that line number. -/
theorem boxRows_match : ∀ q ∈ parameterBoxes.rows,
    ∃ r ∈ boxRows[q.1-1]?, r.line = q.1 ∧ r.box = q.2 := by decide +kernel

/-- Conversely each row occurs in the subdivision. -/
theorem boxRows_mem : ∀ r ∈ boxRows, (r.line, r.box) ∈ parameterBoxes.rows := by decide +kernel

/-- Every point of the domain lies in the rectangle of a row. -/
theorem boxRows_cover {J ell : ℝ} (hJ : 0 ≤ J) (hJ' : J ≤ 0.055) (he : 0 ≤ ell)
    (he' : ell ≤ 0.46) : ∃ r ∈ boxRows, r.box.Contains J ell := by
  obtain ⟨i, b, hm, hb⟩ := boxes_cover hJ hJ' he he'
  obtain ⟨r, hr, -, h⟩ := boxRows_match _ hm
  exact ⟨r, List.mem_of_getElem? hr, by rw [h]; exact hb⟩

/-! ### The lower bound (28) -/

/-- The columns (r₀, e) of (20b) over ℚ. -/
def rowCol : ℕ → ℚ × ℚ
  | 0 => (55/100, 100/10000)
  | 1 => (60/100, 45/10000)
  | 2 => (65/100, 16/10000)
  | _ => (70/100, 3/10000)

theorem rowCol_mem (k : ℕ) : (((rowCol k).1:ℝ), ((rowCol k).2:ℝ)) ∈ mixedColumns := by
  unfold rowCol mixedColumns
  split <;> norm_num

/-- 0.421ℓ(Z(ℓ) - z), a concave quadratic in ℓ. -/
def forceQuad {K : Type*} [Field K] (z l : K) : K :=
  421/1000*l*(1055/1000 - l - z) - (56055/1000000*(1055/1000 - l) + 62505/1000000)

/-- The coefficients in ℓ of m² - λm - 𝓓/κ - b₀ at (J₀, z₀). -/
def lossA {K : Type*} [Field K] (r₀ : K) : K := 1 - (10004/10000 - r₀)/(3734/10000)

def lossB {K : Type*} [Field K] (J z lam r₀ : K) : K :=
  -2*(944999/1000000 + J - 126/1000*z) + lam +
    (55422/1000000 + 4746/10000*z + (10004/10000 - r₀)*(1055/1000 - z))/(3734/10000)

def lossC {K : Type*} [Field K] (J z lam e b : K) : K :=
  (944999/1000000 + J - 126/1000*z)^2 - lam*(944999/1000000 + J - 126/1000*z) -
    ((1055/1000 - z)*(55422/1000000 + 4746/10000*z) + (110001/1000000 - J - 874/1000*z) +
      5/1000000 + e)/(3734/10000) - b

/-- A quadratic is nonnegative on [L, R]: the end points, and the vertex if it is interior. -/
def QuadOK {K : Type*} [Field K] [LinearOrder K] (A B C L R : K) : Prop :=
  0 ≤ A*L^2 + B*L + C ∧ 0 ≤ A*R^2 + B*R + C ∧
    (A ≤ 0 ∨ 0 ≤ 2*A*L + B ∨ 2*A*R + B ≤ 0 ∨ B^2 ≤ 4*A*C)

instance (A B C L R : ℚ) : Decidable (QuadOK A B C L R) := by unfold QuadOK; infer_instance

theorem QuadOK.nonneg {A B C L R x : ℝ} (h : QuadOK A B C L R) (hL : L ≤ x) (hR : x ≤ R) :
    0 ≤ A*x^2 + B*x + C := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have a := sub_nonneg.mpr hL
  have b := sub_nonneg.mpr hR
  rcases le_or_gt A 0 with hA | hA
  · rcases (hL.trans hR).eq_or_lt with rfl | hlt
    · obtain rfl := le_antisymm hL hR; exact h₁
    · refine nonneg_of_mul_nonneg_right (a := R-L) ?_ (sub_pos.mpr hlt)
      rw [show (R-L)*(A*x^2 + B*x + C) = (R-x)*(A*L^2 + B*L + C) + (x-L)*(A*R^2 + B*R + C) +
        (-A)*((x-L)*(R-x)*(R-L)) by ring]
      have := sub_pos.mpr hlt
      have := neg_nonneg.mpr hA
      positivity
  · rcases h₃ with h | h | h | h
    · exact absurd h (not_le.mpr hA)
    · have := mul_nonneg a (add_nonneg h (mul_nonneg hA.le a))
      linarith
    · have := mul_nonneg b (add_nonneg (neg_nonneg.mpr h) (mul_nonneg hA.le b))
      linarith
    · refine nonneg_of_mul_nonneg_right (a := 4*A) ?_ (by linarith)
      linarith [sq_nonneg (2*A*x + B)]

/-- The check of the function *geometry* on one row. -/
def RowGeometryOK (r : BoxRow) : Prop :=
  (r.jHi ≤ 55000 ∧ r.ellHi ≤ 460000 ∧ r.lam ≤ 700 ∧ 0 < r.b0 ∧ r.z0 ≤ 126000000) ∧
  (r.z0 = 0 ∨ 0 < r.ellLo ∧ 0 ≤ forceQuad (r.z0/1000000000 : ℚ) (r.ellLo/1000000) ∧
    0 ≤ forceQuad (r.z0/1000000000 : ℚ) (r.ellHi/1000000)) ∧
  QuadOK (lossA (rowCol r.col).1)
    (lossB (r.jLo/1000000) (r.z0/1000000000) (r.lam/1000) (rowCol r.col).1)
    (lossC (r.jLo/1000000) (r.z0/1000000000) (r.lam/1000) (rowCol r.col).2 (r.b0/1000000))
    (r.ellLo/1000000) (r.ellHi/1000000) ∧
  -- sLo is below the positive root of s² - λs = b₀
  1000*r.lam ≤ r.sLo ∧ r.sLo*r.sLo ≤ 1000*r.lam*r.sLo + 1000000*r.b0

instance (r : BoxRow) : Decidable (RowGeometryOK r) := by unfold RowGeometryOK; infer_instance

/-- The kernel check of all 472 rows. -/
theorem boxRows_geometry : ∀ r ∈ boxRows, RowGeometryOK r := by decide +kernel

/-! ### Soundness -/

theorem forceQuad_cast (z l : ℚ) : ((forceQuad z l : ℚ):ℝ) = forceQuad (z:ℝ) (l:ℝ) := by
  unfold forceQuad; push_cast; ring

theorem quadOK_cast {A B C L R : ℚ} (h : QuadOK A B C L R) :
    QuadOK (A:ℝ) (B:ℝ) (C:ℝ) (L:ℝ) (R:ℝ) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, ?_⟩
  rcases h₃ with h | h | h | h
  · exact .inl (by exact_mod_cast h)
  · exact .inr (.inl (by exact_mod_cast h))
  · exact .inr (.inr (.inl (by exact_mod_cast h)))
  · exact .inr (.inr (.inr (by exact_mod_cast h)))

/-- The bound on z behind z₀ holds between the end points, since ℓZ(ℓ) is concave. -/
theorem forceQuad_nonneg {z L R x : ℝ} (hL : L ≤ x) (hR : x ≤ R) (h₁ : 0 ≤ forceQuad z L)
    (h₂ : 0 ≤ forceQuad z R) : 0 ≤ forceQuad z x := by
  have e (l : ℝ) : forceQuad z l = -(421/1000)*l^2 +
      (421/1000*(1055/1000 - z) + 56055/1000000)*l -
      (56055/1000000*(1055/1000) + 62505/1000000) := by unfold forceQuad; ring
  rw [e, sub_eq_add_neg] at *
  exact QuadOK.nonneg ⟨h₁, h₂, .inl (by norm_num)⟩ hL hR

/-- m² - λm - 𝓓/κ increases with J and with z. -/
theorem loss_mono {J J₀ l z z₀ lam r₀ e : ℝ} (hJ₀ : 0 ≤ J₀) (hJ : J₀ ≤ J) (hl : 0 ≤ l)
    (hl' : l ≤ 0.46) (hz₀ : 0 ≤ z₀) (hz : z₀ ≤ z) (hz' : z ≤ 0.126) (hlam : 0 ≤ lam)
    (hlam' : lam ≤ 0.7) (hr : 0.55 ≤ r₀) (hJ₁ : J ≤ 0.055) :
    (0.944999 + J₀ - l - 0.126*z₀)^2 - lam*(0.944999 + J₀ - l - 0.126*z₀) -
        graphLoss J₀ l z₀ r₀ e ≤
      (0.944999 + J - l - 0.126*z)^2 - lam*(0.944999 + J - l - 0.126*z) -
        graphLoss J l z r₀ e := by
  set m := 0.944999 + J - l - 0.126*z with hm
  set m₀ := 0.944999 + J₀ - l - 0.126*z₀ with hm₀
  have dz := sub_nonneg.mpr hz
  have dJ := sub_nonneg.mpr hJ
  have e₁ : graphLoss J₀ l z₀ r₀ e - graphLoss J l z r₀ e =
      ((z-z₀)*(0.929422 - 0.4746*(1.055-l-(z+z₀)) - (1.0004-r₀)*l) + (J-J₀))/0.3734 := by
    unfold graphLoss; ring
  have h₁ : (z-z₀)*0.4 ≤ (z-z₀)*(0.929422 - 0.4746*(1.055-l-(z+z₀)) - (1.0004-r₀)*l) := by
    refine mul_le_mul_of_nonneg_left ?_ dz
    nlinarith [mul_nonneg hl (sub_nonneg.mpr hr)]
  have h₂ : (z-z₀)*1 ≤ graphLoss J₀ l z₀ r₀ e - graphLoss J l z r₀ e := by
    rw [e₁, le_div_iff₀ (by norm_num)]
    linarith
  have h₃ : 0 ≤ m + m₀ - lam := by linarith
  have h₄ : m + m₀ - lam ≤ 2 := by linarith
  have h₅ : (m-m₀)*(m+m₀-lam) = (J-J₀)*(m+m₀-lam) - 0.126*((z-z₀)*(m+m₀-lam)) := by
    rw [hm, hm₀]; ring
  have h₆ := mul_le_mul_of_nonneg_left h₄ dz
  have h₇ := mul_nonneg dJ h₃
  linarith

theorem loss_quad (J l z lam r₀ e b : ℝ) :
    (0.944999 + J - l - 0.126*z)^2 - lam*(0.944999 + J - l - 0.126*z) - graphLoss J l z r₀ e - b =
      lossA r₀*l^2 + lossB J z lam r₀*l + lossC J z lam e b := by
  unfold graphLoss lossA lossB lossC; ring

/-- m = h - C₀ with h = μ - z - ℓ, equal to 0.944999 + J - ℓ - 0.126z as in (29). -/
def rowMass (J l z : ℝ) : ℝ := (1.055 - z - l) - (0.110001 - J - 0.874*z)

theorem rowMass_eq (J l z : ℝ) : rowMass J l z = 0.944999 + J - l - 0.126*z := by
  unfold rowMass; ring

namespace BoxRow
variable {r : BoxRow} {J l z s : ℝ}

/-- The ranges of the first four columns, as real numbers. -/
theorem bounds (hr : r ∈ boxRows) (hb : r.box.Contains J l) :
    0 ≤ J ∧ J ≤ 0.055 ∧ 0 ≤ l ∧ l ≤ 0.46 ∧ 0 ≤ r.params.lam ∧ r.params.lam ≤ 0.7 := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hb
  obtain ⟨⟨a, b, c, -⟩, -⟩ := boxRows_geometry r hr
  simp only [box] at h₁ h₂ h₃ h₄
  have a' : (r.jHi:ℝ) ≤ 55000 := by exact_mod_cast a
  have b' : (r.ellHi:ℝ) ≤ 460000 := by exact_mod_cast b
  have c' : (r.lam:ℝ) ≤ 700 := by exact_mod_cast c
  have p₁ : (0:ℝ) ≤ r.jLo/1000000 := by positivity
  have p₂ : (0:ℝ) ≤ r.ellLo/1000000 := by positivity
  have p₃ : (0:ℝ) ≤ r.lam/1000 := by positivity
  simp only [params]
  exact ⟨by linarith, by linarith, by linarith, by linarith, p₃, by linarith⟩

/-- On the rectangle of a row, m is positive and exceeds λ/2. -/
theorem mass_pos (hr : r ∈ boxRows) (hb : r.box.Contains J l) (hz : z < 0.126) :
    0 < rowMass J l z ∧ r.params.lam/2 < rowMass J l z := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := bounds hr hb
  rw [rowMass_eq]
  constructor <;> linarith

/-- The lower bound z₀ ≤ z from the first bound in (22). -/
theorem z0_le (hr : r ∈ boxRows) (hb : r.box.Contains J l) (hz : 0 ≤ z)
    (hf : 0 < l → 1.055 - l - (0.056055*(1.055-l) + 0.0625 + 0.000005)/(0.421*l) ≤ z) :
    (r.z0:ℝ)/1000000000 ≤ z := by
  obtain ⟨-, -, h₃, h₄⟩ := hb
  obtain ⟨-, h, -⟩ := boxRows_geometry r hr
  simp only [box] at h₃ h₄
  rcases h with h | ⟨h₀, h₁, h₂⟩
  · rw [h]; simpa using hz
  have hl : 0 < l := lt_of_lt_of_le (by positivity) h₃
  have g₁ : 0 ≤ forceQuad ((r.z0:ℝ)/1000000000) (r.ellLo/1000000) := by
    have : (0:ℝ) ≤ ((forceQuad (r.z0/1000000000 : ℚ) (r.ellLo/1000000) : ℚ):ℝ) := by
      exact_mod_cast h₁
    rw [forceQuad_cast] at this; push_cast at this; exact this
  have g₂ : 0 ≤ forceQuad ((r.z0:ℝ)/1000000000) (r.ellHi/1000000) := by
    have : (0:ℝ) ≤ ((forceQuad (r.z0/1000000000 : ℚ) (r.ellHi/1000000) : ℚ):ℝ) := by
      exact_mod_cast h₂
    rw [forceQuad_cast] at this; push_cast at this; exact this
  have g := forceQuad_nonneg h₃ h₄ g₁ g₂
  refine le_trans ?_ (hf hl)
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  unfold forceQuad at g
  linarith

/-- Display (28) on the rectangle of a row, for the column of (20b) chosen by *geometry*. -/
theorem lower_bound (hr : r ∈ boxRows) (hb : r.box.Contains J l) (hz : 0 ≤ z) (hz' : z < 0.126)
    (hf : 0 < l → 1.055 - l - (0.056055*(1.055-l) + 0.0625 + 0.000005)/(0.421*l) ≤ z) :
    ∃ c ∈ mixedColumns, (r.b0:ℝ)/1000000 ≤
      (rowMass J l z)^2 - r.params.lam*rowMass J l z - graphLoss J l z c.1 c.2 := by
  refine ⟨_, rowCol_mem r.col, ?_⟩
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆⟩ := bounds hr hb
  have hz₀ := z0_le hr hb hz hf
  obtain ⟨h₁, -, h₃, h₄⟩ := hb
  obtain ⟨-, -, hq, -⟩ := boxRows_geometry r hr
  simp only [box] at h₁ h₃ h₄
  have q := quadOK_cast hq
  unfold lossA lossB lossC at q
  push_cast at q
  have q' := q.nonneg h₃ h₄
  have hr₀ : (0.55:ℝ) ≤ ((rowCol r.col).1:ℝ) := by
    unfold rowCol; split <;> norm_num
  have hm := loss_mono (e := ((rowCol r.col).2:ℝ)) (by positivity) h₁ b₃ b₄ (by positivity) hz₀
    hz'.le b₅ b₆ hr₀ b₂
  have hl := loss_quad ((r.jLo:ℝ)/1000000) l ((r.z0:ℝ)/1000000000) r.params.lam (rowCol r.col).1
    (rowCol r.col).2 ((r.b0:ℝ)/1000000)
  have e : r.params.lam = (r.lam:ℝ)/1000 := rfl
  unfold lossA lossB lossC at hl
  rw [e] at hl hm ⊢
  rw [rowMass_eq]
  linarith

theorem b0_pos (hr : r ∈ boxRows) : (0:ℝ) < r.b0/1000000 := by
  have : 0 < r.b0 := (boxRows_geometry r hr).1.2.2.2.1
  positivity

/-- The end points of (29) for every s with s² - λs ≥ b₀ and s ≤ m. -/
theorem mass_interval (hr : r ∈ boxRows) (hb : r.box.Contains J l) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (h : (r.b0:ℝ)/1000000 ≤ s^2 - r.params.lam*s) (hm : s ≤ rowMass J l z) :
    (r.sLo:ℝ)/1000000 ≤ s ∧ s ≤ (r.sHi:ℝ)/1000000 := by
  have h0 := b0_pos hr
  obtain ⟨-, h₂, h₃, -⟩ := hb
  obtain ⟨-, -, -, g₁, g₂⟩ := boxRows_geometry r hr
  simp only [box] at h₂ h₃
  constructor
  · have g₁' : 1000*(r.lam:ℝ) ≤ r.sLo := by exact_mod_cast g₁
    have g₂' : (r.sLo:ℝ)*r.sLo ≤ 1000*r.lam*r.sLo + 1000000*r.b0 := by exact_mod_cast g₂
    have e : r.params.lam = (r.lam:ℝ)/1000 := rfl
    have hl : 0 ≤ r.params.lam := by rw [e]; positivity
    by_contra! hlt
    set t := (r.sLo:ℝ)/1000000 with ht
    have k₁ : r.params.lam ≤ t := by rw [e, ht]; linarith
    have k₂ : t^2 - r.params.lam*t ≤ (r.b0:ℝ)/1000000 := by rw [e, ht]; linarith
    have hs' : r.params.lam < s := by
      by_contra! hn
      have := mul_nonneg hs (sub_nonneg.mpr hn)
      linarith
    have := mul_pos (sub_pos.mpr hlt) (show 0 < t + s - r.params.lam by linarith)
    linarith
  · have hle : r.ellLo ≤ 945000 + r.jHi := by
      have : (r.ellLo:ℝ) ≤ 945000 + r.jHi := by
        rw [rowMass_eq] at hm; linarith
      exact_mod_cast this
    unfold sHi
    rw [Nat.cast_sub hle]
    push_cast
    rw [rowMass_eq] at hm
    linarith

/-- An excluded row admits no s as in (29). -/
theorem not_excluded (hr : r ∈ boxRows) (hb : r.box.Contains J l) (hz : 0 ≤ z) (hs : 0 ≤ s)
    (h : (r.b0:ℝ)/1000000 ≤ s^2 - r.params.lam*s) (hm : s ≤ rowMass J l z) : ¬ r.Excluded := by
  obtain ⟨h₁, h₂⟩ := mass_interval hr hb hz hs h hm
  have h₃ := h₁.trans h₂
  rw [div_le_div_iff_of_pos_right (by norm_num)] at h₃
  exact not_lt.mpr (by exact_mod_cast h₃)

/-- The interval of (29) lies in [0, 1]. -/
theorem sHi_le (hr : r ∈ boxRows) : (r.sHi:ℝ)/1000000 ≤ 1 := by
  have h := (boxRows_geometry r hr).1.1
  have : r.sHi ≤ 1000000 := by unfold sHi; omega
  rw [div_le_one (by norm_num)]
  exact_mod_cast this

end BoxRow
end LonelyRunner.Gain55
