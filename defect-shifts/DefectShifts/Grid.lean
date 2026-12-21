module
public import DefectShifts.Basic
public import Mathlib.Data.Int.ModEq
@[expose] public section
noncomputable section
namespace DefectShifts

def lane (q : ℤ) (a : ℝ) : ℤ := ⌊(q : ℝ) * Int.fract a⌋

theorem laneRange (q : ℤ) (hq : 0 < q) (a : ℝ) : 0 ≤ lane q a ∧ lane q a < q := by
  have p : (0:ℝ) < q := by exact_mod_cast hq
  exact ⟨Int.floor_nonneg.mpr (mul_nonneg p.le (Int.fract_nonneg a)),
    Int.floor_lt.mpr (by simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one a) p)⟩

theorem grid (q : ℤ) (hq : 0 < q) (v : ℕ) (a : ℝ) (r R : ℤ)
    (lo : 0 ≤ R) (hi : R < q) (eq : (v:ℤ)*r ≡ R [ZMOD q])
    (safe : R ≠ lane q a) (safe' : R ≠ lane q a + 1) (edge : R = 0 → lane q a ≠ q-1) :
    1/(q:ℝ) ≤ distZ (v * ((r:ℝ)/q) - a) := by
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp eq.symm
  have E : (v:ℝ)*r - R = q*(j:ℝ) := by exact_mod_cast hj
  have p : (0:ℝ) < q := by exact_mod_cast hq
  have e : (v:ℝ)*(r/q)-a = (R/(q:ℝ)-Int.fract a) - ((⌊a⌋-j : ℤ):ℝ) := by
    rw [Int.cast_sub, Int.fract]
    field_simp
    linarith
  rw [e, shift]
  have L : (lane q a : ℝ) ≤ q*Int.fract a := Int.floor_le _
  have U : (q:ℝ)*Int.fract a < lane q a + 1 := Int.lt_floor_add_one _
  obtain ⟨l,u⟩ := laneRange q hq a
  rcases lt_or_gt_of_ne safe with h|h
  · have A : (R:ℝ)+1 ≤ lane q a := by exact_mod_cast (show R+1 ≤ lane q a by omega)
    have B : (lane q a:ℝ)+2 ≤ R+q := by exact_mod_cast (show lane q a+2 ≤ R+q by omega)
    apply away _ _ (-1) <;> norm_num <;> field_simp <;> linarith
  · have A : (lane q a:ℝ)+2 ≤ R := by exact_mod_cast (show lane q a+2 ≤ R by omega)
    have B : (R:ℝ)+1 ≤ q := by exact_mod_cast (show R+1 ≤ q by omega)
    have C : (0:ℝ) ≤ lane q a := by exact_mod_cast l
    apply away _ _ 0 <;> norm_num <;> field_simp <;> linarith

def Free (q x c r : ℤ) : Prop :=
  ∃ R : ℤ, 0 ≤ R ∧ R < q ∧ x*r ≡ R [ZMOD q] ∧ R ≠ c ∧ R ≠ c+1 ∧ (R = 0 → c ≠ q-1)

theorem useFree (q : ℤ) (hq : 0 < q) (v : ℕ) (a : ℝ) (r : ℤ)
    (h : Free q (v%q) (lane q a) r) :
    1/(q:ℝ) ≤ distZ (v * ((r:ℝ)/q) - a) := by
  obtain ⟨R,l,u,e,b,c,d⟩ := h
  exact grid q hq v a r R l u (((Int.mod_modEq _ _).symm.mul_right r).trans e) b c d

theorem hit {q x c r R : ℤ} (h : ¬ Free q x c r) (l : 0 < R) (u : R < q)
    (e : x*r ≡ R [ZMOD q]) : c ≤ R ∧ R ≤ c+1 := by
  by_contra b
  exact h ⟨R,by omega,u,e,by omega,by omega,by omega⟩

theorem hits {q x c : ℤ} (_p : 7 ≤ q) (o : q%2 = 1) (l : 0 < x) (u : x < q) :
    ∃ y z : ℤ, (y = 2*x ∨ y = 2*x-q) ∧ (z = 2*y ∨ z = 2*y-q) ∧
      (¬Free q x c 1 → c ≤ x ∧ x ≤ c+1) ∧
      (¬Free q x c (-1) → c ≤ q-x ∧ q-x ≤ c+1) ∧
      (¬Free q x c 2 → c ≤ y ∧ y ≤ c+1) ∧
      (¬Free q x c (-2) → c ≤ q-y ∧ q-y ≤ c+1) ∧
      (¬Free q x c 4 → c ≤ z ∧ z ≤ c+1) ∧
      (¬Free q x c (-4) → c ≤ q-z ∧ q-z ≤ c+1) := by
  obtain ⟨y,hy,ly,uy⟩ : ∃ y : ℤ, (y = 2*x ∨ y = 2*x-q) ∧ 0 < y ∧ y < q := by
    by_cases h : 2*x < q
    · exact ⟨2*x,by omega⟩
    · exact ⟨2*x-q,by omega⟩
  obtain ⟨z,hz,lz,uz⟩ : ∃ z : ℤ, (z = 2*y ∨ z = 2*y-q) ∧ 0 < z ∧ z < q := by
    by_cases h : 2*y < q
    · exact ⟨2*y,by omega⟩
    · exact ⟨2*y-q,by omega⟩
  refine ⟨y,z,hy,hz,?_,?_,?_,?_,?_,?_⟩
  all_goals intro h; refine hit h (by omega) (by omega) (Int.modEq_iff_add_fac.mpr ?_)
  · exact ⟨0,by omega⟩
  · exact ⟨1,by omega⟩
  · rcases hy with h|h
    · exact ⟨0,by omega⟩
    · exact ⟨-1,by omega⟩
  · rcases hy with h|h
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩
  · rcases hy with h|h <;> rcases hz with g|g
    · exact ⟨0,by omega⟩
    · exact ⟨-1,by omega⟩
    · exact ⟨-2,by omega⟩
    · exact ⟨-3,by omega⟩
  · rcases hy with h|h <;> rcases hz with g|g
    · exact ⟨1,by omega⟩
    · exact ⟨2,by omega⟩
    · exact ⟨3,by omega⟩
    · exact ⟨4,by omega⟩

def Special (q x c : ℤ) : Prop := (3*x = q ∨ 3*x = 2*q) ∧ 1 < c ∧ c < q-2

set_option maxHeartbeats 2000000 in
theorem triple {q x c : ℤ} (p : 7 ≤ q) (o : q%2 = 1) (l : 0 < x) (u : x < q) :
    (¬ Free q x c 1 → ¬ Free q x c (-1) → ¬ Free q x c 2 → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c (-1) → ¬ Free q x c (-2) → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c (-1) → ¬ Free q x c 4 → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c (-1) → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c 2 → ¬ Free q x c (-2) → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c 2 → ¬ Free q x c 4 → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c 2 → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c (-2) → ¬ Free q x c 4 → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c (-2) → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c 1 → ¬ Free q x c 4 → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c (-1) → ¬ Free q x c 2 → ¬ Free q x c (-2) → Special q x c) ∧
    (¬ Free q x c (-1) → ¬ Free q x c 2 → ¬ Free q x c 4 → Special q x c) ∧
    (¬ Free q x c (-1) → ¬ Free q x c 2 → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c (-1) → ¬ Free q x c (-2) → ¬ Free q x c 4 → Special q x c) ∧
    (¬ Free q x c (-1) → ¬ Free q x c (-2) → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c (-1) → ¬ Free q x c 4 → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c 2 → ¬ Free q x c (-2) → ¬ Free q x c 4 → Special q x c) ∧
    (¬ Free q x c 2 → ¬ Free q x c (-2) → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c 2 → ¬ Free q x c 4 → ¬ Free q x c (-4) → Special q x c) ∧
    (¬ Free q x c (-2) → ¬ Free q x c 4 → ¬ Free q x c (-4) → Special q x c) := by
  obtain ⟨y,z,hy,hz,a,b,d,e,f,g⟩ := hits (c:=c) p o l u
  unfold Special
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j k
    have := a i
    have := b j
    have := d k
    omega
  · intro i j k
    have := a i
    have := b j
    have := e k
    omega
  · intro i j k
    have := a i
    have := b j
    have := f k
    omega
  · intro i j k
    have := a i
    have := b j
    have := g k
    omega
  · intro i j k
    have := a i
    have := d j
    have := e k
    omega
  · intro i j k
    have := a i
    have := d j
    have := f k
    omega
  · intro i j k
    have := a i
    have := d j
    have := g k
    omega
  · intro i j k
    have := a i
    have := e j
    have := f k
    omega
  · intro i j k
    have := a i
    have := e j
    have := g k
    omega
  · intro i j k
    have := a i
    have := f j
    have := g k
    have cc : q = 2*c+1 := by omega
    omega
  · intro i j k
    have := b i
    have := d j
    have := e k
    omega
  · intro i j k
    have := b i
    have := d j
    have := f k
    omega
  · intro i j k
    have := b i
    have := d j
    have := g k
    omega
  · intro i j k
    have := b i
    have := e j
    have := f k
    omega
  · intro i j k
    have := b i
    have := e j
    have := g k
    omega
  · intro i j k
    have := b i
    have := f j
    have := g k
    have cc : q = 2*c+1 := by omega
    omega
  · intro i j k
    have := d i
    have := e j
    have := f k
    omega
  · intro i j k
    have := d i
    have := e j
    have := g k
    omega
  · intro i j k
    have := d i
    have := f j
    have := g k
    omega
  · intro i j k
    have := e i
    have := f j
    have := g k
    omega

theorem bothSpecial {q x c w b : ℤ} (p : 7 ≤ q) (o : q%2 = 1)
    (l : 0 < x) (u : x < q) (L : 0 < w) (U : w < q)
    (fail : ∀ r : ℤ, r ∈ ([1,-1,2,-2,4,-4] : List ℤ) →
      ¬ Free q x c r ∨ ¬ Free q w b r) : Special q x c ∧ Special q w b := by
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16,a17,a18,a19⟩ := triple (c:=c) p o l u
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19⟩ := triple (c:=b) p o L U
  have one : Special q x c ∨ Special q w b := by
    rcases fail 1 (by decide) with h0|h0
    · rcases fail (-1) (by decide) with h1|h1
      · rcases fail 2 (by decide) with h2|h2
        · exact Or.inl (a0 h0 h1 h2)
        · rcases fail (-2) (by decide) with h3|h3
          · exact Or.inl (a1 h0 h1 h3)
          · rcases fail 4 (by decide) with h4|h4
            · exact Or.inl (a2 h0 h1 h4)
            · exact Or.inr (b16 h2 h3 h4)
      · rcases fail 2 (by decide) with h2|h2
        · rcases fail (-2) (by decide) with h3|h3
          · exact Or.inl (a4 h0 h2 h3)
          · rcases fail 4 (by decide) with h4|h4
            · exact Or.inl (a5 h0 h2 h4)
            · exact Or.inr (b13 h1 h3 h4)
        · rcases fail (-2) (by decide) with h3|h3
          · rcases fail 4 (by decide) with h4|h4
            · exact Or.inl (a7 h0 h3 h4)
            · exact Or.inr (b11 h1 h2 h4)
          · exact Or.inr (b10 h1 h2 h3)
    · rcases fail (-1) (by decide) with h1|h1
      · rcases fail 2 (by decide) with h2|h2
        · rcases fail (-2) (by decide) with h3|h3
          · exact Or.inl (a10 h1 h2 h3)
          · rcases fail 4 (by decide) with h4|h4
            · exact Or.inl (a11 h1 h2 h4)
            · exact Or.inr (b7 h0 h3 h4)
        · rcases fail (-2) (by decide) with h3|h3
          · rcases fail 4 (by decide) with h4|h4
            · exact Or.inl (a13 h1 h3 h4)
            · exact Or.inr (b5 h0 h2 h4)
          · exact Or.inr (b4 h0 h2 h3)
      · rcases fail 2 (by decide) with h2|h2
        · rcases fail (-2) (by decide) with h3|h3
          · rcases fail 4 (by decide) with h4|h4
            · exact Or.inl (a16 h2 h3 h4)
            · exact Or.inr (b2 h0 h1 h4)
          · exact Or.inr (b1 h0 h1 h3)
        · exact Or.inr (b0 h0 h1 h2)
  rcases one with s|s
  · refine ⟨s, ?_⟩
    obtain ⟨y,z,hy,hz,h0,h1,h2,h3,h4,h5⟩ := hits (c:=c) p o l u
    unfold Special at s
    have P0 : ¬ Free q w b 1 ∨ ¬ Free q w b (-1) := by
      rcases fail 1 (by decide) with m0|m0
      case inr => exact Or.inl m0
      rcases fail (-1) (by decide) with m1|m1
      case inr => exact Or.inr m1
      have := h0 m0
      have := h1 m1
      omega
    have P2 : ¬ Free q w b 2 ∨ ¬ Free q w b (-2) := by
      rcases fail 2 (by decide) with m2|m2
      case inr => exact Or.inl m2
      rcases fail (-2) (by decide) with m3|m3
      case inr => exact Or.inr m3
      have := h2 m2
      have := h3 m3
      omega
    have P4 : ¬ Free q w b 4 ∨ ¬ Free q w b (-4) := by
      rcases fail 4 (by decide) with m4|m4
      case inr => exact Or.inl m4
      rcases fail (-4) (by decide) with m5|m5
      case inr => exact Or.inr m5
      have := h4 m4
      have := h5 m5
      omega
    rcases P0 with i|i <;> rcases P2 with j|j <;> rcases P4 with k|k
    · exact b5 i j k
    · exact b6 i j k
    · exact b7 i j k
    · exact b8 i j k
    · exact b11 i j k
    · exact b12 i j k
    · exact b13 i j k
    · exact b14 i j k
  · refine ⟨?_, s⟩
    obtain ⟨y,z,hy,hz,h0,h1,h2,h3,h4,h5⟩ := hits (c:=b) p o L U
    unfold Special at s
    have P0 : ¬ Free q x c 1 ∨ ¬ Free q x c (-1) := by
      rcases fail 1 (by decide) with m0|m0
      case inl => exact Or.inl m0
      rcases fail (-1) (by decide) with m1|m1
      case inl => exact Or.inr m1
      have := h0 m0
      have := h1 m1
      omega
    have P2 : ¬ Free q x c 2 ∨ ¬ Free q x c (-2) := by
      rcases fail 2 (by decide) with m2|m2
      case inl => exact Or.inl m2
      rcases fail (-2) (by decide) with m3|m3
      case inl => exact Or.inr m3
      have := h2 m2
      have := h3 m3
      omega
    have P4 : ¬ Free q x c 4 ∨ ¬ Free q x c (-4) := by
      rcases fail 4 (by decide) with m4|m4
      case inl => exact Or.inl m4
      rcases fail (-4) (by decide) with m5|m5
      case inl => exact Or.inr m5
      have := h4 m4
      have := h5 m5
      omega
    rcases P0 with i|i <;> rcases P2 with j|j <;> rcases P4 with k|k
    · exact a5 i j k
    · exact a6 i j k
    · exact a7 i j k
    · exact a8 i j k
    · exact a11 i j k
    · exact a12 i j k
    · exact a13 i j k
    · exact a14 i j k

theorem fixedGrid {q r : ℤ} (v : ℕ) (p : 0 < q) (e : ¬ q ∣ ((v:ℤ)%q)*r) :
    1/(q:ℝ) ≤ distZ (v * ((r:ℝ)/q) - 0) := by
  let R := (v:ℤ)*r%q
  have l : 0 ≤ R := Int.emod_nonneg _ (by omega)
  have g : R < q := Int.emod_lt_of_pos _ p
  have z : R ≠ 0 := fun a => e (Int.modEq_zero_iff_dvd.mp
    (((Int.mod_modEq (v:ℤ) q).mul_right r).trans (Int.modEq_zero_iff_dvd.mpr
      (Int.dvd_of_emod_eq_zero a))))
  obtain ⟨j,hj⟩ := Int.modEq_iff_dvd.mp (Int.mod_modEq ((v:ℤ)*r) q)
  have E : (v:ℝ)*r - R = q*(j:ℝ) := by exact_mod_cast hj
  have P : (0:ℝ) < q := by exact_mod_cast p
  have A : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  have B : (R:ℝ)+1 ≤ q := by exact_mod_cast (show R+1 ≤ q by omega)
  apply away _ _ j <;> field_simp <;> linarith

theorem factor {q x r : ℤ} (p : 0 < q) (l : 0 < x) (u : x < q)
    (d : q ∣ x*r) (s : 0 < r) : ∃ i : ℤ, 0 < i ∧ i < r ∧ x*r = q*i := by
  obtain ⟨i,hi⟩ := d
  refine ⟨i,?_,?_,hi⟩
  · exact pos_of_mul_pos_right (hi ▸ mul_pos l s : 0 < q*i) p.le
  · exact lt_of_mul_lt_mul_left (hi ▸ mul_lt_mul_of_pos_right u s : q*i < q*r) p.le

theorem unitsGrid {q x r : ℤ} (p : 7 ≤ q) (o : q%2 = 1) (l : 0 < x) (u : x < q)
    (hr : r ∈ ([1,-1,2,-2,4,-4] : List ℤ)) : ¬ q ∣ x*r := by
  intro d
  have d' : q ∣ x*|r| := by
    rcases le_total 0 r with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h,mul_neg]; exact dvd_neg.mpr d
  have H : |r| = 1 ∨ |r| = 2 ∨ |r| = 4 := by
    simp at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨i,a,b,c⟩ := factor (by omega) l u d' (by omega)
  have I : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases I with rfl|rfl|rfl <;> rcases H with h|h|h <;> rw [h] at c <;> omega

theorem rescue {q x c : ℤ} (p : 7 ≤ q) (h : Special q x c) : Free q x c 3 := by
  unfold Special at h
  refine ⟨0,by omega,by omega,Int.modEq_zero_iff_dvd.mpr ?_,by omega,by omega,by omega⟩
  rcases h.1 with e|e
  · exact ⟨1,by omega⟩
  · exact ⟨2,by omega⟩

theorem oneGrid {q x c : ℤ} (p : 6 ≤ q) (l : 0 < x) (u : x < q) :
    ∃ r : ℤ, Free q x c r ∧ ∀ y : ℤ, 0 < y → y < q → y ≠ x → ¬ q ∣ y*r := by
  by_cases a : Free q x c 1
  · refine ⟨1,a,fun y L U _ d => ?_⟩
    obtain ⟨i,h,g,_⟩ := factor (by omega) L U d (by omega)
    omega
  by_cases b : Free q x c (-1)
  · refine ⟨-1,b,fun y L U _ d => ?_⟩
    rw [mul_neg] at d
    obtain ⟨i,h,g,_⟩ := factor (by omega) L U (dvd_neg.mp d) (by omega)
    omega
  have A := hit a l u (Int.modEq_iff_add_fac.mpr ⟨0,by omega⟩)
  have B := hit b (show 0 < q-x by omega) (by omega) (Int.modEq_iff_add_fac.mpr ⟨1,by omega⟩)
  refine ⟨2,?_,fun y L U ne d => ?_⟩
  · by_cases h : 2*x < q
    · exact ⟨2*x,by omega,h,Int.modEq_iff_add_fac.mpr ⟨0,by omega⟩,by omega,by omega,by omega⟩
    · exact ⟨2*x-q,by omega,by omega,Int.modEq_iff_add_fac.mpr ⟨-1,by omega⟩,
        by omega,by omega,by omega⟩
  · obtain ⟨i,h,g,e⟩ := factor (by omega) L U d (by omega)
    rw [show i = 1 by omega] at e
    omega
