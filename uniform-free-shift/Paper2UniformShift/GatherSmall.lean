module

public import Paper2UniformShift.Gather
import Mathlib.Tactic

/-! # Three, four and five runners

Three runners with different integer speeds meet within `1 / 8` of a point, four within `3 / 16` and
five within `1 / 4`. The proofs split the speeds into the two parity classes. -/

@[expose] public section
noncomputable section

namespace Paper2

/-! ### Affine changes of the speeds -/

theorem Gathers.mono {ι : Type*} {v : ι → ℤ} {ρ σ : ℝ} (h : Gathers v ρ) (hρ : ρ ≤ σ) :
    Gathers v σ := fun α => let ⟨t, c, H⟩ := h α; ⟨t, c, fun i => (H i).trans hρ⟩

theorem Gathers.scale {ι : Type*} {v u : ι → ℤ} {ρ : ℝ} {m s : ℤ} (hs : s ≠ 0)
    (h : ∀ i, v i = m + s * u i) (hu : Gathers u ρ) : Gathers v ρ := by
  intro α
  obtain ⟨t, c, H⟩ := hu α
  obtain ⟨t', rfl⟩ := exists_zsmul_eq hs t
  refine ⟨t', c + m • t', fun i => ?_⟩
  have : α i + v i • t' - (c + m • t') = α i + u i • s • t' - c := by
    rw [h, add_smul, mul_comm, mul_smul]; abel
  rw [this]; exact H i

theorem Gathers.reindex {ι κ : Type*} {v : ι → ℤ} {ρ : ℝ} (e : κ ≃ ι)
    (h : Gathers (v ∘ e) ρ) : Gathers v ρ := by
  intro α
  obtain ⟨t, c, H⟩ := h (α ∘ e)
  exact ⟨t, c, fun i => by simpa using H (e.symm i)⟩

/-- Remove the common factor of all differences of the speeds. -/
theorem exists_primitive {k : ℕ} {v : Fin (k + 1) → ℤ} (hv : ∃ i, v i ≠ v 0) :
    ∃ (s m : ℤ) (u : Fin (k + 1) → ℤ), s ≠ 0 ∧ (∀ i, v i = m + s * u i) ∧
      ∀ q : ℤ, (∀ i j, q ∣ u i - u j) → IsUnit q := by
  classical
  obtain ⟨u, h1, h2⟩ := Finset.extract_gcd (s := Finset.univ) (fun i => v i - v 0)
    Finset.univ_nonempty
  set s := Finset.univ.gcd fun i => v i - v 0 with hs
  have h0 : s ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hv
    exact hi (sub_eq_zero.1 (Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i)))
  refine ⟨s, v 0, u, h0, fun i => by linarith [h1 i (Finset.mem_univ i)], fun q hq => ?_⟩
  have h3 : u 0 = 0 := by
    have := h1 0 (Finset.mem_univ 0)
    simpa [h0] using this
  have h4 : q ∣ Finset.univ.gcd u := Finset.dvd_gcd fun i _ => by simpa [h3] using hq i 0
  rw [h2] at h4
  exact isUnit_of_dvd_one h4

theorem inj3 {α : Type*} {a b c : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem inj3_of_nodup {α : Type*} {a b c : α} (h : [a, b, c].Nodup) :
    Function.Injective ![a, b, c] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact inj3 h.1.1 h.1.2 h.2.1

theorem inj4 {α : Type*} {a b c d : α} (h : [a, b, c, d].Nodup) :
    Function.Injective ![a, b, c, d] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem inj5 {α : Type*} {a b c d e : α} (h : [a, b, c, d, e].Nodup) :
    Function.Injective ![a, b, c, d, e] := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### Three runners -/

theorem Level.three {n : ℕ} {A B C : ℤ} (h : Level n A B C) (hAB : A ≠ B) (a b c : Circ) :
    ∃ t z : Circ, ‖a + A • t - z‖ ≤ 1 / 8 ∧ ‖b + B • t - z‖ ≤ 1 / 8 ∧ ‖c + C • t - z‖ ≤ 1 / 8 := by
  obtain ⟨t, h1, h2⟩ := h.meet hAB a b c
  obtain ⟨z, h3, h4⟩ := exists_mid (c + C • t) (a + A • t)
  exact ⟨t, z, by linarith, by rw [← h1]; linarith, by linarith⟩

/-- Three runners with different speeds meet within `1 / 8` of a point. -/
theorem gathers_three {v : Fin 3 → ℤ} (hv : Function.Injective v) : Gathers v (1 / 8) := by
  intro α
  have h01 : v 0 ≠ v 1 := hv.ne (by decide)
  have h02 : v 0 ≠ v 2 := hv.ne (by decide)
  have h12 : v 1 ≠ v 2 := hv.ne (by decide)
  obtain ⟨n, h | h | h⟩ := exists_level h01 h02
  · obtain ⟨t, z, h0, h1, h2⟩ := h.three h01 (α 0) (α 1) (α 2)
    exact ⟨t, z, Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩⟩
  · obtain ⟨t, z, h0, h2, h1⟩ := h.three h02 (α 0) (α 2) (α 1)
    exact ⟨t, z, Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩⟩
  · obtain ⟨t, z, h1, h2, h0⟩ := h.three h12 (α 1) (α 2) (α 0)
    exact ⟨t, z, Fin.forall_fin_succ.2 ⟨h0, Fin.forall_fin_two.2 ⟨h1, h2⟩⟩⟩

/-! ### Two pairs with equal differences -/

theorem norm_coe_sub_le {x y ρ : ℝ} {n : ℤ} (h : |x - y - n| ≤ ρ) : ‖(x : Circ) - (y : Circ)‖ ≤ ρ := by
  have : (x : Circ) - (y : Circ) = ((x - y - n : ℝ) : Circ) := by
    rw [AddCircle.coe_sub, AddCircle.coe_sub, coe_int_eq_zero, sub_zero]
  rw [this]; exact (norm_coe_le_abs _).trans h

/-- Two pairs, given by real coordinates, inside one arc of radius `3 / 16`. -/
theorem two_pairs {x₁ x₂ x₃ x₄ c₁ c₂ ρ₁ ρ₂ δ : ℝ} {n₁ n₂ n₃ n₄ m : ℤ} (h₁ : |x₁ - c₁ - n₁| ≤ ρ₁)
    (h₂ : |x₂ - c₁ - n₂| ≤ ρ₁) (h₃ : |x₃ - c₂ - n₃| ≤ ρ₂) (h₄ : |x₄ - c₂ - n₄| ≤ ρ₂)
    (hc : |c₁ - c₂ - m| ≤ δ) (hρ₁ : ρ₁ ≤ 3 / 16) (hρ₂ : ρ₂ ≤ 3 / 16) (h : ρ₁ + ρ₂ + δ ≤ 3 / 8) :
    ∃ z : Circ, ‖(x₁ : Circ) - z‖ ≤ 3 / 16 ∧ ‖(x₂ : Circ) - z‖ ≤ 3 / 16 ∧
      ‖(x₃ : Circ) - z‖ ≤ 3 / 16 ∧ ‖(x₄ : Circ) - z‖ ≤ 3 / 16 := by
  obtain ⟨z, h5, h6⟩ := exists_common (c₁ : Circ) (c₂ : Circ) hρ₁ hρ₂
    (by linarith [norm_coe_sub_le hc])
  exact ⟨z, h5 _ (norm_coe_sub_le h₁), h5 _ (norm_coe_sub_le h₂), h6 _ (norm_coe_sub_le h₃),
    h6 _ (norm_coe_sub_le h₄)⟩

/-- Speeds `-1, 1, s - 1, s + 1` with `s` odd: a time at which both pairs have the same gap, up to
orientation, and centres at distance at most `1 / 4`. -/
theorem pair_coordinates (k : ℤ) (a b c d : ℝ) : ∃ (T M β ζ : ℝ) (n₁ n₂ n₃ n₄ : ℤ),
    |β| ≤ 1 / 2 ∧ |ζ| ≤ 1 / 4 ∧ a - T = M + β / 4 + n₁ ∧ b + T = M - β / 4 + n₂ ∧
    c + 2 * k * T = M + ζ - β / 4 + n₃ ∧ d + (2 * k + 2) * T = M + ζ + β / 4 + n₄ := by
  set e : ℝ := d - c - (b - a) with he
  set β : ℝ := e - round e with hβ
  set T : ℝ := (-β / 2 - (b - a)) / 2 with hT
  set M : ℝ := a - T - β / 4 with hM
  set ζ : ℝ := c + 2 * k * T + β / 4 - M with hζ
  set j : ℤ := round (2 * ζ) with hj
  refine ⟨T + j / 2, M + j / 2, β, ζ - j / 2, -j, 0, k * j, round e + (k + 1) * j,
    abs_sub_round e, ?_, ?_, ?_, ?_, ?_⟩
  · have h := abs_sub_round (2 * ζ)
    rw [← hj] at h
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  · push_cast; linarith
  · push_cast; linarith
  · push_cast; linarith
  · push_cast
    have : d = c + (b - a) + β + round e := by rw [hβ, he]; ring
    rw [this]
    linarith

theorem abs_sub_add_abs_add_le {x y m : ℝ} (hx : |x| ≤ m) (hy : |y| ≤ m) :
    |x - y| + |x + y| ≤ 2 * m := by
  rw [abs_le] at hx hy
  rcases abs_cases (x - y) with h | h <;> rcases abs_cases (x + y) with h' | h' <;>
    linarith [h.1, h'.1]

/-- A displacement `ε` of the time in `pair_coordinates`. -/
theorem pairs_displace {k : ℤ} {a b c d T M β ζ : ℝ} {n₁ n₂ n₃ n₄ : ℤ}
    (h1 : a - T = M + β / 4 + n₁) (h2 : b + T = M - β / 4 + n₂)
    (h3 : c + 2 * k * T = M + ζ - β / 4 + n₃) (h4 : d + (2 * k + 2) * T = M + ζ + β / 4 + n₄)
    (ε m δ : ℝ) (e1 : |ε| ≤ m) (e2 : |β / 4| ≤ m) (e3 : |β / 4| + |ε| ≤ 3 / 16)
    (e4 : |ζ + (2 * k + 1) * ε| ≤ δ) (e5 : 2 * m + δ ≤ 3 / 8) : ∃ (T : ℝ) (z : Circ),
      ‖((a - T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧ ‖((b + T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧
      ‖((c + 2 * k * T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧
      ‖((d + (2 * k + 2) * T : ℝ) : Circ) - z‖ ≤ 3 / 16 := by
  refine ⟨T + ε, two_pairs (c₁ := M) (c₂ := M + (ζ + (2 * k + 1) * ε)) (n₁ := n₁) (n₂ := n₂)
    (n₃ := n₃) (n₄ := n₄) (m := 0) (ρ₁ := |β / 4 - ε|) (ρ₂ := |β / 4 + ε|) (δ := δ)
    ?_ ?_ ?_ ?_ ?_ ((abs_sub _ _).trans e3) ((abs_add_le _ _).trans e3) ?_⟩
  · apply le_of_eq; congr 1; linarith
  · rw [← abs_neg]; apply le_of_eq; congr 1; linarith
  · rw [← abs_neg]; apply le_of_eq; congr 1; linarith
  · apply le_of_eq; congr 1; linarith
  · rw [← abs_neg]; convert e4 using 2; push_cast; ring
  · linarith [abs_sub_add_abs_add_le e2 e1]

/-- The four-term progression `-1, 1, 0, 2`. -/
theorem pairs_one (a b c d : ℝ) : ∃ (T : ℝ) (z : Circ),
    ‖((a - T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧ ‖((b + T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧
    ‖((c + 2 * (0 : ℤ) * T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧
    ‖((d + (2 * (0 : ℤ) + 2) * T : ℝ) : Circ) - z‖ ≤ 3 / 16 := by
  obtain ⟨T, M, β, ζ, n₁, n₂, n₃, n₄, hβ, hζ, h1, h2, h3, h4⟩ := pair_coordinates 0 a b c d
  -- first kind of time: a small displacement
  have key := pairs_displace h1 h2 h3 h4
  simp only [Int.cast_zero, mul_zero, zero_add, one_mul] at key
  -- second kind of time: a quarter turn
  have key2 : ∀ (σ c₁ c₂ : ℝ) (m₁ m₂ m₃ m₄ m : ℤ) (ρ δ : ℝ),
      |M + β / 4 - σ / 4 - c₁ - m₁| ≤ ρ → |M - β / 4 + σ / 4 - c₁ - m₂| ≤ ρ →
      |M + ζ - β / 4 - c₂ - m₃| ≤ ρ → |M + ζ + β / 4 + σ / 2 - c₂ - m₄| ≤ ρ →
      |c₁ - c₂ - m| ≤ δ → ρ ≤ 3 / 16 → ρ + ρ + δ ≤ 3 / 8 → ∃ (T : ℝ) (z : Circ),
      ‖((a - T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧ ‖((b + T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧
      ‖((c + 0 * T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧ ‖((d + 2 * T : ℝ) : Circ) - z‖ ≤ 3 / 16 := by
    intro σ c₁ c₂ m₁ m₂ m₃ m₄ m ρ δ e1 e2 e3 e4 e5 e6 e7
    refine ⟨T + σ / 4, two_pairs (c₁ := c₁) (c₂ := c₂) (n₁ := n₁ + m₁) (n₂ := n₂ + m₂)
      (n₃ := n₃ + m₃) (n₄ := n₄ + m₄) (m := m) (ρ₁ := ρ) (ρ₂ := ρ) (δ := δ) ?_ ?_ ?_ ?_ e5 e6 e6 e7⟩
    · convert e1 using 2; push_cast; linarith
    · convert e2 using 2; push_cast; linarith
    · convert e3 using 2; push_cast at h3 ⊢; linarith
    · convert e4 using 2; push_cast at h4 ⊢; linarith
  simp only [Int.cast_zero, mul_zero, zero_add]
  have hb := abs_div β 4
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hb
  have hb0 := abs_nonneg β
  -- the sign opposite to `ζ`
  obtain ⟨τ, hτ, hτ'⟩ : ∃ τ : ℝ, |τ| = 1 ∧ ∀ r, 0 ≤ r → r ≤ |ζ| → |ζ + τ * r| ≤ |ζ| - r := by
    rcases le_total 0 ζ with h | h
    · refine ⟨-1, by norm_num, fun r h0 hr => ?_⟩
      rw [abs_of_nonneg h] at *
      rw [abs_of_nonneg (by linarith)]; linarith
    · refine ⟨1, by norm_num, fun r h0 hr => ?_⟩
      rw [abs_of_nonpos h] at *
      rw [abs_of_nonpos (by linarith)]; linarith
  have hr : ∀ r, 0 ≤ r → |τ * r| = r := fun r h => by rw [abs_mul, hτ, one_mul, abs_of_nonneg h]
  rcases le_total |ζ| (1 / 16) with hz | hz
  · exact key 0 (1 / 8) (1 / 16) (by norm_num) (by linarith) (by rw [abs_zero]; linarith)
      (by simpa using hz) (by norm_num)
  rcases le_total |ζ| (1 / 6) with hz' | hz'
  · have h := hτ' (1 / 16) (by norm_num) hz
    exact key (τ * (1 / 16)) (1 / 8) (5 / 48) (by rw [hr _ (by norm_num)]; norm_num) (by linarith)
      (by rw [hr _ (by norm_num)]; linarith) (by linarith) (by norm_num)
  rcases le_total |β| (3 / 8) with hb1 | hb1
  · have h := hτ' (|β| / 4) (by linarith) (by linarith)
    exact key (τ * (|β| / 4)) (|β| / 4) (|ζ| - |β| / 4) (by rw [hr _ (by linarith)]) hb.le
      (by rw [hr _ (by linarith)]; linarith) h (by linarith)
  rcases le_total |β| (5 / 12) with hb2 | hb2
  · have h := hτ' (3 / 16 - |β| / 4) (by linarith) (by linarith)
    exact key (τ * (3 / 16 - |β| / 4)) (|β| / 4) (|ζ| - (3 / 16 - |β| / 4))
      (by rw [hr _ (by linarith)]; linarith) hb.le (by rw [hr _ (by linarith)]; linarith) h
      (by linarith)
  rcases le_total 0 ζ with s1 | s1 <;> rcases le_total 0 β with s2 | s2 <;>
    simp only [abs_of_nonneg, abs_of_nonpos, s1, s2] at hb2 hz' hβ hζ
  · refine key2 1 M (M + ζ - 1 / 4) 0 0 0 1 0 (1 / 4 - β / 4) (1 / 4 - ζ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | (rw [abs_le]; push_cast; constructor <;> linarith) | linarith
  · refine key2 1 (M + 1 / 2) (M + ζ + 1 / 4) (-1) 0 0 0 0 (1 / 4 + β / 4) (1 / 4 - ζ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | (rw [abs_le]; push_cast; constructor <;> linarith) | linarith
  · refine key2 (-1) (M + 1 / 2) (M + ζ - 1 / 4) 0 (-1) 0 0 1 (1 / 4 - β / 4) (1 / 4 + ζ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | (rw [abs_le]; push_cast; constructor <;> linarith) | linarith
  · refine key2 (-1) M (M + ζ + 1 / 4) 0 0 0 (-1) 0 (1 / 4 + β / 4) (1 / 4 + ζ)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      first | (rw [abs_le]; push_cast; constructor <;> linarith) | linarith

/-- Speeds `-1, 1, 2 k, 2 k + 2`. -/
theorem gathers_two_pairs (k : ℤ) : Gathers ![-1, 1, 2 * k, 2 * k + 2] (3 / 16) := by
  have main : (∀ a b c d : ℝ, ∃ (T : ℝ) (z : Circ),
      ‖((a - T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧ ‖((b + T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧
      ‖((c + 2 * k * T : ℝ) : Circ) - z‖ ≤ 3 / 16 ∧
      ‖((d + (2 * k + 2) * T : ℝ) : Circ) - z‖ ≤ 3 / 16) := by
    intro a b c d
    by_cases h0 : k = 0
    · subst h0; exact pairs_one a b c d
    by_cases h1 : k = -1
    · subst h1
      obtain ⟨T, z, e1, e2, e3, e4⟩ := pairs_one c d a b
      have e : ∀ x y : ℝ, x = y - T → ((x : ℝ) : Circ) - (z - (T : Circ)) = (y : Circ) - z := by
        rintro x y rfl
        rw [AddCircle.coe_sub]; abel
      refine ⟨T, z - (T : Circ), ?_, ?_, ?_, ?_⟩
      · rw [e _ (a + 2 * (0 : ℤ) * T) (by push_cast; ring)]; exact e3
      · rw [e _ (b + (2 * (0 : ℤ) + 2) * T) (by push_cast; ring)]; exact e4
      · rw [e _ (c - T) (by push_cast; ring)]; exact e1
      · rw [e _ (d + T) (by push_cast; ring)]; exact e2
    · obtain ⟨T, M, β, ζ, n₁, n₂, n₃, n₄, hβ, hζ, h1, h2, h3, h4⟩ := pair_coordinates k a b c d
      have h5 : (3 : ℝ) ≤ |2 * (k : ℝ) + 1| := by
        have h : 3 ≤ |2 * k + 1| := by rw [le_abs]; omega
        have h' : ((3 : ℤ) : ℝ) ≤ ((|2 * k + 1| : ℤ) : ℝ) := Int.cast_le.2 h
        push_cast at h'; exact h'
      have h6 : (2 * k + 1 : ℝ) ≠ 0 := by intro h; rw [h] at h5; norm_num at h5
      have hb := abs_div β 4
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hb
      have h7 : |-(3 / 4) * ζ / (2 * k + 1)| ≤ 1 / 16 := by
        rw [abs_div, div_le_iff₀ (by linarith), abs_mul]
        norm_num
        linarith
      refine pairs_displace h1 h2 h3 h4 (-(3 / 4) * ζ / (2 * k + 1)) (1 / 8) (1 / 16) (by linarith)
        (by linarith) (by linarith) ?_ (by norm_num)
      rw [mul_div_cancel₀ _ h6, abs_le]
      rw [abs_le] at hζ
      constructor <;> linarith [hζ.1, hζ.2]
  intro α
  choose a ha using fun i => QuotientAddGroup.mk_surjective (α i)
  have e : ∀ i (n : ℤ) (T : ℝ), α i + n • (T : Circ) = ((a i + n * T : ℝ) : Circ) := by
    intro i n T
    rw [← ha i, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  obtain ⟨T, z, h0, h1, h2, h3⟩ := main (a 0) (a 1) (a 2) (a 3)
  refine ⟨(T : Circ), z, fun i => ?_⟩
  rw [e]
  fin_cases i
  · convert h0 using 4; simp; ring
  · convert h1 using 4; simp
  · convert h2 using 4; simp
  · convert h3 using 4; simp

/-! ### Four runners -/

/-- Two pairs with equal differences: `A - B = C - D` even, `A - C` odd. -/
theorem gathers_parallelogram {A B C D : ℤ} (h : A - B = C - D) (hAB : A ≠ B)
    (hp : A % 2 = B % 2) (hr : A % 2 ≠ C % 2) : Gathers ![A, B, C, D] (3 / 16) := by
  have hp0 : A - B ≠ 0 := sub_ne_zero.2 hAB
  set g := Int.gcd (A - B) (A - C) with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left _ hp0
  obtain ⟨p, hp1⟩ : (g : ℤ) ∣ A - B := Int.gcd_dvd_left ..
  obtain ⟨r, hr1⟩ : (g : ℤ) ∣ A - C := Int.gcd_dvd_right ..
  have hr2 : (g : ℤ) * r % 2 = 1 := by omega
  have hg2 : (g : ℤ) % 2 = 1 ∧ r % 2 = 1 := by
    rcases Int.emod_two_eq_zero_or_one (g : ℤ) with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one r with h2 | h2 <;> simp [Int.mul_emod, h1, h2] at hr2 ⊢
  have hp2 : p % 2 = 0 := by
    have h1 : (g : ℤ) * p % 2 = 0 := by omega
    rcases Int.emod_two_eq_zero_or_one p with h2 | h2
    · exact h2
    · simp [Int.mul_emod, hg2.1, h2] at h1
  have hp3 : p ≠ 0 := by rintro rfl; simp at hp1; exact hp0 hp1
  by_cases h2 : p = 2 ∨ p = -2
  · -- speeds `-1, 1, s - 1, s + 1` up to an affine map
    have hg3 : (g : ℤ) ≠ 0 := by exact_mod_cast hg0.ne'
    rcases h2 with rfl | rfl
    · refine Gathers.scale (m := A - g) (s := -g) (neg_ne_zero.2 hg3) ?_
        (gathers_two_pairs ((r - 1) / 2))
      have : 2 * ((r - 1) / 2) = r - 1 := by omega
      rw [this]
      intro i; fin_cases i
      · simp
      · simp; linarith
      · simp; linarith
      · simp; linarith
    · refine Gathers.scale (m := A + g) (s := g) hg3 ?_ (gathers_two_pairs ((-r - 1) / 2))
      have : 2 * ((-r - 1) / 2) = -r - 1 := by omega
      rw [this]
      intro i; fin_cases i
      · simp
      · simp; linarith
      · simp; linarith
      · simp; linarith
  · -- at least four equispaced positions of the two centres
    have h3 : 4 ≤ |p| := by rw [le_abs]; omega
    intro α
    obtain ⟨β, hβ, -, hβ'⟩ := exists_short (α 0 - α 1 - (α 2 - α 3))
    obtain ⟨t, ht⟩ := exists_zsmul_eq hp0 (((β / 2 : ℝ) : Circ) - (α 0 - α 1))
    have hn : ‖((β / 2 : ℝ) : Circ)‖ ≤ 1 / 4 := (norm_coe_le_abs _).trans (by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith)
    have e1 : α 0 + A • t - (α 1 + B • t) = ((β / 2 : ℝ) : Circ) := by
      have : α 0 + A • t - (α 1 + B • t) = α 0 - α 1 + (A - B) • t := by rw [sub_smul]; abel
      rw [this, ht]; abel
    have e2 : α 2 + C • t - (α 3 + D • t) = -((β / 2 : ℝ) : Circ) := by
      have h4 : α 2 + C • t - (α 3 + D • t) = α 2 - α 3 + (A - B) • t := by
        rw [h, sub_smul]; abel
      have h5 : (β : Circ) = ((β / 2 : ℝ) : Circ) + ((β / 2 : ℝ) : Circ) := by
        rw [← AddCircle.coe_add]; congr 1; ring
      have h6 : α 2 - α 3 = α 0 - α 1 - (β : Circ) := by rw [hβ]; abel
      rw [h4, ht, h6, h5]; abel
    obtain ⟨m₁, h4, h5⟩ := exists_mid (α 0 + A • t) (α 1 + B • t)
    obtain ⟨m₂, h6, h7⟩ := exists_mid (α 2 + C • t) (α 3 + D • t)
    rw [e1] at h4 h5
    rw [e2, norm_neg] at h6 h7
    obtain ⟨x, hx, hx'⟩ := exists_equi hp0 (A - C) (m₁ - m₂)
    have h8 : ‖m₁ + A • x - (m₂ + C • x)‖ ≤ 1 / 8 := by
      have : m₁ + A • x - (m₂ + C • x) = m₁ - m₂ + (A - C) • x := by rw [sub_smul]; abel
      rw [this]
      refine hx'.trans ?_
      have hg4 : (0 : ℝ) < g := by exact_mod_cast hg0
      have h9 : |((A - B : ℤ) : ℝ)| = g * |(p : ℝ)| := by
        rw [hp1]; push_cast; rw [abs_mul, abs_of_pos hg4]
      have h10 : (4 : ℝ) ≤ |(p : ℝ)| := by exact_mod_cast h3
      rw [h9, ← hg, div_le_iff₀ (by positivity)]
      nlinarith
    have hB : B • x = A • x := by
      have : B = A - (A - B) := by ring
      rw [this, sub_smul, hx, sub_zero]
    have hD : D • x = C • x := by
      have : D = C - (A - B) := by linarith
      rw [this, sub_smul, hx, sub_zero]
    obtain ⟨c, h9, h10⟩ := exists_common (m₁ + A • x) (m₂ + C • x) (ρ₁ := 1 / 8) (ρ₂ := 1 / 8)
      (R := 3 / 16) (by norm_num) (by norm_num) (by linarith)
    refine ⟨t + x, c, fun i => ?_⟩
    fin_cases i
    · exact h9 _ (le_trans (le_of_eq (congrArg _ (by simp [smul_add]; abel))) (h4.trans (by linarith)))
    · exact h9 _ (le_trans (le_of_eq (congrArg _ (by simp [smul_add, hB]; abel))) (h5.trans (by linarith)))
    · exact h10 _ (le_trans (le_of_eq (congrArg _ (by simp [smul_add]; abel))) (h6.trans (by linarith)))
    · exact h10 _ (le_trans (le_of_eq (congrArg _ (by simp [smul_add, hD]; abel))) (h7.trans (by linarith)))

section
variable {ι : Type*} {v : ι → ℤ} (α : ι → Circ)

/-- Two runners meet at a time when another pair is within `1 / 4`, unless `v i - v j` divides
`v k - v l`. -/
theorem exists_meet_quarter {i j k l : ι} (hij : v i ≠ v j) (h : ¬v i - v j ∣ v k - v l) :
    ∃ t : Circ, α i + v i • t = α j + v j • t ∧
      ‖α k + v k • t - (α l + v l • t)‖ ≤ 1 / 4 := by
  have h0 := sub_ne_zero.2 hij
  obtain ⟨t, ht⟩ := exists_zsmul_eq h0 (α j - α i)
  obtain ⟨x, h1, h2⟩ := exists_equi_quarter h0 h (α k - α l + (v k - v l) • t)
  refine ⟨t + x, ?_, ?_⟩
  · rw [← sub_eq_zero]
    have : α i + v i • (t + x) - (α j + v j • (t + x)) =
        (v i - v j) • t + (v i - v j) • x - (α j - α i) := by
      simp only [sub_smul, smul_add]; abel
    rw [this, ht, h1]; abel
  · convert h2 using 2
    simp only [sub_smul, smul_add]; abel

/-- Four runners, two of each parity. -/
theorem four_two_two {i j k l : ι} (hij : v i ≠ v j) (hkl : v k ≠ v l) (h1 : v i % 2 = v j % 2)
    (h2 : v k % 2 = v l % 2) (h3 : v i % 2 ≠ v k % 2) : ∃ t c : Circ,
    ‖α i + v i • t - c‖ ≤ 3 / 16 ∧ ‖α j + v j • t - c‖ ≤ 3 / 16 ∧
    ‖α k + v k • t - c‖ ≤ 3 / 16 ∧ ‖α l + v l • t - c‖ ≤ 3 / 16 := by
  by_cases h4 : v i - v j ∣ v k - v l
  · by_cases h5 : v k - v l ∣ v i - v j
    · have h6 : v i - v j = v k - v l ∨ v i - v j = v l - v k := by
        rcases Int.natAbs_eq_natAbs_iff.1 (Int.natAbs_dvd_natAbs.2 h4 |>.antisymm
          (Int.natAbs_dvd_natAbs.2 h5)) with h | h
        · exact Or.inl h
        · exact Or.inr (by linarith)
      rcases h6 with h6 | h6
      · obtain ⟨t, c, h⟩ := gathers_parallelogram h6 hij h1 h3 ![α i, α j, α k, α l]
        exact ⟨t, c, h 0, h 1, h 2, h 3⟩
      · obtain ⟨t, c, h⟩ := gathers_parallelogram h6 hij h1 (by omega) ![α i, α j, α l, α k]
        exact ⟨t, c, h 0, h 1, h 3, h 2⟩
    · obtain ⟨t, h6, h7⟩ := exists_meet_quarter α hkl h5
      obtain ⟨m, h8, h9⟩ := exists_mid (α i + v i • t) (α j + v j • t)
      obtain ⟨t', c, h10, h11⟩ := exists_join Nat.prime_two (A := v i) (D := v k)
        (by push_cast; omega) t m (α k + v k • t) (ρ₁ := 1 / 8) (ρ₂ := 0) (R := 3 / 16)
        (by norm_num) (by norm_num) (by norm_num)
      exact ⟨t', c, h10 _ _ (by simp) (by linarith), h10 _ _ (by push_cast; omega) (by linarith),
        h11 _ _ (by simp) (by simp), h11 _ _ (by push_cast; omega) (by rw [h6]; simp)⟩
  · obtain ⟨t, h6, h7⟩ := exists_meet_quarter α hij h4
    obtain ⟨m, h8, h9⟩ := exists_mid (α k + v k • t) (α l + v l • t)
    obtain ⟨t', c, h10, h11⟩ := exists_join Nat.prime_two (A := v i) (D := v k)
      (by push_cast; omega) t (α i + v i • t) m (ρ₁ := 0) (ρ₂ := 1 / 8) (R := 3 / 16)
      (by norm_num) (by norm_num) (by norm_num)
    exact ⟨t', c, h10 _ _ (by simp) (by simp), h10 _ _ (by push_cast; omega) (by rw [h6]; simp),
      h11 _ _ (by simp) (by linarith), h11 _ _ (by push_cast; omega) (by linarith)⟩

/-- Four runners, three of one parity. -/
theorem four_three_one {i j k l : ι} (hij : v i ≠ v j) (hik : v i ≠ v k) (hjk : v j ≠ v k)
    (h1 : v i % 2 = v j % 2) (h2 : v i % 2 = v k % 2) (h3 : v i % 2 ≠ v l % 2) : ∃ t c : Circ,
    ‖α i + v i • t - c‖ ≤ 3 / 16 ∧ ‖α j + v j • t - c‖ ≤ 3 / 16 ∧
    ‖α k + v k • t - c‖ ≤ 3 / 16 ∧ ‖α l + v l • t - c‖ ≤ 3 / 16 := by
  obtain ⟨t, z, h⟩ := gathers_three (inj3 hij hik hjk) ![α i, α j, α k]
  obtain ⟨t', c, h4, h5⟩ := exists_join Nat.prime_two (A := v i) (D := v l) (by push_cast; omega)
    t z (α l + v l • t) (ρ₁ := 1 / 8) (ρ₂ := 0) (R := 3 / 16) (by norm_num) (by norm_num)
    (by norm_num)
  exact ⟨t', c, h4 _ _ (by simp) (h 0), h4 _ _ (by push_cast; omega) (h 1),
    h4 _ _ (by push_cast; omega) (h 2), h5 _ _ (by simp) (by simp)⟩

end

/-- Four runners with different speeds meet within `3 / 16` of a point. -/
theorem gathers_four {v : Fin 4 → ℤ} (hv : Function.Injective v) : Gathers v (3 / 16) := by
  obtain ⟨s, m, u, hs, hu, hp⟩ := exists_primitive ⟨1, hv.ne (by decide)⟩
  refine Gathers.scale hs hu fun α => ?_
  have hu' : ∀ i j, i ≠ j → u i ≠ u j := fun i j hij h => hij (hv (by rw [hu, hu, h]))
  have hp2 : ¬∀ i j, (2 : ℤ) ∣ u i - u j := fun h => by
    have := hp 2 h; rw [Int.isUnit_iff] at this; omega
  have key : ∀ i j k l : Fin 4, [i, j, k, l].Nodup → (u i % 2 = u j % 2 ∧ u k % 2 = u l % 2 ∧
      u i % 2 ≠ u k % 2 ∨ u i % 2 = u j % 2 ∧ u i % 2 = u k % 2 ∧ u i % 2 ≠ u l % 2) →
      ∃ t c : Circ, ‖α i + u i • t - c‖ ≤ 3 / 16 ∧ ‖α j + u j • t - c‖ ≤ 3 / 16 ∧
        ‖α k + u k • t - c‖ ≤ 3 / 16 ∧ ‖α l + u l • t - c‖ ≤ 3 / 16 := by
    intro i j k l hn h
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact four_two_two α (hu' _ _ (by tauto)) (hu' _ _ (by tauto)) h1 h2 h3
    · exact four_three_one α (hu' _ _ (by tauto)) (hu' _ _ (by tauto)) (hu' _ _ (by tauto)) h1 h2 h3
  have fin : ∀ i j k l : Fin 4, (∀ x, x ∈ [i, j, k, l]) → (∃ t c : Circ,
      ‖α i + u i • t - c‖ ≤ 3 / 16 ∧ ‖α j + u j • t - c‖ ≤ 3 / 16 ∧
      ‖α k + u k • t - c‖ ≤ 3 / 16 ∧ ‖α l + u l • t - c‖ ≤ 3 / 16) →
      ∃ t c : Circ, ∀ i, ‖α i + u i • t - c‖ ≤ 3 / 16 := by
    rintro i j k l hx ⟨t, c, h1, h2, h3, h4⟩
    refine ⟨t, c, fun x => ?_⟩
    have := hx x
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  have par : ∀ i, u i % 2 = 0 ∨ u i % 2 = 1 := fun i => by omega
  have hp3 : ¬(u 0 % 2 = u 1 % 2 ∧ u 0 % 2 = u 2 % 2 ∧ u 0 % 2 = u 3 % 2) := by
    rintro ⟨h1, h2, h3⟩
    refine hp2 fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  rcases par 0 with h0 | h0 <;> rcases par 1 with h1 | h1 <;> rcases par 2 with h2 | h2 <;>
    rcases par 3 with h3 | h3 <;> first
    | (exfalso; omega)
    | exact fin 0 1 2 3 (by decide) (key 0 1 2 3 (by decide) (by omega))
    | exact fin 0 2 1 3 (by decide) (key 0 2 1 3 (by decide) (by omega))
    | exact fin 0 3 1 2 (by decide) (key 0 3 1 2 (by decide) (by omega))
    | exact fin 0 2 3 1 (by decide) (key 0 2 3 1 (by decide) (by omega))
    | exact fin 1 2 3 0 (by decide) (key 1 2 3 0 (by decide) (by omega))

end Paper2
