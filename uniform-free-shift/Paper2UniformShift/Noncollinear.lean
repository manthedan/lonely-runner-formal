module

public import Paper2UniformShift.Planar
import Mathlib.Tactic

/-! # Theorem 1.3, non-collinear sets

The minima of `k Γ(V)` over the non-collinear sets of `k` integer vectors, of any length, are
`3/2, 3/2, 25/16, 3/2` for `k = 3, 4, 5, 6`. -/

@[expose] public section
noncomputable section

namespace Paper2

/-! ### From gathered runners to the free-shift separation -/

/-- If the runners can always be brought within `ρ` of one point, the antipode of this point has
distance at least `1 / 2 - ρ` from every runner. -/
theorem half_sub_le_freeSep {ι T : Type*} [Nonempty ι] {φ : ι → T → Circ} {ρ : ℝ}
    (h : ∀ α : ι → Circ, ∃ t c, ∀ i, ‖α i + φ i t - c‖ ≤ ρ) : 1 / 2 - ρ ≤ freeSep φ := by
  refine le_freeSep fun α => ?_
  obtain ⟨t, c, H⟩ := h α
  refine ⟨half - c, t, fun i => ?_⟩
  have : half - c + α i + φ i t = α i + φ i t - c + half := by abel
  rw [this, norm_add_half_eq]
  linarith [H i]

theorem Gathers.le_Gamma {k : ℕ} {V : Finset ℤ} (e : Fin k ≃ V) (hk : 0 < k) {ρ : ℝ}
    (h : Gathers (fun i => (e i).1) ρ) : 1 / 2 - ρ ≤ Gamma V := by
  have : Nonempty V := ⟨e ⟨0, hk⟩⟩
  refine half_sub_le_freeSep fun α => ?_
  obtain ⟨t, c, H⟩ := h (α ∘ e)
  exact ⟨t, c, fun u => by simpa using H (e.symm u)⟩

theorem Gathers₂.le_GammaRank {k r : ℕ} {V : Finset (Fin r → ℤ)} (e : Fin k ≃ V) (hk : 0 < k)
    (X Y : Fin r → ℤ) {ρ : ℝ}
    (h : Gathers₂ (fun i => ∑ j, (e i).1 j * X j) (fun i => ∑ j, (e i).1 j * Y j) ρ) :
    1 / 2 - ρ ≤ GammaRank V := by
  have : Nonempty V := ⟨e ⟨0, hk⟩⟩
  refine half_sub_le_freeSep fun α => ?_
  obtain ⟨s, t, c, H⟩ := h (α ∘ e)
  refine ⟨fun j => X j • s + Y j • t, c, fun u => ?_⟩
  have h1 := H (e.symm u)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, Finset.sum_smul, mul_smul] at h1
  simp only [smul_add, Finset.sum_add_distrib, ← add_assoc]
  exact h1

/-! ### Two linear forms -/

/-- Integer vectors on a real line have vanishing two-by-two minors. -/
theorem collinear_iff_minors {r : ℕ} {V : Finset (Fin r → ℤ)} {a b : Fin r → ℤ} (ha : a ∈ V)
    (hb : b ∈ V) (hab : a ≠ b) : Collinear ℝ (realVec '' (V : Set (Fin r → ℤ))) ↔
      ∀ c ∈ V, ∀ i j, (a i - b i) * (c j - b j) = (a j - b j) * (c i - b i) := by
  rw [collinear_iff_of_mem (Set.mem_image_of_mem realVec (Finset.mem_coe.2 hb))]
  constructor
  · rintro ⟨d, hd⟩ c hc i j
    obtain ⟨p, hp⟩ := hd _ (Set.mem_image_of_mem _ (Finset.mem_coe.2 ha))
    obtain ⟨q, hq⟩ := hd _ (Set.mem_image_of_mem _ (Finset.mem_coe.2 hc))
    have h1 : ∀ i, (a i - b i : ℝ) = p * d i := fun i => by
      have := congrFun hp i
      simp only [realVec, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    have h2 : ∀ i, (c i - b i : ℝ) = q * d i := fun i => by
      have := congrFun hq i
      simp only [realVec, vadd_eq_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linarith
    have h3 : ((a i - b i) * (c j - b j) : ℝ) = (a j - b j) * (c i - b i) := by
      rw [h1, h1, h2, h2]; ring
    exact_mod_cast h3
  · intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
    have hj' : ((a j - b j : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.2 hj
    refine ⟨realVec a - realVec b, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    refine ⟨((c j - b j : ℤ) : ℝ) / ((a j - b j : ℤ) : ℝ), ?_⟩
    ext i
    have h1 : (((a i - b i) * (c j - b j) : ℤ) : ℝ) = (((a j - b j) * (c i - b i) : ℤ) : ℝ) := by
      rw [h c hc i j]
    simp only [realVec, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, ← sub_eq_iff_eq_add, eq_div_iff hj']
    push_cast at h1 ⊢
    linarith

/-- The two forms used for a non-collinear set. -/
theorem exists_two_forms {k r : ℕ} {V : Finset (Fin r → ℤ)} (e : Fin k ≃ V) (hk : 2 ≤ k)
    (h : ¬Collinear ℝ (realVec '' (V : Set (Fin r → ℤ)))) : ∃ X Y : Fin r → ℤ,
      Function.Injective (fun i => ∑ j, (e i).1 j * Y j) ∧
      (∃ i i', (∑ j, (e i).1 j * X j) ≠ ∑ j, (e i').1 j * X j) ∧
      Longest (fun i => ∑ j, (e i).1 j * X j) (fun i => ∑ j, (e i).1 j * Y j) := by
  classical
  obtain ⟨Y, hY⟩ := exists_form V
  set y : Fin k → ℤ := fun i => ∑ j, (e i).1 j * Y j with hy
  have hyi : Function.Injective y := fun i i' hii => e.injective (Subtype.ext
    (hY (e i).2 (e i').2 hii))
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, ha⟩ := Finite.exists_max y
  obtain ⟨b, hb⟩ := Finite.exists_min y
  have hab : a ≠ b := by
    rintro rfl
    have h1 : ∀ i, i = a := fun i => hyi (le_antisymm (ha i) (hb i))
    have h2 := (h1 ⟨0, by omega⟩).trans (h1 ⟨1, by omega⟩).symm
    simp at h2
  have hab' : (e a).1 ≠ (e b).1 := fun h => hab (e.injective (Subtype.ext h))
  rw [collinear_iff_minors (e a).2 (e b).2 hab'] at h
  push Not at h
  obtain ⟨c, hc, p, q, hpq⟩ := h
  have hX : ∀ u : Fin r → ℤ, ∑ j, u j * (Pi.single q ((e a).1 p - (e b).1 p)
      - Pi.single p ((e a).1 q - (e b).1 q) : Fin r → ℤ) j
      = u q * ((e a).1 p - (e b).1 p) - u p * ((e a).1 q - (e b).1 q) := by
    intro u
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
  refine ⟨Pi.single q ((e a).1 p - (e b).1 p) - Pi.single p ((e a).1 q - (e b).1 q), Y, hyi,
    ⟨e.symm ⟨c, hc⟩, b, ?_⟩, a, b, hab, ?_, fun i i' hii => ?_⟩
  · rw [hX, hX, Equiv.apply_symm_apply]
    intro h; apply hpq; linarith
  · simp only [hX]; ring
  · change |y a - y b| ≤ |y i - y i'| at hii
    rw [abs_of_nonneg (sub_nonneg.2 (hb a))] at hii
    have h1 := ha i; have h2 := ha i'; have h3 := hb i; have h4 := hb i'
    rcases abs_cases (y i - y i') with h | h
    · exact Or.inl ⟨hyi (by omega), hyi (by omega)⟩
    · exact Or.inr ⟨hyi (by omega), hyi (by omega)⟩

/-! ### Lower bounds -/

section
variable {r : ℕ} {V : Finset (Fin r → ℤ)}

/-- **Theorem 1.3, non-collinear sets of four vectors.** `4 Γ(V) ≥ 3/2`. -/
theorem noncollinear_four (hV : V.card = 4)
    (h : ¬Collinear ℝ (realVec '' (V : Set (Fin r → ℤ)))) : 3 / 2 ≤ 4 * GammaRank V := by
  let e : Fin 4 ≃ V := (V.equivFinOfCardEq hV).symm
  obtain ⟨X, Y, h1, h2, h3⟩ := exists_two_forms e (by norm_num) h
  linarith [(gathers₂_four h1 h2 h3).le_GammaRank e (by norm_num)]

/-- **Theorem 1.3, non-collinear sets of five vectors.** `5 Γ(V) ≥ 25/16`. -/
theorem noncollinear_five (hV : V.card = 5)
    (h : ¬Collinear ℝ (realVec '' (V : Set (Fin r → ℤ)))) : 25 / 16 ≤ 5 * GammaRank V := by
  let e : Fin 5 ≃ V := (V.equivFinOfCardEq hV).symm
  obtain ⟨X, Y, h1, h2, h3⟩ := exists_two_forms e (by norm_num) h
  linarith [(gathers₂_five h1 h2 h3).le_GammaRank e (by norm_num)]

/-- **Theorem 1.3, non-collinear sets of six vectors.** `6 Γ(V) ≥ 3/2`. -/
theorem noncollinear_six (hV : V.card = 6)
    (h : ¬Collinear ℝ (realVec '' (V : Set (Fin r → ℤ)))) : 3 / 2 ≤ 6 * GammaRank V := by
  let e : Fin 6 ≃ V := (V.equivFinOfCardEq hV).symm
  obtain ⟨X, Y, h1, h2, h3⟩ := exists_two_forms e (by norm_num) h
  linarith [(gathers₂_six h1 h2 h3).le_GammaRank e (by norm_num)]

end

/-! ### Sharpness -/

/-- An upper bound for `Γ(V)` from closed chains, for a set of integers. -/
theorem Gamma_le_of_chains {V : Finset ℤ} (p : ℤ → ℝ) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ Set.Ico (0 : ℝ) 1, ∃ (a n : ℤ) (l : List (ℤ × ℤ)),
      (∀ i ∈ a :: l.map Prod.fst, i ∈ V) ∧ ((a, n) :: l ++ [(a, n + 1)]).IsChain (fun i j =>
        (p j.1 + j.1 * x + j.2) - (p i.1 + i.1 * x + i.2) ≤ w)) (s t : Circ) :
    ∃ i ∈ V, ‖s + (p i : Circ) + i • t‖ ≤ w / 2 := by
  obtain ⟨x, hx, rfl⟩ := exists_rep t
  obtain ⟨a, n, l, hl, hc⟩ := h x hx
  obtain ⟨i, hi, h2⟩ := closed_chain (fun i : ℤ => p i + i * x) hw a n l hc s
  refine ⟨i, hl i hi, ?_⟩
  have h3 : s + (p i : Circ) + i • (x : Circ) = s + ((p i + i * x : ℝ) : Circ) := by
    rw [AddCircle.coe_add, ← add_assoc, ← zsmul_eq_mul, AddCircle.coe_zsmul]
  rw [h3]; exact h2

theorem Gamma_le_of_witness {V : Finset ℤ} (p : ℤ → ℝ) {c : ℝ}
    (h : ∀ s t : Circ, ∃ i ∈ V, ‖s + (p i : Circ) + i • t‖ ≤ c) : Gamma V ≤ c :=
  freeSep_le (fun i => (p i.1 : Circ)) fun s t => let ⟨i, hi, h⟩ := h s t; ⟨⟨i, hi⟩, h⟩

/-- The phases `(0, 1, 3, 0) / 8` for the speeds `0, 1, 3, 4`. -/
def phase4 (i : ℤ) : ℝ := if i = 1 then 1 / 8 else if i = 3 then 3 / 8 else 0

/-- The largest gap of `{0, 1, 3, 4}` is at most `5/8` for the phases `(0, 1, 3, 0) / 8`. -/
theorem four_witness (s t : Circ) : ∃ i ∈ ({0, 1, 3, 4} : Finset ℤ),
    ‖s + (phase4 i : Circ) + i • t‖ ≤ 5 / 16 := by
  have p : phase4 0 = 0 ∧ phase4 1 = 1 / 8 ∧ phase4 3 = 3 / 8 ∧ phase4 4 = 0 := by simp [phase4]
  have h := Gamma_le_of_chains (V := {0, 1, 3, 4}) phase4 (w := 5 / 8) (by norm_num)
    (fun x ⟨h0, h1⟩ => ?_) s t
  · obtain ⟨i, hi, h⟩ := h; exact ⟨i, hi, by linarith⟩
  rcases le_total x (1 / 12) with c1 | c1
  · exact ⟨0, 0, [(3, 0)], by decide, by chain_check p⟩
  rcases le_total x (3 / 16) with c2 | c2
  · exact ⟨1, 0, [(3, 0)], by decide, by chain_check p⟩
  rcases le_total x (1 / 4) with c3 | c3
  · exact ⟨1, 0, [(4, 0)], by decide, by chain_check p⟩
  rcases le_total x (1 / 2) with c4 | c4
  · exact ⟨0, 0, [(1, 0)], by decide, by chain_check p⟩
  rcases le_total x (7 / 12) with c5 | c5
  · exact ⟨4, -2, [(1, 0)], by decide, by chain_check p⟩
  rcases le_total x (11 / 16) with c6 | c6
  · exact ⟨3, -2, [(1, 0)], by decide, by chain_check p⟩
  rcases le_total x (3 / 4) with c7 | c7
  · exact ⟨0, 0, [(3, -2)], by decide, by chain_check p⟩
  · exact ⟨4, -3, [(3, -2)], by decide, by chain_check p⟩

/-- Three vectors `(0,0), (1,0), (0,1)`. -/
def tri : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}

/-- The five vectors `(0,0), (1,0), (3,0), (4,0), (0,1)`. -/
def fiveSet : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![3, 0], ![4, 0], ![0, 1]}

theorem five_upper : 5 * GammaRank fiveSet ≤ 25 / 16 := by
  have h : GammaRank fiveSet ≤ 5 / 16 := by
    refine freeSep_le (fun v => (phase4 (v.1 0) : Circ)) fun s t => ?_
    obtain ⟨i, hi, h⟩ := four_witness s (t 0)
    refine ⟨⟨![i, 0], ?_⟩, by simpa [Fin.sum_univ_two] using h⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  linarith

/-- A plane set containing `(0,0), (1,0), (0,1)` is not collinear. -/
theorem not_collinear_of_tri {V : Finset (Fin 2 → ℤ)} (h : tri ⊆ V) :
    ¬Collinear ℝ (realVec '' (V : Set (Fin 2 → ℤ))) := by
  rw [collinear_iff_minors (a := ![1, 0]) (b := ![0, 0]) (h (by decide)) (h (by decide))
    (by decide)]
  intro hc
  have := hc ![0, 1] (h (by decide)) 0 1
  simp at this

/-- The values of `k Γ(V)` on the non-collinear sets of `k` integer vectors of any length. -/
def noncollinearValues (k : ℕ) : Set ℝ := {x | ∃ (r : ℕ) (V : Finset (Fin r → ℤ)), V.card = k ∧
  ¬Collinear ℝ (realVec '' (V : Set (Fin r → ℤ))) ∧ x = k * GammaRank V}

theorem isLeast_noncollinear_three : IsLeast (noncollinearValues 3) (3 / 2) := by
  constructor
  · have hn := not_collinear_of_tri (Finset.Subset.refl tri)
    exact ⟨2, tri, by decide, hn, by push_cast; exact (noncollinear_three (by decide) hn).symm⟩
  · rintro _ ⟨r, V, hV, hn, rfl⟩
    push_cast; exact (noncollinear_three hV hn).ge

/-- **Theorem 1.3, `k = 4`.** The minimum over non-collinear sets is `3/2`, at `{0,1}²`. -/
theorem isLeast_noncollinear_four : IsLeast (noncollinearValues 4) (3 / 2) := by
  constructor
  · exact ⟨2, grid 2, by decide, not_collinear_of_tri (by decide), by push_cast; exact grid22.symm⟩
  · rintro _ ⟨r, V, hV, hn, rfl⟩
    push_cast; exact noncollinear_four hV hn

/-- **Theorem 1.3, `k = 5`.** The minimum over non-collinear sets is `25/16`. -/
theorem isLeast_noncollinear_five : IsLeast (noncollinearValues 5) (25 / 16) := by
  constructor
  · have hn := not_collinear_of_tri (V := fiveSet) (by decide)
    exact ⟨2, fiveSet, by decide, hn, by
      push_cast; exact le_antisymm (noncollinear_five (by decide) hn) five_upper⟩
  · rintro _ ⟨r, V, hV, hn, rfl⟩
    push_cast; exact noncollinear_five hV hn

/-- **Theorem 1.3.** `6 Γ({0,1} × {0,1,2}) = 3/2`. -/
theorem grid23 : 6 * GammaRank (grid 3) = 3 / 2 :=
  le_antisymm grid23_upper (noncollinear_six (by decide) (not_collinear_of_tri (by decide)))

/-- **Theorem 1.3, `k = 6`.** The minimum over non-collinear sets is `3/2`, at `{0,1} × {0,1,2}`. -/
theorem isLeast_noncollinear_six : IsLeast (noncollinearValues 6) (3 / 2) := by
  constructor
  · exact ⟨2, grid 3, by decide, not_collinear_of_tri (by decide), by push_cast; exact grid23.symm⟩
  · rintro _ ⟨r, V, hV, hn, rfl⟩
    push_cast; exact noncollinear_six hV hn

end Paper2
