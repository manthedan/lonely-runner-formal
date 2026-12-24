module

public import Paper2UniformShift.Data.Roots1
public import Paper2UniformShift.Data.Roots2
public import Paper2UniformShift.Data.Roots3
public import Paper2UniformShift.Data.Lifts1
public import Paper2UniformShift.Data.Lifts2
public import Paper2UniformShift.Data.Lifts3
public import Paper2UniformShift.Data.Lifts4
public import Paper2UniformShift.Data.Lifts5
public import Paper2UniformShift.Data.Lifts6
public import Paper2UniformShift.Data.Tails
import Mathlib.Tactic

/-! # The classification of six integer speeds

Every pattern modulo 17 is eliminated, up to the four exceptional sets. The names of the lemmas of
the form `kill_M_x` give the modulus and the pattern. -/

@[expose] public section

namespace Paper2

/-- Every pattern modulo 17 leads to the bound `9 / 34` or to an exceptional set. -/
theorem kill_all : ∀ j < 282, Kill 17 (cls patterns j) := by
  have d0 := kill_136_0_0_0_1_1_2 kill_272_0_0_0_1_1_2
  have d1 := kill_136_0_1_1_2_2_3 kill_272_0_1_1_2_2_3
  have d2 := kill_136_0_1_2_3_4_5 kill_272_0_1_2_3_4_5
  have d3 := kill_136_0_1_2_3_4_6 kill_272_0_1_2_3_4_6
  have d4 := kill_136_0_1_2_3_4_7 kill_272_0_1_2_3_4_7
  have d5 := kill_136_0_1_2_4_5_6 kill_272_0_1_2_4_5_6
  have d6 := kill_136_0_1_2_4_5_7
  have c0 := kill_68_0_0_0_1_1_2 d0
  have c1 := kill_68_0_1_1_2_2_3 d1
  have c2 := kill_68_0_1_2_3_4_5 d2
  have c3 := kill_68_0_1_2_3_4_6 d3
  have c4 := kill_68_0_1_2_3_4_7 d4
  have c5 := kill_68_0_1_2_4_5_6 d5
  have c6 := kill_68_0_1_2_4_5_7 d6
  have b0 := kill_34_0_0_0_1_1_2 c0
  have b1 := kill_34_0_1_1_2_2_3 c1
  have b2 := kill_34_0_1_2_3_4_5 c2
  have b3 := kill_34_0_1_2_3_4_6 c3
  have b4 := kill_34_0_1_2_3_4_7 c4
  have b5 := kill_34_0_1_2_4_5_6 c5
  have b6 := kill_34_0_1_2_4_5_7 c6
  have b7 := kill_34_0_1_20_21_6_7
  have b8 := kill_34_0_19_3_4_23_8
  have a0 := kill_17_0_0_0_1_1_2 b0
  have a1 := kill_17_0_0_1_1_3_3
  have a2 := kill_17_0_0_1_1_4_4
  have a3 := kill_17_0_1_1_2_2_3 b1
  have a4 := kill_17_0_1_2_3_4_5 b2
  have a5 := kill_17_0_1_2_3_4_6 b3
  have a6 := kill_17_0_1_2_3_4_7 b4
  have a7 := kill_17_0_1_2_3_4_8
  have a8 := kill_17_0_1_2_3_5_6
  have a9 := kill_17_0_1_2_4_5_6 b5
  have a10 := kill_17_0_1_2_4_5_7 b6
  have a11 := kill_17_0_1_2_4_5_8
  have a12 := kill_17_0_1_2_4_5_9
  have a13 := kill_17_0_1_2_4_6_8
  have a14 := kill_17_0_1_2_5_6_7
  have a15 := kill_17_0_1_2_5_6_8
  have a16 := kill_17_0_1_2_5_7_8
  have a17 := kill_17_0_1_2_6_7_9
  have a18 := kill_17_0_1_2_6_8_9
  have a19 := kill_17_0_1_3_4_6_7 b7
  have a20 := kill_17_0_2_3_4_5_8
  have a21 := kill_17_0_2_3_4_6_8 b8
  intro j hj
  rcases lt_or_ge j 158 with h1 | h1
  · exact kill_patterns_1 j (by omega) h1
  rcases lt_or_ge j 213 with h2 | h2
  · exact kill_patterns_2 j (by omega) h2
  rcases lt_or_ge j 260 with h3 | h3
  · exact kill_patterns_3 j (by omega) h3
  interval_cases j
  · exact (by decide +kernel : cls patterns 260 = [0, 0, 0, 1, 1, 2]) ▸ a0
  · exact (by decide +kernel : cls patterns 261 = [0, 0, 1, 1, 3, 3]) ▸ a1
  · exact (by decide +kernel : cls patterns 262 = [0, 0, 1, 1, 4, 4]) ▸ a2
  · exact (by decide +kernel : cls patterns 263 = [0, 1, 1, 2, 2, 3]) ▸ a3
  · exact (by decide +kernel : cls patterns 264 = [0, 1, 2, 3, 4, 5]) ▸ a4
  · exact (by decide +kernel : cls patterns 265 = [0, 1, 2, 3, 4, 6]) ▸ a5
  · exact (by decide +kernel : cls patterns 266 = [0, 1, 2, 3, 4, 7]) ▸ a6
  · exact (by decide +kernel : cls patterns 267 = [0, 1, 2, 3, 4, 8]) ▸ a7
  · exact (by decide +kernel : cls patterns 268 = [0, 1, 2, 3, 5, 6]) ▸ a8
  · exact (by decide +kernel : cls patterns 269 = [0, 1, 2, 4, 5, 6]) ▸ a9
  · exact (by decide +kernel : cls patterns 270 = [0, 1, 2, 4, 5, 7]) ▸ a10
  · exact (by decide +kernel : cls patterns 271 = [0, 1, 2, 4, 5, 8]) ▸ a11
  · exact (by decide +kernel : cls patterns 272 = [0, 1, 2, 4, 5, 9]) ▸ a12
  · exact (by decide +kernel : cls patterns 273 = [0, 1, 2, 4, 6, 8]) ▸ a13
  · exact (by decide +kernel : cls patterns 274 = [0, 1, 2, 5, 6, 7]) ▸ a14
  · exact (by decide +kernel : cls patterns 275 = [0, 1, 2, 5, 6, 8]) ▸ a15
  · exact (by decide +kernel : cls patterns 276 = [0, 1, 2, 5, 7, 8]) ▸ a16
  · exact (by decide +kernel : cls patterns 277 = [0, 1, 2, 6, 7, 9]) ▸ a17
  · exact (by decide +kernel : cls patterns 278 = [0, 1, 2, 6, 8, 9]) ▸ a18
  · exact (by decide +kernel : cls patterns 279 = [0, 1, 3, 4, 6, 7]) ▸ a19
  · exact (by decide +kernel : cls patterns 280 = [0, 2, 3, 4, 5, 8]) ▸ a20
  · exact (by decide +kernel : cls patterns 281 = [0, 2, 3, 4, 6, 8]) ▸ a21

/-- The runners `0, …, 5`, and zero speed for the others. -/
def ext (v : Fin 6 → ℤ) (n : ℕ) : ℤ := if h : n < 6 then v ⟨n, h⟩ else 0

theorem ext_val (v : Fin 6 → ℤ) (i : Fin 6) : ext v i = v i := by simp [ext]

theorem ext_inj {v : Fin 6 → ℤ} (hv : Function.Injective v) : Inj6 (ext v) := by
  intro a ha b hb hab h
  rw [← Fin.val_mk ha, ← Fin.val_mk hb, ext_val, ext_val] at h
  exact hab (congrArg Fin.val (hv h))

theorem gathers_of_ext {v : Fin 6 → ℤ} {ρ : ℝ}
    (h : ∀ α : ℕ → Circ, ∃ t c : Circ, ∀ l < 6, ‖α l + ext v l • t - c‖ ≤ ρ) : Gathers v ρ := by
  intro α
  obtain ⟨t, c, h⟩ := h fun n => if h : n < 6 then α ⟨n, h⟩ else 0
  refine ⟨t, c, fun i => ?_⟩
  have := h i i.2
  rwa [ext_val, dite_eq_left i.2] at this

/-- The speeds are an affine image of one of the four exceptional sets, in some order. -/
def Exceptional (v : Fin 6 → ℤ) : Prop := ∃ P ∈ specials, ∃ σ : Equiv.Perm (Fin 6), ∃ a b : ℤ,
  ∀ i, v (σ i) = a + b * nth P i

theorem inverse_mod : ∀ u < 17, u ≠ 0 → ∃ w < 17, w * u % 17 = 1 := by decide

/-- The classification for speeds without a common residue modulo 2 or 17. -/
theorem classify_primitive {v : Fin 6 → ℤ} (hv : Function.Injective v)
    (h2 : ¬∀ i j, (2 : ℤ) ∣ v i - v j) (h17 : ¬∀ i j, (17 : ℤ) ∣ v i - v j) :
    Gathers v (9 / 34) ∨ Exceptional v := by
  let r : Fin 6 → ℕ := fun i => (v i % 17).toNat
  have hr : ∀ i, (r i : ℤ) = v i % 17 := fun i => Int.toNat_of_nonneg (by omega)
  have hr17 : ∀ a ∈ List.ofFn r, a < 17 := by
    intro a ha; obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 ha; have := hr i; omega
  rcases linked_patterns (List.length_ofFn (f := r)) hr17 with h | ⟨k, hk, u, c, hu, h⟩
  · left
    push Not at h17
    obtain ⟨i, j, hij⟩ := h17
    refine gathers_two_residues hv hij fun l => ?_
    have h3 := hr i; have h4 := hr j; have h5 := hr l
    have hm : ∀ i, r i ∈ List.ofFn r := fun i => (List.mem_ofFn' _ _).2 ⟨i, rfl⟩
    rcases h _ (hm i) _ (hm j) _ (hm l) with h | h | h
    · exact absurd (by omega) hij
    · left; omega
    · right; omega
  · rw [List.map_ofFn] at h
    have e : cls patterns k = List.ofFn fun i : Fin 6 => nth (cls patterns k) i := by
      simp [List.ofFn_succ, cls, nth]
    rw [e] at h
    obtain ⟨σ, hσ⟩ := exists_perm_of_perm h
    simp only [Function.comp_apply] at hσ
    obtain ⟨w, -, hw⟩ := inverse_mod (u % 17) (Nat.mod_lt _ (by norm_num)) hu
    have hn : Near 17 (cls patterns k) (ext (v ∘ σ)) := by
      refine ⟨w, -(w * c), ?_, fun l hl => ?_⟩
      · refine ⟨(u % 17 : ℕ), -((w * (u % 17) / 17 : ℕ) : ℤ), ?_⟩
        have := Nat.div_add_mod (w * (u % 17)) 17
        rw [hw] at this
        have : (17 * (w * (u % 17) / 17 : ℕ) + 1 : ℤ) = w * (u % 17 : ℕ) := by exact_mod_cast this
        push_cast at this ⊢; linarith
      · have h3 := hσ ⟨l, hl⟩
        have h4 := hr (σ ⟨l, hl⟩)
        have h5 : ext (v ∘ σ) l = v (σ ⟨l, hl⟩) := ext_val (v ∘ σ) ⟨l, hl⟩
        rw [h5]
        simp only at h3
        have h6 := Nat.div_add_mod (u * r (σ ⟨l, hl⟩) + c) 17
        rw [h3] at h6
        have h7 := Nat.div_add_mod (w * (u % 17)) 17
        rw [hw] at h7
        have h8 := Nat.div_add_mod u 17
        have h9 := Int.mul_ediv_add_emod (v (σ ⟨l, hl⟩)) 17
        rw [← h4] at h9
        set q₁ := (u * r (σ ⟨l, hl⟩) + c) / 17
        set q₂ := w * (u % 17) / 17
        set q₃ := u / 17
        set x := r (σ ⟨l, hl⟩)
        set y := nth (cls patterns k) l
        set z := u % 17
        zify at h6 h7 h8
        refine ⟨v (σ ⟨l, hl⟩) / 17 - q₂ * x - w * q₃ * x + w * q₁, ?_⟩
        push_cast
        linear_combination (-1 : ℤ) * h9 - (w : ℤ) * h6 + (x : ℤ) * h7 + (w * x : ℤ) * h8
    have hpar : ∃ i < 6, ∃ j < 6, (ext (v ∘ σ) i - ext (v ∘ σ) j) % 2 = 1 := by
      push Not at h2
      obtain ⟨i, j, hij⟩ := h2
      refine ⟨σ.symm i, (σ.symm i).2, σ.symm j, (σ.symm j).2, ?_⟩
      rw [ext_val, ext_val, Function.comp_apply, Function.comp_apply, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply]
      omega
    rcases kill_all k hk _ (ext_inj (hv.comp σ.injective)) hpar hn with h | ⟨P, hP, a, b, h⟩
    · exact Or.inl ((gathers_of_ext h).reindex σ)
    · refine Or.inr ⟨P, hP, σ, a, b, fun i => ?_⟩
      have := h i i.2
      rwa [ext_val] at this

/-- **Classification of six integer speeds.** Six runners with different speeds can always be
gathered within `9 / 34` of one point, unless the speeds are an affine image of one of the sets
`012345`, `012456`, `012346`, `012347`. -/
theorem classify {v : Fin 6 → ℤ} (hv : Function.Injective v) :
    Gathers v (9 / 34) ∨ Exceptional v := by
  obtain ⟨s, m, u, hs, hu, hp⟩ := exists_primitive ⟨1, hv.ne (by decide)⟩
  have hu' : Function.Injective u := fun i j h => hv (by rw [hu, hu, h])
  have hp' : ∀ q : ℤ, 1 < q → ¬∀ i j, q ∣ u i - u j := fun q hq h => by
    have := hp q h; rw [Int.isUnit_iff] at this; omega
  rcases classify_primitive hu' (hp' 2 (by norm_num)) (hp' 17 (by norm_num)) with
    h | ⟨P, hP, σ, a, b, h⟩
  · exact Or.inl (h.scale hs hu)
  · exact Or.inr ⟨P, hP, σ, m + s * a, s * b, fun i => by rw [hu, h]; ring⟩

end Paper2
