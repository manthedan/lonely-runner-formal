module
import Challenge
import Mathlib.Tactic
import Mathlib.Analysis.Normed.Order.Lattice

/-! Audit of the definitions and statements. This file imports only the
challenge and Mathlib. -/

namespace Audit
open UniformFreeShift

/-! ### The norm and the order of min and max -/

-- The norm is the distance to the nearest integer.
example (x : ℝ) : ‖(x : Circ)‖ = |x - round x| := UnitAddCircle.norm_eq

/-- For finitely many runners and compact time, `freeSep φ` is the minimum over
the phases of the maximum over shift and time of the least distance. Some
phases `α` attain the minimum. For them every `(s, t)` has a runner within
`freeSep φ`, and some `(s, t)` has all runners at least that far, one of them
exactly. All other phases do at least as well. -/
theorem freeSep_attained {ι T : Type*} [Fintype ι] [Nonempty ι] [TopologicalSpace T]
    [CompactSpace T] [Nonempty T] (φ : ι → T → Circ) (hφ : ∀ i, Continuous (φ i)) :
    (∃ α : ι → Circ, (∀ s t, ∃ i, ‖s + α i + φ i t‖ ≤ freeSep φ) ∧
      ∃ s t, (∀ i, freeSep φ ≤ ‖s + α i + φ i t‖) ∧ ∃ i, ‖s + α i + φ i t‖ = freeSep φ) ∧
    ∀ β : ι → Circ, ∃ s t, ∀ i, freeSep φ ≤ ‖s + β i + φ i t‖ := by
  let F : (ι → Circ) → Circ × T → ℝ := fun α p => ⨅ i, ‖p.1 + α i + φ i p.2‖
  have hF : Continuous (Function.uncurry F) := by
    have : Function.uncurry F = fun q =>
        Finset.univ.inf' Finset.univ_nonempty fun i => ‖q.2.1 + q.1 i + φ i q.2.2‖ := by
      ext q; rw [Finset.inf'_univ_eq_ciInf]; rfl
    rw [this]
    refine Continuous.finset_inf'_apply _ fun i _ => ?_
    have := hφ i
    fun_prop
  have hsup : ∀ α, ∃ p, ∀ q, F α q ≤ F α p := fun α => by
    obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hF.comp (Continuous.prodMk_right α)).continuousOn
    exact ⟨p, fun q => hp (Set.mem_univ q)⟩
  have hbdd : ∀ α, BddAbove (Set.range (F α)) := fun α => by
    obtain ⟨p, hp⟩ := hsup α
    exact ⟨F α p, by rintro _ ⟨q, rfl⟩; exact hp q⟩
  have hle : ∀ α p i, F α p ≤ ‖p.1 + α i + φ i p.2‖ := fun α p i =>
    ciInf_le (Set.finite_range _).bddBelow i
  have key : Continuous fun α : ι → Circ => ⨆ p, F α p := by
    have := isCompact_univ.continuous_sSup (f := F) hF
    simpa [sSup_image', iSup, Set.image_univ] using this
  obtain ⟨α, -, hα⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty key.continuousOn
  have hmin : freeSep φ = ⨆ p, F α p :=
    le_antisymm (ciInf_le ⟨⨆ p, F α p, by rintro _ ⟨β, rfl⟩; exact hα (Set.mem_univ β)⟩ α)
      (le_ciInf fun β => hα (Set.mem_univ β))
  constructor
  · refine ⟨α, fun s t => ?_, ?_⟩
    · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => ‖s + α i + φ i t‖)
      exact ⟨i, by rw [hi, hmin]; exact le_ciSup (hbdd α) (s, t)⟩
    · obtain ⟨p, hp⟩ := hsup α
      have e : freeSep φ = F α p :=
        hmin.trans (le_antisymm (ciSup_le hp) (le_ciSup (hbdd α) p))
      obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => ‖p.1 + α i + φ i p.2‖)
      exact ⟨p.1, p.2, fun j => e ▸ hle α p j, i, by rw [e]; exact hi⟩
  · intro β
    obtain ⟨p, hp⟩ := hsup β
    have : freeSep φ ≤ F β p := by
      rw [hmin]; exact (hα (Set.mem_univ β)).trans (ciSup_le hp)
    exact ⟨p.1, p.2, fun i => this.trans (hle β p i)⟩

-- `Γ(V)` for a nonempty set of integers and for a nonempty set of integer vectors.
example (V : Finset ℤ) (hV : V.Nonempty) :
    (∃ α : V → Circ, (∀ s t : Circ, ∃ v : V, ‖s + α v + v.1 • t‖ ≤ Gamma V) ∧
      ∃ s t : Circ, (∀ v : V, Gamma V ≤ ‖s + α v + v.1 • t‖) ∧
        ∃ v : V, ‖s + α v + v.1 • t‖ = Gamma V) ∧
    ∀ β : V → Circ, ∃ s t : Circ, ∀ v : V, Gamma V ≤ ‖s + β v + v.1 • t‖ := by
  have := hV.to_subtype
  exact freeSep_attained (fun (v : V) (t : Circ) => v.1 • t) fun v => by fun_prop
example (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : V.Nonempty) :
    (∃ α : V → Circ, (∀ (s : Circ) (t : Fin r → Circ), ∃ v : V,
        ‖s + α v + ∑ j, v.1 j • t j‖ ≤ GammaRank V) ∧
      ∃ (s : Circ) (t : Fin r → Circ), (∀ v : V, GammaRank V ≤ ‖s + α v + ∑ j, v.1 j • t j‖) ∧
        ∃ v : V, ‖s + α v + ∑ j, v.1 j • t j‖ = GammaRank V) ∧
    ∀ β : V → Circ, ∃ (s : Circ) (t : Fin r → Circ), ∀ v : V,
      GammaRank V ≤ ‖s + β v + ∑ j, v.1 j • t j‖ := by
  have := hV.to_subtype
  exact freeSep_attained (fun (v : V) (t : Fin r → Circ) => ∑ j, v.1 j • t j)
    fun v => by fun_prop

/-! ### The constants `a_k` -/

theorem Gamma_nonneg (V : Finset ℤ) : 0 ≤ Gamma V :=
  Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iInf_nonneg fun _ => norm_nonneg _

-- `a_k` is the greatest lower bound of a nonempty set of values, not a default value.
example (k : ℕ) : IsGLB {x : ℝ | ∃ V : Finset ℤ, V.card = k ∧ x = k * Gamma V} (aConst k) := by
  have : Nonempty {V : Finset ℤ // V.card = k} := ⟨⟨(Finset.range k).map Nat.castEmbedding, by simp⟩⟩
  have h : BddBelow (Set.range fun V : {V : Finset ℤ // V.card = k} => (k : ℝ) * Gamma V.1) :=
    ⟨0, by rintro _ ⟨V, rfl⟩; exact mul_nonneg k.cast_nonneg (Gamma_nonneg _)⟩
  have e : {x : ℝ | ∃ V : Finset ℤ, V.card = k ∧ x = k * Gamma V} =
      Set.range fun V : {V : Finset ℤ // V.card = k} => (k : ℝ) * Gamma V.1 := by
    ext x
    exact ⟨fun ⟨V, h, e⟩ => ⟨⟨V, h⟩, e.symm⟩, fun ⟨V, e⟩ => ⟨V.1, V.2, e.symm⟩⟩
  rw [e]
  exact isGLB_ciInf h

-- Theorem 1.2 (i) in the printed form.
example (r : ℕ) (V : Finset (Fin r → ℤ)) (hV : V.Nonempty) :
    aConst V.card ≤ V.card * GammaRank V :=
  (isGLB_rank V.card hV.card_pos).1 ⟨r, V, rfl, rfl⟩

-- The margin of Theorem 1.1.
example : 1 / 2 * (10 : ℝ) ^ (-600 : ℤ) = 1 / (2 * 10 ^ 600) := by
  rw [zpow_neg, one_div_mul_eq_div, div_eq_mul_inv, one_div, mul_inv, mul_comm]
  norm_cast

-- The strict bound for a given `k` also follows from the uniform one.
example (k : ℕ) (hk : 3 ≤ k) : 1 < aConst k :=
  lt_of_lt_of_le (lt_add_of_pos_right 1 (by positivity)) (uniform_separation k hk)

-- For six positive integer speeds Theorem 1.2 (ii) and `a_6 = 48/35` give `8/35 - D/(4m)`.
example (V : Finset ℤ) (h6 : V.card = 6) (hV : V.Nonempty) (hpos : ∀ v ∈ V, 0 < v)
    (α : V → Circ) :
    8 / 35 - ((V.max' hV : ℝ) - V.min' hV) / (4 * (((V.min' hV : ℝ) + V.max' hV) / 2)) ≤
      ⨆ t : Circ, ⨅ v : V, ‖α v + v.1 • t‖ := by
  have h := shifted_lower_bound V hV hpos α
  rw [h6, aConst_six_eq.1, mul_div_assoc] at h
  push_cast at h
  linarith

/-! ### Grids, progressions and copies -/

example (n : ℕ) (u : Fin 2 → ℤ) :
    u ∈ grid n ↔ (u 0 = 0 ∨ u 0 = 1) ∧ 0 ≤ u 1 ∧ u 1 < n := by
  simp [grid, Fintype.mem_piFinset, Fin.forall_fin_two]
example : (grid 2).card = 4 := by decide
example : (grid 3).card = 6 := by decide

-- Equality in the grid bound at `n = 2`.
example : 2 * ((2 : ℕ) : ℝ) * GammaRank (grid 2) = 1 + ((2 : ℕ) : ℝ) / (4 * (((2 : ℕ) : ℝ) - 1)) := by
  have := grid_lower.2
  push_cast
  linarith

-- On sets of integers, being a progression is being a copy of `012345`.
example (V : Finset ℤ) : IsSixAP (V : Set ℤ) ↔ IsCopy {0, 1, 2, 3, 4, 5} V := by
  have e (a d : ℤ) : ((({0, 1, 2, 3, 4, 5} : Finset ℤ).image fun x => a + d * x : Finset ℤ) :
      Set ℤ) = {a, a + d, a + 2 • d, a + 3 • d, a + 4 • d, a + 5 • d} := by
    simp [mul_comm]
  constructor
  · rintro ⟨a, d, hd, h⟩
    exact ⟨a, d, hd, Finset.coe_injective (by rw [h, e])⟩
  · rintro ⟨a, d, hd, h⟩
    exact ⟨a, d, hd, by rw [h, e]⟩

-- The boundary set is not on the list.
example : ¬ (IsCopy {0, 1, 2, 3, 4, 5} {0, 1, 2, 5, 6, 7} ∨
    IsCopy {0, 1, 2, 4, 5, 6} {0, 1, 2, 5, 6, 7} ∨ IsCopy {0, 1, 2, 3, 4, 6} {0, 1, 2, 5, 6, 7} ∨
    IsCopy {0, 1, 2, 3, 4, 7} {0, 1, 2, 5, 6, 7}) := by
  rw [← six_lt_iff _ (by decide)]
  exact not_lt.2 six_values.2.2.2.2.1.ge

/-! ### The time domain -/

/-- On the unit window the supremum is a maximum. -/
theorem L1_attained {k : ℕ} (hk : 1 ≤ k) (v : Fin k → ℝ) (α : Fin k → Circ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ (∀ i, L1 v α ≤ ‖((v i * t : ℝ) : Circ) + α i‖) ∧
      ∀ u : ℝ, 0 ≤ u → u ≤ 1 → ∃ i, ‖((v i * u : ℝ) : Circ) + α i‖ ≤ L1 v α := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let F : Set.Icc (0 : ℝ) 1 → ℝ := fun t => ⨅ i, ‖((v i * t : ℝ) : Circ) + α i‖
  have hF : Continuous F := by
    have : F = fun t : Set.Icc (0 : ℝ) 1 => Finset.univ.inf' Finset.univ_nonempty fun i =>
        ‖((v i * t : ℝ) : Circ) + α i‖ := by
      ext t; rw [Finset.inf'_univ_eq_ciInf]
    rw [this]
    refine Continuous.finset_inf'_apply _ fun i _ => ?_
    exact (((AddCircle.continuous_mk' 1).comp (by fun_prop)).add continuous_const).norm
  obtain ⟨t, -, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.continuousOn
  have hb : BddAbove (Set.range F) := ⟨F t, by rintro _ ⟨u, rfl⟩; exact ht (Set.mem_univ u)⟩
  have e : L1 v α = F t := le_antisymm (ciSup_le fun u => ht (Set.mem_univ u)) (le_ciSup hb t)
  refine ⟨t, t.2.1, t.2.2, fun i => ?_, fun u h0 h1 => ?_⟩
  · rw [e]; exact ciInf_le (Set.finite_range _).bddBelow i
  · obtain ⟨i, hi⟩ := exists_eq_ciInf_of_finite (f := fun i => ‖((v i * u : ℝ) : Circ) + α i‖)
    exact ⟨i, by rw [hi]; exact le_ciSup hb ⟨u, h0, h1⟩⟩

-- Theorem 1.4 (ii) with an explicit time.
example (k : ℕ) (hk : 1 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, 1 ≤ v i) (α : Fin k → Circ) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i, (√2 - 1) / k ≤ ‖((v i * t : ℝ) : Circ) + α i‖ := by
  obtain ⟨t, h0, h1, h, -⟩ := L1_attained hk v α
  refine ⟨t, h0, h1, fun i => le_trans ?_ (h i)⟩
  rw [div_le_iff₀' (by exact_mod_cast hk)]
  exact window_lower_bound k hk v hv α

-- The set in `window_odd_tendsto` is nonempty and bounded below by `√2 - 1`.
example (m : ℕ) : (windowValues (2 * m + 1)).Nonempty ∧
    √2 - 1 ∈ lowerBounds (windowValues (2 * m + 1)) :=
  ⟨⟨_, fun i => (i : ℝ) + 1, 0, fun i j h => by simpa [Fin.ext_iff] using h,
      fun i => by simp, rfl⟩,
    by rintro _ ⟨v, α, -, hv, rfl⟩; exact window_lower_bound _ (by omega) v hv α⟩

/-! ### Lemma 2.2 -/

-- A join: two runners with speeds `0, 1`, at distance `1/4`, followed to the distance `3/4`.
example : IsJoin ![0, 1] 0 (3 / 2) (1 / 4) (0 : Fin 2) 1 := by
  have h : gap ![0, 1] 0 (0 : Fin 2) 1 (1 / 4) = 1 / 4 := by
    simp only [gap, Int.fract_eq_iff]
    refine ⟨by norm_num, by norm_num, 0, by norm_num⟩
  refine ⟨by rw [h]; norm_num, by rw [h]; norm_num, by decide, fun m h0 h1 => ?_⟩
  fin_cases m <;> simp_all

-- When the distance of a pair is followed linearly to `b / k < 1`, it equals `b / k`.
example (k : ℕ) (v : Fin k → ℤ) (hv : Function.Injective v) (α : Fin k → ℝ) (b t : ℝ)
    (hb : 0 ≤ b) (hbk : b < k) (i j : Fin k) (hij : i ≠ j) :
    gap v α i j (t + (b / k - gap v α i j t) / (v j - v i)) = b / k := by
  have hk : (0 : ℝ) < k := hb.trans_lt hbk
  have hd : (v j - v i : ℝ) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hv.ne hij.symm)
  have h := Int.floor_add_fract (α j + v j * t - (α i + v i * t))
  change _ + gap v α i j t = _ at h
  rw [gap, Int.fract_eq_iff]
  refine ⟨div_nonneg hb hk.le, (div_lt_one hk).2 hbk,
    ⌊α j + v j * t - (α i + v i * t)⌋, ?_⟩
  have e : (v j - v i : ℝ) * ((b / k - gap v α i j t) / (v j - v i)) = b / k - gap v α i j t :=
    mul_div_cancel₀ _ hd
  linear_combination e - h
