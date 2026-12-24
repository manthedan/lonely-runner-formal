module

public import Paper2UniformShift.Defs
public import Paper2UniformShift.Geometry
public import Paper2UniformShift.Upper
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Tactic

/-! # The baseline `k Γ(V) ≥ 1`, and `k Γ(V) > 1` for `k ≥ 3` -/

@[expose] public section
noncomputable section

namespace Paper2

/-! ### From the covering hypothesis to the free-shift separation -/

section
variable {ι : Type*} [Fintype ι] {v : ι → ℤ}

/-- At least three runners with different speeds leave an arc longer than `2 / k` empty at some
time, for all starting points. -/
theorem lt_freeSep_int (hv : Function.Injective v) (hcard : 3 ≤ Fintype.card ι) :
    1 / (Fintype.card ι : ℝ) < freeSep fun (i : ι) (t : Circ) => v i • t := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine lt_freeSep (fun i => by fun_prop) fun α => ?_
  choose a ha using fun i => QuotientAddGroup.mk_surjective (α i)
  have h := not_covered (α := a) hv hcard
  unfold Covered at h
  push Not at h
  obtain ⟨z, t, h⟩ := h
  refine ⟨((-z : ℝ) : Circ), ((t : ℝ) : Circ), fun i => ?_⟩
  have h1 : ((-z : ℝ) : Circ) + α i + v i • ((t : ℝ) : Circ)
      = -((z - pos v a i t : ℝ) : Circ) := by
    rw [← ha i, ← AddCircle.coe_neg, ← AddCircle.coe_zsmul]
    change ((-z : ℝ) : Circ) + ((a i : ℝ) : Circ) + _ = _
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    congr 1
    rw [pos, zsmul_eq_mul]; ring
  rw [h1, norm_neg]
  exact h i

/-- Two runners with different speeds meet, for all starting points. -/
theorem half_le_freeSep_int (hv : Function.Injective v) (hcard : Fintype.card ι = 2) :
    1 / 2 ≤ freeSep fun (i : ι) (t : Circ) => v i • t := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨p, q, hpq, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hcard)
  refine le_freeSep fun α => ?_
  choose a ha using fun i => QuotientAddGroup.mk_surjective (α i)
  have hd : (v q : ℝ) - v p ≠ 0 := sub_ne_zero.2 (by exact_mod_cast fun h => hpq (hv h).symm)
  set t : ℝ := (a p - a q) / (v q - v p) with ht
  have hmeet : a q + v q * t = a p + v p * t := by
    have : ((v q : ℝ) - v p) * t = a p - a q := mul_div_cancel₀ _ hd
    linarith
  refine ⟨((1 / 2 - (a p + v p * t) : ℝ) : Circ), (t : Circ), fun i => ?_⟩
  have h1 : ((1 / 2 - (a p + v p * t) : ℝ) : Circ) + α i + v i • (t : Circ)
      = ((1 / 2 - (a p + v p * t) + (a i + v i * t) : ℝ) : Circ) := by
    rw [← ha i, ← AddCircle.coe_zsmul]
    change _ + ((a i : ℝ) : Circ) + _ = _
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    congr 1
    rw [zsmul_eq_mul]; ring
  have h2 : a i + v i * t = a p + v p * t := by
    have hi : i ∈ ({p, q} : Finset ι) := huniv ▸ Finset.mem_univ i
    rcases Finset.mem_insert.1 hi with rfl | hi
    · rfl
    · rw [Finset.mem_singleton.1 hi, hmeet]
  rw [h1, h2, sub_add_cancel, norm_eq_min]
  norm_num [Int.fract_eq_self.2]

/-- The baseline for an indexed family of different speeds. -/
theorem one_le_freeSep_int (hv : Function.Injective v) (hcard : 2 ≤ Fintype.card ι) :
    1 ≤ Fintype.card ι * freeSep fun (i : ι) (t : Circ) => v i • t := by
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast (by omega : 0 < Fintype.card ι)
  rcases hcard.eq_or_lt with h | h
  · have h1 := half_le_freeSep_int hv h.symm
    rw [← h]; push_cast; linarith
  · have h1 := lt_freeSep_int hv h
    rw [div_lt_iff₀ hk] at h1; linarith

end

/-! ### The baseline -/

/-- **Proposition 2.3 for a set of speeds.** `k Γ(V) ≥ 1` for every set `V` of `k ≥ 2` integers. -/
theorem one_le_card_mul_Gamma (V : Finset ℤ) (hV : 2 ≤ V.card) : 1 ≤ V.card * Gamma V := by
  have h := one_le_freeSep_int (v := fun v : V => v.1) Subtype.val_injective (by simpa using hV)
  rw [Fintype.card_coe] at h
  exact h

/-- **Strict separation for a set of speeds.** `k Γ(V) > 1` for every set `V` of `k ≥ 3` integers. -/
theorem one_lt_card_mul_Gamma (V : Finset ℤ) (hV : 3 ≤ V.card) : 1 < V.card * Gamma V := by
  have hk : (0 : ℝ) < V.card := by exact_mod_cast (by omega : 0 < V.card)
  have h := lt_freeSep_int (v := fun v : V => v.1) Subtype.val_injective (by simpa using hV)
  rw [Fintype.card_coe, div_lt_iff₀ hk, mul_comm] at h
  exact h

theorem freeSep_le_half {ι T : Type*} [Nonempty T] (φ : ι → T → Circ) : freeSep φ ≤ 1 / 2 :=
  (ciInf_le ⟨0, by
    rintro _ ⟨α, rfl⟩
    exact Real.iSup_nonneg fun p => Real.iInf_nonneg fun i => norm_nonneg _⟩ 0).trans
    (ciSup_le fun _ => iInf_norm_le_half _)

/-- One runner: `Γ({a}) = 1/2`, so the baseline `k Γ(V) ≥ 1` needs `k ≥ 2`. -/
theorem Gamma_singleton (a : ℤ) : Gamma {a} = 1 / 2 := by
  refine le_antisymm (freeSep_le_half _) (le_freeSep fun α => ?_)
  refine ⟨((1 / 2 : ℝ) : Circ) - α ⟨a, by simp⟩, 0, fun ⟨i, hi⟩ => ?_⟩
  obtain rfl := Finset.mem_singleton.1 hi
  rw [smul_zero, add_zero, sub_add_cancel, norm_eq_min]
  norm_num [Int.fract_eq_self.2]

/-- Two runners: `2 Γ(V) = 1`. -/
theorem two_mul_Gamma (V : Finset ℤ) (hV : V.card = 2) : 2 * Gamma V = 1 := by
  have h1 := one_le_card_mul_Gamma V hV.ge
  rw [hV] at h1; push_cast at h1
  have h2 : Gamma V ≤ 1 / 2 := freeSep_le_half _
  linarith

/-! ### The constants `a_k` and higher rank -/

/-- `a_k = inf_{|V| = k} k Γ(V)`, the infimum over the sets of `k` integers. -/
def aConst (k : ℕ) : ℝ := ⨅ V : {V : Finset ℤ // V.card = k}, k * Gamma V.1

theorem Gamma_nonneg (V : Finset ℤ) : 0 ≤ Gamma V :=
  Real.iInf_nonneg fun _ => Real.iSup_nonneg fun _ => Real.iInf_nonneg fun _ => norm_nonneg _

theorem aConst_le (V : Finset ℤ) : aConst V.card ≤ V.card * Gamma V :=
  ciInf_le (f := fun W : {W : Finset ℤ // W.card = V.card} => (V.card : ℝ) * Gamma W.1)
    ⟨0, by rintro _ ⟨W, rfl⟩; exact mul_nonneg (Nat.cast_nonneg _) (Gamma_nonneg _)⟩ ⟨V, rfl⟩

/-- **Proposition 2.3.** `a_k ≥ 1` for every `k ≥ 2`. -/
theorem one_le_aConst {k : ℕ} (hk : 2 ≤ k) : 1 ≤ aConst k := by
  have : Nonempty {V : Finset ℤ // V.card = k} :=
    ⟨⟨(Finset.range k).map ⟨Nat.cast, Nat.cast_injective⟩, by simp⟩⟩
  refine le_ciInf fun ⟨V, hV⟩ => ?_
  have h := one_le_card_mul_Gamma V (hV ▸ hk)
  rwa [hV] at h

theorem aConst_two : aConst 2 = 1 := by
  refine le_antisymm ?_ (one_le_aConst le_rfl)
  have h := aConst_le {0, 1}
  rw [show ({0, 1} : Finset ℤ).card = 2 by decide] at h
  have h2 := two_mul_Gamma {0, 1} (by decide)
  push_cast at h; linarith

/-- Finitely many integer vectors are separated by an integer linear form. -/
theorem exists_form {r : ℕ} (V : Finset (Fin r → ℤ)) :
    ∃ w : Fin r → ℤ, Set.InjOn (fun u : Fin r → ℤ => ∑ j, u j * w j) V := by
  classical
  let P : (Fin r → ℤ) → MvPolynomial (Fin r) ℤ := fun u => ∑ j, MvPolynomial.C (u j) * .X j
  have hP : ∀ u w, MvPolynomial.eval w (P u) = ∑ j, u j * w j := fun u w => by simp [P]
  have hne : ∀ u, u ≠ 0 → P u ≠ 0 := by
    intro u hu h0
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hu
    have := hP u (Pi.single j 1)
    rw [h0, map_zero] at this
    simp [Pi.single_apply] at this
    exact hj this.symm
  have hprod : ∏ e ∈ V.offDiag, P (e.1 - e.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun e he => hne _ (sub_ne_zero.2 (Finset.mem_offDiag.1 he).2.2)
  obtain ⟨w, hw⟩ : ∃ w, MvPolynomial.eval w (∏ e ∈ V.offDiag, P (e.1 - e.2)) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hprod (MvPolynomial.funext fun w => by rw [hc w, map_zero])
  refine ⟨w, fun a ha b hb hab => by_contra fun hne => hw ?_⟩
  rw [map_prod]
  refine Finset.prod_eq_zero (i := (a, b)) (Finset.mem_offDiag.2 ⟨ha, hb, hne⟩) ?_
  rw [hP]
  simp only at hab
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hab, sub_self]

/-- A family that restricts to another one along a map of the time parameters is separated at least
as well. -/
theorem freeSep_le_of_restrict {ι κ T S : Type*} [Nonempty κ] [Nonempty T] {φ : ι → T → Circ}
    {ψ : κ → S → Circ} (e : κ ≃ ι) (θ : T → S) (h : ∀ u t, φ (e u) t = ψ u (θ t)) :
    freeSep φ ≤ freeSep ψ := by
  refine le_ciInf fun α => (ciInf_le ⟨0, ?_⟩ (α ∘ e.symm)).trans (ciSup_le fun p => ?_)
  · rintro _ ⟨β, rfl⟩
    exact Real.iSup_nonneg fun p => Real.iInf_nonneg fun i => norm_nonneg _
  · refine le_trans (le_ciInf fun u => ?_) (le_ciSup (bddAbove_sep α) (p.1, θ p.2))
    refine (ciInf_le (bddBelow_norm _) (e u)).trans (le_of_eq ?_)
    rw [Function.comp_apply, Equiv.symm_apply_apply, h]

/-- Restricting the time of a set of vectors to a generic line gives a set of integers of the same
size. -/
theorem exists_Gamma_le_GammaRank {r : ℕ} (V : Finset (Fin r → ℤ)) :
    ∃ W : Finset ℤ, W.card = V.card ∧ Gamma W ≤ GammaRank V := by
  classical
  obtain ⟨w, hw⟩ := exists_form V
  rcases V.eq_empty_or_nonempty with rfl | hne
  · refine ⟨∅, rfl, le_of_eq ?_⟩
    simp [Gamma, GammaRank, freeSep]
  refine ⟨V.image fun u => ∑ j, u j * w j, Finset.card_image_of_injOn hw, ?_⟩
  have : Nonempty V := hne.to_subtype
  refine freeSep_le_of_restrict (Equiv.ofBijective
    (fun u : V => (⟨∑ j, u.1 j * w j, Finset.mem_image_of_mem _ u.2⟩ :
      V.image fun u => ∑ j, u j * w j)) ⟨fun a b hab => ?_, fun ⟨x, hx⟩ => ?_⟩)
    (fun t j => w j • t) fun u t => ?_
  · exact Subtype.ext (hw a.2 b.2 (congrArg Subtype.val hab))
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨⟨u, hu⟩, rfl⟩
  · change (∑ j, u.1 j * w j) • t = ∑ j, u.1 j • w j • t
    simp only [Finset.sum_smul, mul_smul]

/-- **Theorem 1.2 (i).** `k Γ(V) ≥ a_k` for every set `V` of `k` integer vectors. -/
theorem aConst_le_rank {r : ℕ} (V : Finset (Fin r → ℤ)) :
    aConst V.card ≤ V.card * GammaRank V := by
  obtain ⟨W, hW, hle⟩ := exists_Gamma_le_GammaRank V
  rw [← hW]
  exact (aConst_le W).trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- An integer as a vector of length one. -/
theorem GammaRank_le_Gamma (V : Finset ℤ) (hV : V.Nonempty) :
    ∃ W : Finset (Fin 1 → ℤ), W.card = V.card ∧ GammaRank W ≤ Gamma V := by
  classical
  let f : ℤ → Fin 1 → ℤ := fun x _ => x
  have hf : Function.Injective f := fun x y h => congrFun h 0
  refine ⟨V.image f, Finset.card_image_of_injective V hf, ?_⟩
  have : Nonempty V := hV.to_subtype
  refine freeSep_le_of_restrict (Equiv.ofBijective
    (fun u : V => (⟨f u, Finset.mem_image_of_mem _ u.2⟩ : V.image f))
      ⟨fun a b hab => ?_, fun ⟨x, hx⟩ => ?_⟩) (fun t => t 0) fun u t => ?_
  · exact Subtype.ext (hf (congrArg Subtype.val hab))
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨⟨u, hu⟩, rfl⟩
  · change ∑ j : Fin 1, u.1 • t j = u.1 • t 0
    simp

/-- **Theorem 1.2 (i).** The infimum of `k Γ(V)` over the sets of `k` integer vectors of any length
is `a_k`. -/
theorem isGLB_rank {k : ℕ} (hk : 1 ≤ k) : IsGLB {x : ℝ | ∃ (r : ℕ) (V : Finset (Fin r → ℤ)),
    V.card = k ∧ x = k * GammaRank V} (aConst k) := by
  constructor
  · rintro _ ⟨r, V, rfl, rfl⟩
    exact aConst_le_rank V
  · intro b hb
    have : Nonempty {V : Finset ℤ // V.card = k} :=
      ⟨⟨(Finset.range k).map ⟨Nat.cast, Nat.cast_injective⟩, by simp⟩⟩
    refine le_ciInf fun ⟨V, hV⟩ => ?_
    obtain ⟨W, hW, hle⟩ := GammaRank_le_Gamma V (Finset.card_pos.1 (by omega))
    exact (hb ⟨1, W, hW.trans hV, rfl⟩).trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- The baseline in every rank. -/
theorem one_le_card_mul_GammaRank {r : ℕ} (V : Finset (Fin r → ℤ)) (hV : 2 ≤ V.card) :
    1 ≤ V.card * GammaRank V :=
  (one_le_aConst hV).trans (aConst_le_rank V)

/-- Strict separation in every rank. -/
theorem one_lt_card_mul_GammaRank {r : ℕ} (V : Finset (Fin r → ℤ)) (hV : 3 ≤ V.card) :
    1 < V.card * GammaRank V := by
  obtain ⟨W, hW, hle⟩ := exists_Gamma_le_GammaRank V
  rw [← hW] at hV ⊢
  exact (one_lt_card_mul_Gamma W hV).trans_le (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-! ### Consequences of the explicit witnesses -/

theorem card_grid (n : ℕ) : (grid n).card = 2 * n := by
  simp [grid, Fintype.card_piFinset, Fin.prod_univ_two]

theorem aConst_four_le : aConst 4 ≤ 3 / 2 := by
  have h := aConst_le_rank (grid 2)
  rw [card_grid] at h
  exact h.trans (by have := grid22_upper; push_cast; linarith)

/-- **Theorem 1.3, upper bound**, with the baseline lower bound: `1 ≤ a_6 ≤ 48/35`. -/
theorem aConst_six : 1 ≤ aConst 6 ∧ aConst 6 ≤ 48 / 35 := by
  refine ⟨one_le_aConst (by norm_num), ?_⟩
  have h := aConst_le {0, 1, 2, 3, 4, 5}
  rw [show ({0, 1, 2, 3, 4, 5} : Finset ℤ).card = 6 by decide] at h
  exact h.trans (by have := six_upper; push_cast; linarith)

end Paper2
