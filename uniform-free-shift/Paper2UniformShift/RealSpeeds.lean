module

public import Paper2UniformShift.Baseline
public import Paper2UniformShift.Kronecker
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Algebra.Order.Round
import Mathlib.Tactic

/-! # Real speeds and integer speeds (Theorem 1.4 (i))

The speeds `v_i` generate a free abelian group, with a basis `β₁, …, β_d` that is linearly independent
over `ℤ`, so `v = A β` with an integer matrix `A`. The orbit `τ β` is dense in `𝕋ᵈ` by Kronecker's
theorem. If `q` is the nearest integer vector to `N β`, the integer speeds `w = A q` are close to
`N v`, and the orbit of `w` lies in the closure of the orbit of `v`. So `w` does no better than `v`,
for all phases at once. -/

@[expose] public section
noncomputable section

namespace Paper2

open Set Filter Topology

variable {ι : Type*} [Finite ι]

/-! ### Integer speeds in the orbit closure of real speeds -/

/-- Real numbers are integer combinations of finitely many numbers independent over `ℤ`. -/
theorem exists_integral_basis (v : ι → ℝ) : ∃ (d : ℕ) (β : Fin d → ℝ) (A : ι → Fin d → ℤ),
    (∀ n : Fin d → ℤ, ∑ j, n j * β j = 0 → n = 0) ∧ ∀ i, v i = ∑ j, A i j * β j := by
  let M : Submodule ℤ ℝ := Submodule.span ℤ (range v)
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (finite_range v)
  have : Module.Free ℤ M := inferInstance
  let b := Module.finBasis ℤ M
  refine ⟨_, fun j => (b j : ℝ), fun i => b.repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩, ?_, ?_⟩
  · intro n hn
    have h : ∑ j, n j • b j = 0 := by
      apply Subtype.ext
      simpa [zsmul_eq_mul] using hn
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent n h)
  · intro i
    have h := congrArg (Subtype.val) (b.sum_repr ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, zsmul_eq_mul] at h
    exact h.symm

/-- **Approximation by integer speeds.** Let `v` be real speeds and let `P` be an open condition on
speeds, stable under positive scaling, that `v` satisfies. Some integer speeds `w` satisfy `P`, and
every open condition on the positions met by the orbit of `w` is met by the orbit of `v` at a
nonnegative time. -/
theorem exists_int_speeds (v : ι → ℝ) {P : (ι → ℝ) → Prop} (hP : ∀ᶠ u in 𝓝 v, P u)
    (hscale : ∀ (c : ℝ) u, 0 < c → P u → P (c • u)) :
    ∃ w : ι → ℤ, P (fun i => w i) ∧ ∀ (U : Set (ι → Circ)), IsOpen U →
      ∀ t : ℝ, (fun i => ((w i * t : ℝ) : Circ)) ∈ U →
        ∃ τ : ℝ, 0 ≤ τ ∧ (fun i => ((v i * τ : ℝ) : Circ)) ∈ U := by
  obtain ⟨d, β, A, hβ, hv⟩ := exists_integral_basis v
  let q : ℕ → Fin d → ℤ := fun N j => round (N * β j)
  let w : ℕ → ι → ℤ := fun N i => ∑ j, A i j * q N j
  have hq : ∀ j, Tendsto (fun N : ℕ => ((N : ℝ))⁻¹ * q N j) atTop (𝓝 (β j)) := by
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (g := fun N : ℕ => (N : ℝ)⁻¹ * (1 / 2))
      ?_ (by have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (1 / 2)
             rwa [zero_mul] at this)
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have e : (N : ℝ)⁻¹ * q N j - β j = (N : ℝ)⁻¹ * -(N * β j - round (N * β j)) := by
      simp only [q]; field_simp; ring
    rw [e, norm_mul, norm_neg, norm_inv, Real.norm_of_nonneg hN'.le]
    exact mul_le_mul_of_nonneg_left (abs_sub_round _) (inv_nonneg.2 hN'.le)
  have hw : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ • fun i => (w N i : ℝ)) atTop (𝓝 v) := by
    rw [tendsto_pi_nhds]
    intro i
    have h : Tendsto (fun N : ℕ => ∑ j, (A i j : ℝ) * ((N : ℝ)⁻¹ * q N j)) atTop
        (𝓝 (∑ j, A i j * β j)) := tendsto_finsetSum _ fun j _ => (hq j).const_mul _
    rw [← hv i] at h
    refine h.congr fun N => ?_
    simp only [Pi.smul_apply, smul_eq_mul, w]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨N, hN, hN0⟩ := ((hw.eventually hP).and (eventually_gt_atTop 0)).exists
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN0
  refine ⟨w N, ?_, fun U hU t ht => ?_⟩
  · have := hscale N _ hN' hN
    rwa [smul_smul, mul_inv_cancel₀ hN'.ne', one_smul] at this
  -- pull back to the torus of the basis
  let F : UnitAddTorus (Fin d) → ι → Circ := fun x i => ∑ j, A i j • x j
  have hF : Continuous F := by fun_prop
  have key : ∀ (p : Fin d → ℝ) (τ : ℝ), F (orbit p τ)
      = fun i => (((∑ j, A i j * p j) * τ : ℝ) : Circ) := by
    intro p τ
    ext i
    simp only [F, orbit]
    rw [Finset.sum_mul, show ((∑ j, A i j * p j * τ : ℝ) : Circ) = ∑ j, ((A i j * p j * τ : ℝ) : Circ) from
      map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
    congr 1; ring
  obtain ⟨τ, hτ, hmem⟩ := exists_orbit_mem hβ (hU.preimage hF)
    ⟨orbit (fun j => (q N j : ℝ)) t, by
      rw [mem_preimage, key]
      convert ht using 3
      simp only [w]; push_cast; rfl⟩
  refine ⟨τ, hτ, ?_⟩
  rw [mem_preimage, key] at hmem
  convert hmem using 3 with i
  rw [hv i]

/-! ### The full half-line -/

/-- `L(v; α) = sup_{t ≥ 0} min_i ‖v_i t + α_i‖`. -/
def LTime (v : ι → ℝ) (α : ι → Circ) : ℝ :=
  ⨆ t : Ici (0 : ℝ), ⨅ i, ‖((v i * t : ℝ) : Circ) + α i‖

omit [Finite ι] in
theorem bddAbove_LTime (v : ι → ℝ) (α : ι → Circ) :
    BddAbove (range fun t : Ici (0 : ℝ) => ⨅ i, ‖((v i * t : ℝ) : Circ) + α i‖) :=
  ⟨1 / 2, by rintro _ ⟨p, rfl⟩; exact iInf_norm_le_half _⟩

omit [Finite ι] in
theorem LTime_nonneg (v : ι → ℝ) (α : ι → Circ) : 0 ≤ LTime v α :=
  Real.iSup_nonneg fun _ => Real.iInf_nonneg fun _ => norm_nonneg _

theorem continuous_iInf_norm (α : ι → Circ) : Continuous fun x : ι → Circ => ⨅ i, ‖x i + α i‖ := by
  cases nonempty_fintype ι
  cases isEmpty_or_nonempty ι
  · simp only [Real.iInf_of_isEmpty]; exact continuous_const
  have : (fun x : ι → Circ => ⨅ i, ‖x i + α i‖) = fun x =>
      Finset.univ.inf' Finset.univ_nonempty fun i => ‖x i + α i‖ := by
    ext x; rw [Finset.inf'_univ_eq_ciInf]
  rw [this]
  exact Continuous.finset_inf'_apply _ fun i _ => by fun_prop

/-- **Theorem 1.4 (i), strong form.** For all distinct positive real speeds there are distinct
positive integer speeds that do no better, for all phases simultaneously. -/
theorem exists_nat_speeds {v : ι → ℝ} (hpos : ∀ i, 0 < v i) (hv : Function.Injective v) :
    ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ Function.Injective w ∧
      ∀ α : ι → Circ, LTime (fun i => w i) α ≤ LTime v α := by
  let P : (ι → ℝ) → Prop := fun u => (∀ i, 0 < u i) ∧ ∀ i j, i ≠ j → u i ≠ u j
  have hP : ∀ᶠ u in 𝓝 v, P u := by
    refine (eventually_all.2 fun i => ?_).and (eventually_all.2 fun i => eventually_all.2 fun j => ?_)
    · exact (continuous_apply i).continuousAt.eventually (lt_mem_nhds (hpos i))
    · by_cases hij : i = j
      · exact .of_forall fun _ h => absurd hij h
      · filter_upwards [((continuous_apply i).continuousAt (x := v)).eventually_ne
          (y := 0) (hpos i).ne', (((continuous_apply i).sub
          (continuous_apply j)).continuousAt (x := v)).eventually_ne (y := 0)
          (sub_ne_zero.2 fun h => hij (hv h))] with u _ h2 _ h
        exact h2 (sub_eq_zero.2 h)
  obtain ⟨w, ⟨hw0, hw1⟩, hw⟩ := exists_int_speeds v hP fun c u hc hu =>
    ⟨fun i => mul_pos hc (hu.1 i), fun i j hij h => hu.2 i j hij (mul_left_cancel₀ hc.ne' h)⟩
  have hw0' : ∀ i, 0 < w i := fun i => Int.cast_pos.1 (hw0 i)
  have hcast : ∀ i, (((w i).toNat : ℕ) : ℝ) = w i := fun i => by
    have := Int.toNat_of_nonneg (hw0' i).le
    exact_mod_cast this
  refine ⟨fun i => (w i).toNat, fun i => Int.pos_iff_toNat_pos.1 (hw0' i), fun i j h => ?_, fun α => ?_⟩
  · by_contra hij
    refine hw1 i j hij ?_
    have h' : (w i).toNat = (w j).toNat := h
    change (w i : ℝ) = w j
    rw [← hcast i, ← hcast j, h']
  · simp only [hcast]
    have : Nonempty (Ici (0 : ℝ)) := ⟨⟨0, self_mem_Ici⟩⟩
    refine ciSup_le fun t => ?_
    by_contra hc
    push Not at hc
    obtain ⟨τ, hτ, h⟩ := hw {x | LTime v α < ⨅ i, ‖x i + α i‖}
      (isOpen_lt continuous_const (continuous_iInf_norm α)) t hc
    exact absurd (le_ciSup (bddAbove_LTime v α) ⟨τ, hτ⟩) (not_le.2 h)

/-- **Theorem 1.4 (i).** For every phase vector the infimum of `L(v; α)` over distinct positive real
speeds equals its infimum over distinct positive integer speeds. -/
theorem sInf_real_eq_sInf_nat (α : ι → Circ) :
    sInf {x : ℝ | ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ Function.Injective v ∧ x = LTime v α}
      = sInf {x : ℝ | ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ Function.Injective w ∧
          x = LTime (fun i => w i) α} := by
  cases nonempty_fintype ι
  let e := Fintype.equivFin ι
  have hne : {x : ℝ | ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ Function.Injective w ∧
      x = LTime (fun i => w i) α}.Nonempty :=
    ⟨_, fun i => (e i : ℕ) + 1, fun i => Nat.succ_pos _, fun i j h => e.injective
      (Fin.ext (by simpa using h)), rfl⟩
  have hsub : {x : ℝ | ∃ w : ι → ℕ, (∀ i, 0 < w i) ∧ Function.Injective w ∧
      x = LTime (fun i => w i) α} ⊆
      {x : ℝ | ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ Function.Injective v ∧ x = LTime v α} := by
    rintro _ ⟨w, h0, h1, rfl⟩
    exact ⟨fun i => w i, fun i => Nat.cast_pos.2 (h0 i), Nat.cast_injective.comp h1, rfl⟩
  refine le_antisymm (csInf_le_csInf ⟨0, ?_⟩ hne hsub) (le_csInf (hne.mono hsub) ?_)
  · rintro _ ⟨v, -, -, rfl⟩; exact LTime_nonneg v α
  · rintro _ ⟨v, h0, h1, rfl⟩
    obtain ⟨w, hw0, hw1, hw⟩ := exists_nat_speeds h0 h1
    refine le_trans (csInf_le ⟨0, ?_⟩ ?_) (hw α)
    · rintro _ ⟨v, -, -, rfl⟩; exact LTime_nonneg _ α
    · exact ⟨w, hw0, hw1, rfl⟩

/-! ### Real speeds in the free-shift problem -/

/-- **Real speeds, free shift.** For distinct real speeds and real time the free-shift separation is
at least that of a set of integers of the same size. -/
theorem exists_Gamma_le_real {v : ι → ℝ} (hv : Function.Injective v) :
    ∃ W : Finset ℤ, W.card = Nat.card ι ∧
      Gamma W ≤ freeSep fun (i : ι) (t : ℝ) => ((v i * t : ℝ) : Circ) := by
  classical
  cases nonempty_fintype ι
  let P : (ι → ℝ) → Prop := fun u => ∀ i j, i ≠ j → u i ≠ u j
  have hP : ∀ᶠ u in 𝓝 v, P u := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i = j
    · exact .of_forall fun _ h => absurd hij h
    · filter_upwards [(((continuous_apply i).sub (continuous_apply j)).continuousAt
        (x := v)).eventually_ne (y := 0) (sub_ne_zero.2 fun h => hij (hv h))] with u h2 _ h
      exact h2 (sub_eq_zero.2 h)
  obtain ⟨w, hw1, hw⟩ := exists_int_speeds v hP fun c u hc hu i j hij h =>
    hu i j hij (mul_left_cancel₀ hc.ne' h)
  have hinj : Function.Injective w := fun i j h => by
    by_contra hij; exact hw1 i j hij (by simp only [h])
  refine ⟨Finset.univ.image w, by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Nat.card_eq_fintype_card], ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Finset.univ_eq_empty, Finset.image_empty]
    simp [Gamma, freeSep]
  let e : ι ≃ Finset.univ.image w := Equiv.ofBijective
    (fun i => ⟨w i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact ⟨i, rfl⟩⟩
  refine le_ciInf fun α => (ciInf_le ⟨0, ?_⟩ (α ∘ e.symm)).trans (ciSup_le fun ⟨s, t⟩ => ?_)
  · rintro _ ⟨β, rfl⟩
    exact Real.iSup_nonneg fun p => Real.iInf_nonneg fun i => norm_nonneg _
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  by_contra hc
  push Not at hc
  set S := ⨆ p : Circ × ℝ, ⨅ i, ‖p.1 + α i + ((v i * p.2 : ℝ) : Circ)‖ with hS
  have h1 : S < ⨅ i, ‖((w i * t : ℝ) : Circ) + (s + α i)‖ := by
    refine hc.trans_le (le_ciInf fun i => (ciInf_le (bddBelow_norm _) (e i)).trans (le_of_eq ?_))
    rw [Function.comp_apply, Equiv.symm_apply_apply, add_comm]
    congr 2
    change w i • ((t : ℝ) : Circ) = _
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]
  obtain ⟨τ, -, h⟩ := hw {x | S < ⨅ i, ‖x i + (s + α i)‖}
    (isOpen_lt continuous_const (continuous_iInf_norm _)) t h1
  refine absurd (le_ciSup (bddAbove_sep (φ := fun (i : ι) (t : ℝ) => ((v i * t : ℝ) : Circ)) α)
    (s, τ)) (not_le.2 ?_)
  refine lt_of_lt_of_eq h (iInf_congr fun i => ?_)
  rw [add_comm]

/-- An integer family with circle time and with real time is separated equally well. -/
theorem freeSep_real_le_Gamma {k : ℕ} (hk : 1 ≤ k) (W : Finset ℤ) (hW : W.card = k) :
    ∃ v : Fin k → ℝ, Function.Injective v ∧
      (freeSep fun (i : Fin k) (t : ℝ) => ((v i * t : ℝ) : Circ)) ≤ Gamma W := by
  let e : Fin k ≃ W := (W.equivFinOfCardEq hW).symm
  refine ⟨fun i => ((e i).1 : ℝ), fun i j h => e.injective (Subtype.ext (Int.cast_injective h)), ?_⟩
  have : Nonempty W := ⟨e ⟨0, hk⟩⟩
  refine freeSep_le_of_restrict e.symm (fun t : ℝ => (t : Circ)) fun u t => ?_
  change (((e (e.symm u)).1 * t : ℝ) : Circ) = u.1 • ((t : ℝ) : Circ)
  rw [Equiv.apply_symm_apply, ← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- **Real speeds, free shift.** `a_k` is also the infimum of `k Γ` over `k` distinct real speeds and
real time. -/
theorem isGLB_real {k : ℕ} (hk : 1 ≤ k) : IsGLB {x : ℝ | ∃ v : Fin k → ℝ, Function.Injective v ∧
    x = k * freeSep fun (i : Fin k) (t : ℝ) => ((v i * t : ℝ) : Circ)} (aConst k) := by
  constructor
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨W, hW, hle⟩ := exists_Gamma_le_real hv
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hW
    have h := aConst_le W
    rw [hW] at h
    exact h.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  · intro b hb
    have : Nonempty {V : Finset ℤ // V.card = k} :=
      ⟨⟨(Finset.range k).map ⟨Nat.cast, Nat.cast_injective⟩, by simp⟩⟩
    refine le_ciInf fun ⟨V, hV⟩ => ?_
    obtain ⟨v, hv, hle⟩ := freeSep_real_le_Gamma hk V hV
    exact (hb ⟨v, hv, rfl⟩).trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- Distinct real speeds: `k Γ > 1` for `k ≥ 3`. -/
theorem one_lt_card_mul_real [Fintype ι] {v : ι → ℝ} (hv : Function.Injective v)
    (hcard : 3 ≤ Fintype.card ι) :
    1 < Fintype.card ι * freeSep fun (i : ι) (t : ℝ) => ((v i * t : ℝ) : Circ) := by
  obtain ⟨W, hW, hle⟩ := exists_Gamma_le_real hv
  rw [Nat.card_eq_fintype_card] at hW
  rw [← hW] at hcard ⊢
  exact (one_lt_card_mul_Gamma W hcard).trans_le (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

end Paper2
