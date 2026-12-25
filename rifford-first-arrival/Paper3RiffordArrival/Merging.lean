module

public import Paper3RiffordArrival.Arrival
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Proposition 5.2: merging

If `v_k ≥ (k (k + 1) / 2) ^ (k - 1) v₁`, then `τ(v) ≤ S_{k-1} + 1 / (k (k + 1))`. By the pigeonhole
principle there are a short time `σ` and integers `w_j ≥ 0`, not all `0`, with `σ v_j ≈ w_j`. For a
suitable `T` the numbers `c_j = v_j - T w_j` satisfy `|c_j| ≥ 1`, and `|c_1| = |c_l| = 1` for some
`l ≠ 1`, so at most `k - 1` different speeds occur among them. A good time `μ` of these speeds, moved
by at most `1 / (k (k + 1))`, is a good time of `v`. The argument is that of Bonfioli.
-/

public section
noncomputable section

namespace Paper3

local notation "dist₁ " x:max => ‖((x : ℝ) : UnitAddCircle)‖

/-- Simultaneous approximation of `n` nonnegative numbers by the pigeonhole principle, with the
quotients `σ` in `[h, Q ^ n h]`. -/
theorem exists_common_period {n Q : ℕ} (hQ : 0 < Q) {h : ℝ} (hh : 0 < h) (y : Fin n → ℝ)
    (hy : ∀ j, 0 ≤ y j) : ∃ (σ : ℝ) (w : Fin n → ℤ), h ≤ σ ∧ σ ≤ Q ^ n * h ∧
      ∀ j, 0 ≤ w j ∧ |σ * y j - w j| < 1 / Q := by
  have hQ0 : (0 : ℝ) < Q := by exact_mod_cast hQ
  -- the cube of side `1 / Q` that contains the point number `i`
  have hcell : ∀ x : ℝ, ⌊Int.fract x * Q⌋₊ < Q := fun x => by
    rw [Nat.floor_lt (mul_nonneg (Int.fract_nonneg x) hQ0.le)]
    nlinarith [Int.fract_lt_one x]
  obtain ⟨i, i', hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (i : Fin (Q ^ n + 1)) (j : Fin n) => (⟨_, hcell (i * h * y j)⟩ : Fin Q)) (by simp)
  wlog hlt : i < i' generalizing i i'
  · exact this i' i hne.symm he.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)
  have hi1 : (i : ℝ) + 1 ≤ i' := by exact_mod_cast hlt
  have hi2 : (i' : ℝ) ≤ Q ^ n := by exact_mod_cast Nat.lt_add_one_iff.mp i'.2
  refine ⟨(i' - i) * h, fun j => ⌊i' * h * y j⌋ - ⌊i * h * y j⌋, by nlinarith, ?_, fun j => ⟨?_, ?_⟩⟩
  · have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    gcongr
    linarith
  · refine sub_nonneg.mpr (Int.floor_le_floor ?_)
    have h1 := hy j
    have h2 : (i : ℝ) ≤ i' := by linarith
    gcongr
  · have h1 : ⌊Int.fract (i * h * y j) * Q⌋₊ = ⌊Int.fract (i' * h * y j) * Q⌋₊ :=
      congrArg Fin.val (congrFun he j)
    have h2 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (i * h * y j)) hQ0.le)
    have h3 := Nat.lt_floor_add_one (Int.fract (i * h * y j) * Q)
    have h4 := Nat.floor_le (mul_nonneg (Int.fract_nonneg (i' * h * y j)) hQ0.le)
    have h5 := Nat.lt_floor_add_one (Int.fract (i' * h * y j) * Q)
    rw [← h1] at h4 h5
    have e : (i' - i) * h * y j - ((⌊i' * h * y j⌋ - ⌊i * h * y j⌋ : ℤ) : ℝ) =
        Int.fract (i' * h * y j) - Int.fract (i * h * y j) := by
      push_cast
      rw [← Int.self_sub_floor, ← Int.self_sub_floor]
      ring
    rw [e, abs_lt, neg_lt, lt_div_iff₀ hQ0, lt_div_iff₀ hQ0]
    constructor <;> linarith

/-- Finitely many numbers `≥ 1`, among them `1`, occur in a vector of speeds with `v₁ = 1`. -/
theorem exists_speeds_of_finset {n : ℕ} [NeZero n] (A : Finset ℝ) (h1 : 1 ∈ A) (hA : ∀ x ∈ A, 1 ≤ x)
    (hn : A.card ≤ n) : ∃ u : Fin n → ℝ, IsSpeeds u ∧ u 0 = 1 ∧ ∀ x ∈ A, ∃ i, u i = x := by
  obtain ⟨B, hfin, hAB, hB, hBn⟩ := (Set.Ici_infinite (1 : ℝ)).exists_superset_ncard_eq
    (show (A : Set ℝ) ⊆ Set.Ici 1 from hA) A.finite_toSet
    (show (A : Set ℝ).ncard ≤ n by rwa [Set.ncard_coe_finset])
  obtain ⟨C, rfl⟩ := hfin.exists_finset_coe
  rw [Set.ncard_coe_finset] at hBn
  have hr : ∀ x ∈ C, ∃ i, C.orderEmbOfFin hBn i = x := fun x hx => by
    rwa [← Set.mem_range, Finset.range_orderEmbOfFin]
  have h0 : C.orderEmbOfFin hBn 0 = 1 := by
    refine le_antisymm ?_ (hB (Finset.orderEmbOfFin_mem C hBn 0))
    obtain ⟨i, hi⟩ := hr 1 (hAB h1)
    rw [← hi]
    exact (C.orderEmbOfFin hBn).monotone (Fin.zero_le i)
  exact ⟨C.orderEmbOfFin hBn, ⟨by rw [h0]; exact one_pos, (C.orderEmbOfFin hBn).strictMono⟩, h0,
    fun x hx => hr x (hAB hx)⟩

/-- The merging step for `n + 1` speeds with `v₁ = 1`: there are `n` speeds `u` such that `v` arrives
at most `1 / ((n + 1) (n + 2))` laps after every good time of `u`. -/
theorem exists_merged {n : ℕ} [NeZero n] {v : Fin (n + 1) → ℝ} (h0 : v 0 = 1) (hv : StrictMono v)
    (hratio : (((n : ℝ) + 1) * (n + 2) / 2) ^ n ≤ v (Fin.last n)) :
    ∃ u : Fin n → ℝ, IsSpeeds u ∧ ∀ μ ∈ arrivals u, ∃ x ∈ arrivals v,
      x ≤ μ + 1 / (((n : ℝ) + 1) * (n + 2)) := by
  have hn : 0 < n := NeZero.pos n
  have hpos : ∀ j, 1 ≤ v j := fun j => h0 ▸ hv.monotone (Fin.zero_le j)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, 2 * Q = (n + 1) * (n + 2) := by
    obtain ⟨c, hc⟩ := Nat.even_mul_succ_self (n + 1)
    exact ⟨c, by rw [two_mul, ← hc]⟩
  have hQ' : 2 * (Q : ℝ) = (n + 1) * (n + 2) := by exact_mod_cast hQ
  have hQ0 : 0 < Q := by
    by_contra! h
    have : 0 < (n + 1) * (n + 2) := by positivity
    omega
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ0
  rw [← hQ', mul_div_cancel_left₀ _ two_ne_zero] at hratio
  rw [← hQ']
  -- a common approximate period `σ`
  obtain ⟨σ, w', hσ1, hσ2, hw'⟩ := exists_common_period hQ0
    (show 0 < 1 / (Q : ℝ) ^ (n + 1) by positivity) (fun j : Fin n => v j.succ)
    fun j => by linarith [hpos j.succ]
  have hσ0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ1
  have hσQ : σ ≤ 1 / Q := hσ2.trans_eq (by rw [pow_succ]; field_simp)
  obtain ⟨w, hw⟩ : ∃ w : Fin (n + 1) → ℤ, w = Fin.cons 0 w' := ⟨_, rfl⟩
  have hw0 : w 0 = 0 := by rw [hw, Fin.cons_zero]
  have hwn : ∀ j, 0 ≤ w j := by
    intro j
    refine Fin.cases hw0.ge (fun j => ?_) j
    rw [hw, Fin.cons_succ]
    exact (hw' j).1
  have hwσ : ∀ j, |w j - σ * v j| ≤ 1 / Q := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [hw0, h0, Int.cast_zero, zero_sub, abs_neg, mul_one, abs_of_pos hσ0]
      exact hσQ
    · rw [hw, Fin.cons_succ, abs_sub_comm]
      exact (hw' j).2.le
  -- the fastest runner makes a full turn
  have hwlast : 0 < w (Fin.last n) := by
    obtain ⟨j, hj⟩ : ∃ j : Fin n, Fin.last n = j.succ :=
      ⟨⟨n - 1, by omega⟩, by simp only [Fin.ext_iff, Fin.val_last, Fin.val_succ]; omega⟩
    have h1 := (abs_lt.mp (hw' j).2).2
    have h2 : 1 / (Q : ℝ) ≤ σ * v j.succ := by
      rw [← hj]
      calc 1 / (Q : ℝ) = 1 / (Q : ℝ) ^ (n + 1) * Q ^ n := by rw [pow_succ]; field_simp
        _ ≤ _ := by gcongr
    rw [hj, hw, Fin.cons_succ]
    have : (0 : ℝ) < w' j := by linarith
    exact_mod_cast this
  -- the merged speeds `|c_j|`
  obtain ⟨l, hl, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun j => 0 < w j)
    (fun j => (v j + 1) / w j) ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwlast⟩⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (v l + 1) / w l := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 1) → ℝ, c = fun j => v j - T * w j := ⟨_, rfl⟩
  have hl' : 0 < w l := (Finset.mem_filter.mp hl).2
  have hl0 : l ≠ 0 := by
    rintro rfl
    exact absurd hw0 hl'.ne'
  have hc0 : c 0 = 1 := by simp only [hc, hw0, h0, Int.cast_zero, mul_zero, sub_zero]
  have hcl : c l = -1 := by
    have : (0 : ℝ) < w l := by exact_mod_cast hl'
    simp only [hc, hT]
    field_simp
    ring
  have hc1 : ∀ j, 1 ≤ |c j| := by
    intro j
    rcases (hwn j).lt_or_eq with h | h
    · have h1 : (v j + 1) / w j ≤ T := hT ▸ hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have h2 : (0 : ℝ) < w j := by exact_mod_cast h
      rw [div_le_iff₀ h2] at h1
      refine le_abs.mpr (Or.inr ?_)
      simp only [hc]
      linarith
    · refine le_abs.mpr (Or.inl ?_)
      simp only [hc, ← h, Int.cast_zero, mul_zero, sub_zero]
      exact hpos j
  -- they are at most `n` different numbers
  have hcard : (Finset.univ.image fun j => |c j|).card ≤ n := by
    have h1 : (Finset.univ.image fun j => |c j|) ⊆ (Finset.univ.erase l).image fun j => |c j| := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx
      by_cases hj : j = l
      · refine Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨hl0.symm, Finset.mem_univ _⟩, ?_⟩
        rw [hj, hc0, hcl, abs_neg]
      · exact Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩, rfl⟩
    refine (Finset.card_le_card h1).trans (Finset.card_image_le.trans ?_)
    rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel]
  obtain ⟨u, hu, hu0, huc⟩ := exists_speeds_of_finset _
    (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by rw [hc0, abs_one]⟩)
    (fun x hx => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hx; exact hc1 j) hcard
  refine ⟨u, hu, ?_⟩
  -- transfer of a good time
  rintro _ ⟨μ, hμ, rfl⟩
  have hμ1 := le_of_mem_arrivals hu.1 ⟨μ, hμ, rfl⟩
  obtain ⟨-, hclear⟩ := hμ
  rw [hu0, one_mul] at hμ1 ⊢
  have hcμ : ∀ j, 1 / ((n : ℝ) + 1) ≤ dist₁ (μ * c j) := by
    intro j
    obtain ⟨i, hi⟩ := huc |c j| (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
    have h1 := hclear i
    rw [hi] at h1
    rcases abs_choice (c j) with h2 | h2
    · rwa [h2, mul_comm] at h1
    · rwa [h2, neg_mul, AddCircle.coe_neg, norm_neg, mul_comm] at h1
  obtain ⟨N, hN⟩ : ∃ N, N = round (μ * T) := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = μ * T - N := ⟨_, rfl⟩
  have hf2 : |f| ≤ 1 / 2 := by rw [hf, hN]; exact abs_sub_round _
  have hfσ : |f * σ| ≤ 1 / (2 * Q) := by
    rw [abs_mul, abs_of_pos hσ0]
    calc |f| * σ ≤ 1 / 2 * (1 / Q) := by gcongr
      _ = _ := by field_simp
  have hfσ' := abs_le.mp hfσ
  have hδ : 1 / ((n : ℝ) + 1) - 1 / (2 * Q) = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
    rw [hQ']
    push_cast
    field_simp
    ring
  have hδ0 : 0 < 1 / (((n + 1 : ℕ) : ℝ) + 1) := by positivity
  refine ⟨v 0 * (μ - f * σ), ⟨μ - f * σ, ⟨by linarith, fun j => ?_⟩, rfl⟩, by rw [h0]; linarith⟩
  have e : v j * (μ - f * σ) = μ * c j + f * (w j - σ * v j) + ((N * w j : ℤ) : ℝ) := by
    simp only [hc]
    push_cast
    linear_combination (-(w j : ℝ)) * hf
  have h2 : dist₁ (f * (w j - σ * v j)) ≤ 1 / (2 * Q) := by
    refine (norm_le_abs_sub _ 0).trans ?_
    rw [Int.cast_zero, sub_zero]
    calc |f * (w j - σ * v j)| ≤ 1 / 2 * (1 / Q) := by
          rw [abs_mul]
          have := hwσ j
          gcongr
      _ = _ := by field_simp
  rw [e, AddCircle.coe_add, coe_intCast_eq_zero, add_zero, AddCircle.coe_add, ← hδ]
  have h3 := norm_sub_le_norm_add ((μ * c j : ℝ) : UnitAddCircle)
    ((f * (w j - σ * v j) : ℝ) : UnitAddCircle)
  linarith [hcμ j]

/-- Proposition 5.2 for `n + 1` speeds. -/
theorem tau_le_of_ratio {n : ℕ} [NeZero n] {v : Fin (n + 1) → ℝ} (hv : IsSpeeds v)
    (hratio : (((n : ℝ) + 1) * (n + 2) / 2) ^ n * v 0 ≤ v (Fin.last n)) :
    tau v ≤ S n + ((1 / (((n : ℝ) + 1) * (n + 2)) : ℝ) : EReal) := by
  have hv0 := hv.1
  -- normalize `v₁ = 1`
  have hinv : 0 < (v 0)⁻¹ := inv_pos.mpr hv0
  obtain ⟨u, hu, hmerge⟩ := exists_merged (v := fun i => (v 0)⁻¹ * v i) (inv_mul_cancel₀ hv0.ne')
    (fun i j hij => mul_lt_mul_of_pos_left (hv.2 hij) hinv)
    (by rwa [inv_mul_eq_div, le_div_iff₀ hv0])
  rw [arrivals_const_mul hinv] at hmerge
  refine le_trans ?_ (add_le_add_left (tau_le_S hu) _)
  rcases (arrivals u).eq_empty_or_nonempty with he | hne
  · have : tau u = ⊤ := by simp [tau, he]
    rw [this, EReal.top_add_coe]
    exact le_top
  · obtain ⟨x, hx, hxle⟩ := hmerge _ (isLeast_arrivals hu.1 hne).1
    rw [tau_eq_sInf hu.1 hne, ← EReal.coe_add]
    exact (iInf₂_le x hx).trans (EReal.coe_le_coe_iff.mpr hxle)

/-- **Proposition 5.2 (merging).** If `k ≥ 2` and `v_k ≥ (k (k + 1) / 2) ^ (k - 1) v₁`, then
`τ(v) ≤ S_{k-1} + 1 / (k (k + 1))`. The instance `NeZero (k - 1)` says that `k ≥ 2`. If
`S_{k-1} = ∞`, the statement is trivial. -/
theorem merging {k : ℕ} [NeZero k] [NeZero (k - 1)] {v : Fin k → ℝ} (hv : IsSpeeds v)
    (hratio : ((k : ℝ) * (k + 1) / 2) ^ (k - 1) * v 0 ≤ v ⟨k - 1, by have := NeZero.pos k; omega⟩) :
    tau v ≤ S (k - 1) + ((1 / ((k : ℝ) * (k + 1)) : ℝ) : EReal) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne k)
  have e : (((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) + 1)) = (n + 1) * (n + 2) := by push_cast; ring
  rw [e] at hratio ⊢
  have : NeZero n := ‹NeZero (n + 1 - 1)›
  exact tau_le_of_ratio (n := n) hv hratio

end Paper3
