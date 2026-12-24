module

public import Paper1FourierCertificates.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Lemma 5.8: few short completions

The manuscript chooses pivot columns of a matrix whose rows span a set `𝒲` of integer vectors. Here
the coordinates are chosen one at a time: as long as some `w ∈ 𝒲` vanishes on the coordinates chosen
so far, add a coordinate at which `w` does not vanish. The vectors found on the way are linearly
independent. The same construction gives Corollary 1.4 (ii). -/

@[expose] public section
noncomputable section

namespace Paper1

open Finset

variable {m : ℕ}

/-- If no set of fewer than `N` coordinates meets the support of every element of the set `𝒲` of
nonzero vectors, then `𝒲` contains `N` linearly independent vectors. -/
theorem exists_independent {𝒲 : Set (Fin m → ℤ)} (h0 : ∀ w ∈ 𝒲, w ≠ 0) (N : ℕ)
    (h : ∀ K : Finset (Fin m), K.card < N → ∃ w ∈ 𝒲, ∀ i ∈ K, w i = 0) :
    ∃ W : Fin N → Fin m → ℤ, (∀ l, W l ∈ 𝒲) ∧ LinearIndependent ℤ W := by
  suffices key : ∀ N' ≤ N, ∃ (W : Fin N' → Fin m → ℤ) (K : Finset (Fin m)), K.card ≤ N' ∧
      (∀ l, W l ∈ 𝒲) ∧
      ∀ z : Fin N' → ℤ, (∀ i ∈ K, ∑ l, z l * W l i = 0) → ∀ l, z l = 0 by
    obtain ⟨W, K, -, hW, hz⟩ := key N le_rfl
    refine ⟨W, hW, Fintype.linearIndependent_iff.mpr fun z hzero => hz z fun i _ => ?_⟩
    simpa using congrFun hzero i
  intro N'
  induction N' with
  | zero => exact fun _ => ⟨Fin.elim0, ∅, by simp, fun l => l.elim0, fun _ _ l => l.elim0⟩
  | succ N' ih =>
    intro hN
    obtain ⟨W, K, hcard, hW, hz⟩ := ih (by omega)
    obtain ⟨w, hw, hw0⟩ := h K (by omega)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (h0 w hw)
    refine ⟨Fin.cons w W, insert i K, (Finset.card_insert_le _ _).trans (by omega),
      Fin.cases (by simpa using hw) fun l => by simpa using hW l, fun z hzero => ?_⟩
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at hzero
    have htail : ∀ l : Fin N', z l.succ = 0 := hz (fun l => z l.succ) fun k hk => by
      have := hzero k (Finset.mem_insert_of_mem hk)
      rwa [hw0 k hk, mul_zero, zero_add] at this
    refine Fin.cases ?_ htail
    have := hzero i (Finset.mem_insert_self i K)
    simp only [htail, zero_mul, Finset.sum_const_zero, add_zero] at this
    exact (mul_eq_zero.mp this).resolve_right hi

theorem l1_le_of_suppCard {w : Fin m → ℤ} {D s₀ : ℕ} (hD : ∀ i, (w i).natAbs ≤ D)
    (hs : suppCard w ≤ s₀) : l1 w ≤ s₀ * D := by
  have h : l1 w = ∑ i ∈ univ.filter fun i => w i ≠ 0, (w i).natAbs := by
    rw [l1, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : w i = 0 <;> simp [hi]
  rw [h]
  refine (Finset.sum_le_card_nsmul _ _ D fun i _ => hD i).trans ?_
  rw [smul_eq_mul]
  exact Nat.mul_le_mul_right D hs

/-- **Lemma 5.8.** Suppose that `v` has no nonzero relation of length at most
`s₁ s₂ · 2 D s₀`, and that `2 s₁ s₂ Q + 1 < (s₂ + 1)^{s₁}`. Then for every `u > 0` there is a set `K` of
fewer than `s₁` coordinates such that no `w` with `wᵢ = 0` on `K`, `|wᵢ| ≤ 2D` and `|supp w| ≤ s₀`
satisfies `w · v = q u` for an integer `q` with `0 < |q| ≤ Q`. -/
theorem exists_pivots {v : Fin m → ℤ} {D Q s₀ s₁ s₂ : ℕ}
    (hrel : ∀ w : Fin m → ℤ, w ≠ 0 → ∑ i, w i * v i = 0 → s₁ * s₂ * (s₀ * (2 * D)) < l1 w)
    (hcard : 2 * (s₁ * s₂ * Q) + 1 < (s₂ + 1) ^ s₁) {u : ℤ} (hu : u ≠ 0) :
    ∃ K : Finset (Fin m), K.card < s₁ ∧ ∀ w : Fin m → ℤ, (∀ i ∈ K, w i = 0) →
      (∀ i, (w i).natAbs ≤ 2 * D) → suppCard w ≤ s₀ →
      ∀ q : ℤ, q ≠ 0 → q.natAbs ≤ Q → ∑ i, w i * v i ≠ q * u := by
  by_contra! hno
  let 𝒲 : Set (Fin m → ℤ) := {w | (∀ i, (w i).natAbs ≤ 2 * D) ∧ suppCard w ≤ s₀ ∧
    ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ Q ∧ ∑ i, w i * v i = q * u}
  obtain ⟨W, hW, hind⟩ := exists_independent (𝒲 := 𝒲) (fun w ⟨_, _, q, hq, _, h⟩ h0 => by
      subst h0
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
      exact mul_ne_zero hq hu h.symm) s₁ fun K hK => by
    obtain ⟨w, h1, h2, h3, q, h4, h5, h6⟩ := hno K hK
    exact ⟨w, ⟨h2, h3, q, h4, h5, h6⟩, h1⟩
  choose hWD hWs q hq0 hqQ hWv using hW
  -- Two different tuples `y, y' ∈ {0, …, s₂}^{s₁}` with `∑ y_l q_l = ∑ y'_l q_l`.
  obtain ⟨y, hy, y', hy', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Fintype.piFinset fun _ : Fin s₁ => range (s₂ + 1))
    (t := Icc (-((s₁ * s₂ * Q : ℕ) : ℤ)) (s₁ * s₂ * Q : ℕ))
    (f := fun y => ∑ l, (y l : ℤ) * q l) (by
      rw [Fintype.card_piFinset_const, Finset.card_range, Int.card_Icc]
      have e : ((s₁ * s₂ * Q : ℕ) + 1 - -((s₁ * s₂ * Q : ℕ) : ℤ)).toNat =
          2 * (s₁ * s₂ * Q) + 1 := by omega
      rw [e]; exact hcard) (by
      intro y hy
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hy
      rw [Finset.mem_coe, Finset.mem_Icc, ← abs_le]
      calc |∑ l, (y l : ℤ) * q l| ≤ ∑ l, |(y l : ℤ) * q l| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin s₁, ((s₂ * Q : ℕ) : ℤ) := Finset.sum_le_sum fun l _ => by
            rw [abs_mul, Nat.abs_cast, Int.abs_eq_natAbs]
            exact_mod_cast Nat.mul_le_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp (hy l))) (hqQ l)
        _ = _ := by simp [mul_assoc])
  rw [Fintype.mem_piFinset] at hy hy'
  set z : Fin s₁ → ℤ := fun l => (y l : ℤ) - y' l with hz
  have hzq : ∑ l, z l * q l = 0 := by
    simp only [hz, sub_mul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr heq
  have hzs (l : Fin s₁) : (z l).natAbs ≤ s₂ := by
    have h1 := Finset.mem_range.mp (hy l)
    have h2 := Finset.mem_range.mp (hy' l)
    simp only [hz]; omega
  set w : Fin m → ℤ := ∑ l, z l • W l with hw
  have hw0 : w ≠ 0 := fun h => hne <| by
    have := Fintype.linearIndependent_iff.mp hind z h
    ext l
    have h3 := this l
    simp only [hz] at h3
    omega
  have hwi (i : Fin m) : w i = ∑ l, z l * W l i := by simp [hw]
  have hwv : ∑ i, w i * v i = 0 := by
    have e : ∑ i, w i * v i = (∑ l, z l * q l) * u := by
      simp only [hwi, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc, ← hWv l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    rw [e, hzq, zero_mul]
  refine absurd (hrel w hw0 hwv) (not_lt.mpr ?_)
  calc l1 w ≤ ∑ i, ∑ l, s₂ * (W l i).natAbs := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hwi]
        refine (Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (hzs l)
    _ = ∑ l, s₂ * l1 (W l) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => by rw [l1, Finset.mul_sum]
    _ ≤ ∑ _l : Fin s₁, s₂ * (s₀ * (2 * D)) := Finset.sum_le_sum fun l _ =>
        Nat.mul_le_mul_left _ (l1_le_of_suppCard (hWD l) (hWs l))
    _ = s₁ * s₂ * (s₀ * (2 * D)) := by simp [mul_assoc]

end Paper1
