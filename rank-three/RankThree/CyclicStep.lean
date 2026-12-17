module

public import RankThree.Cocycle
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! A modular bound along all but one edge of a cyclic difference
determines the size of every actual difference. -/

public section
namespace RankThree
open Finset

theorem cyclic_step {p e : ℕ} [Fact p.Prime] {M : ℤ} (hm : 0 ≤ M) (he : 100*M < e)
    (a : ZMod p) (ha : a ≠ 0) (H : ZMod p → ℤ)
    (hH : ∀ t, |H (t+a) - H t| ≤ 4*M) (b r : ZMod p) (c : ZMod e)
    (h : ∀ t : ZMod p, t ≠ r → ∃ z : ℤ, |z| ≤ 4*M ∧
      (z : ZMod e) = ↑(H (t+b) - H t) - c) :
    ∀ t, |H (t+b) - H t| ≤ 32*M := by
  let D (t : ZMod p) := H (t+b) - H t
  have hstep (t : ZMod p) : |D (t+a) - D t| ≤ 8*M := by
    unfold D
    rw [add_right_comm t a b]
    have h₁ := abs_le.mp (hH t)
    have h₂ := abs_le.mp (hH (t+b))
    exact abs_le.mpr (by omega)
  let u := r + a
  obtain ⟨z₀, hz₀, he₀⟩ := h u (by simpa [u] using ha)
  have hmod (t : ZMod p) : ∃ z : ℤ, |z| ≤ 8*M ∧
      (z : ZMod e) = ((D t - D u : ℤ) : ZMod e) := by
    by_cases ht : t = r
    · subst t
      exact ⟨_, by rw [abs_sub_comm]; exact hstep r, rfl⟩
    obtain ⟨z, hz, hz'⟩ := h t ht
    refine ⟨z - z₀, (abs_sub _ _).trans (by omega), ?_⟩
    rw [Int.cast_sub, hz', he₀]
    unfold D
    simp only [Int.cast_sub]
    ring
  have hb (t : ZMod p) : |D t - D u| ≤ 8*M := by
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = u + n • a := by
      refine ⟨((t-u)/a).val, ?_⟩
      rw [nsmul_eq_mul, ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha, add_sub_cancel]
    induction n with
    | zero => simp; omega
    | succ n ih =>
      rw [succ_nsmul, ← add_assoc]
      obtain ⟨z, hz, hez⟩ := hmod (u + n • a + a)
      have h' := hstep (u + n • a)
      have := abs_le.mp ih
      have := abs_le.mp h'
      have heq := small_unique (M := 16*M) (e := e) (by omega) (by omega : |z| ≤ 16*M)
        (abs_le.mpr (by omega)) hez
      exact heq ▸ hz
  -- Extremal values of H give opposite signs for D.
  obtain ⟨v, _, hv⟩ := exists_min_image univ H univ_nonempty
  obtain ⟨w, _, hw⟩ := exists_max_image univ H univ_nonempty
  have hv' : 0 ≤ D v := sub_nonneg.mpr (hv _ (mem_univ (v+b)))
  have hw' : D w ≤ 0 := sub_nonpos.mpr (hw _ (mem_univ (w+b)))
  intro t
  change |D t| ≤ _
  have h₁ := abs_le.mp (hb v)
  have h₂ := abs_le.mp (hb w)
  have h₃ := abs_le.mp (hb t)
  exact abs_le.mpr (by omega)

end RankThree
