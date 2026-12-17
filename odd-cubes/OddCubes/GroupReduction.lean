module

public import OddCubes.FourCycles
public import OddCubes.SymmetricGroup

@[expose] public section

open Equiv Filter Asymptotics

namespace OddCubes

/-- Primitive ordered four-part compositions realized by odd permutations
in proper transitive subgroups. The first three entries determine the fourth.
The cycle partition counts fixed points as parts of size one. -/
noncomputable def exceptional (n : ℕ) : Finset (ℕ × ℕ × ℕ) := by
  classical
  exact (Finset.range n ×ˢ Finset.range n ×ˢ Finset.range n).filter fun (x, y, z) =>
    0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z < n ∧
    Nat.Coprime (Nat.gcd (Nat.gcd x y) z) n ∧
    ∃ σ : Perm (Fin n), σ.partition.parts = {x, y, z, n - x - y - z} ∧ σ.sign = -1 ∧
      ∃ H : Subgroup (Perm (Fin n)), H ≠ ⊤ ∧ MulAction.IsPretransitive H (Fin n) ∧ σ ∈ H

/-- Removing the selected intransitive orbit sizes leaves a symmetric set
whose cubes all come from transitive subgroups. -/
theorem NormalCover.exists_symmetric_cubes_subset {n : ℕ} {C : Finset (Subgroup (Perm (Fin n)))}
    (hC : NormalCover C) (hn : Odd n) :
    ∃ X : Finset ℕ, Symmetric n X ∧ n ≤ 2 * C.card + X.card + 1 ∧
      cubes n X ⊆ exceptional n := by
  obtain ⟨X, hX, hc, hperm⟩ := hC.exists_symmetric
  refine ⟨X, hX, hc, ?_⟩
  rintro ⟨x, y, z⟩ h
  obtain ⟨σ, ht, hs, hi⟩ := exists_four_cycles hn hX h
  simp only [cubes, Finset.mem_filter, Finset.mem_product] at h
  obtain ⟨⟨hx, hy, hz⟩, _, _, _, hxyz, hcop⟩ := h
  simp only [exceptional, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨⟨(hX _ hx).2.1, (hX _ hy).2.1, (hX _ hz).2.1⟩,
    (hX _ hx).1, (hX _ hy).1, (hX _ hz).1, (hX _ hxyz).2.1, hcop, σ, ht, hs, hperm σ hi⟩

/-- The lower bound in Section 7 follows from uniform cube density and a
subcubic count of exceptional compositions. -/
theorem odd_symmetric_lower
    (hdensity : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
        ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
          δ * (n : ℝ)^3 ≤ (cubes n A).card)
    (hsmall : (fun n : ℕ => ((exceptional n).card : ℝ)) =o[atTop] (fun n => (n : ℝ)^3)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Odd n →
      (1 / 6 - ε) * (n : ℝ) ≤ gamma (Perm (Fin n)) := by
  intro ε hε
  obtain ⟨δ, hδ, N, hN⟩ := hdensity ε hε
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (3 : ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / ε), hsmall.def (half_pos hδ)]
    with n hn h3 hlarge hsmalln
  intro hodd
  obtain ⟨C, hC, hmin⟩ := gamma_perm_attained n h3
  obtain ⟨X, hX, hc, hsub⟩ := hC.exists_symmetric_cubes_subset hodd
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsmalln
  have hfew : ((cubes n X).card : ℝ) < δ * (n : ℝ)^3 := by
    calc
      _ ≤ ((exceptional n).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ δ / 2 * (n : ℝ)^3 := hsmalln
      _ < _ := mul_lt_mul_of_pos_right (half_lt_self hδ) (by positivity)
  have hlt : (X.card : ℝ) < (2 / 3 + ε) * (n : ℝ) :=
    lt_of_not_ge fun h => hfew.not_ge (hN n hn hodd X hX h)
  rw [hmin] at hc
  have hc' : (n : ℝ) ≤ 2 * (gamma (Perm (Fin n)) : ℝ) + X.card + 1 := by exact_mod_cast hc
  have herr := (div_le_iff₀ hε).mp hlarge
  linarith only [hc', hlt, herr]

end OddCubes
