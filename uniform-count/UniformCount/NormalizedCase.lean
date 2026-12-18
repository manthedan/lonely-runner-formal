module

public import UniformCount.PlanarTightness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The remaining planar limit. One may prescribe the contraction
denominator to be arbitrarily large compared with the moment bound,
before the original height B is known. -/

@[expose] public section
namespace UniformCount
open Columns

def NormalizedCase (m : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ C : ℝ, 0 < C → ∀ R : ℕ, ∃ L : ℕ, R ≤ L ∧
    ∀ B : ℕ, 2 ≤ B →
    ∃ N : ℕ, ∀ (p k : ℕ), p.Prime → N ≤ p^k →
    let n := p^k
    ∀ (q : ℕ), m ≤ q → q ≠ p → ∀ (G : Type) [AddCommGroup G] [Finite G]
      (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n),
      Function.Injective ι → Function.Surjective π → π.ker = ι.range →
      ∀ (r : ℕ) (a : Fin r → G), (m + 2 + ε) * n < (r : ℝ) →
      (∀ s : Finset (Fin r), s.Nonempty → ∑ i ∈ s, π (a i) = 0 →
        (1 + ε/2) * n < (s.card : ℝ)) →
      ∀ A : Finset (ZMod q), A.card = m-1 → 0 ∉ A →
      (∀ x, (∀ c ∈ A, c + x ∈ A) → x = 0) →
      (∀ c, (∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c) → c ∈ A) →
      (∀ U : Finset (Fin r), (r : ℝ) - U.card ≤ (1 + ε/2) * n →
        ∀ c ∈ A, ∃ s ⊆ U, s.Nonempty ∧ ∑ i ∈ s, a i = ι c) →
      ∀ S : Finset (Fin r), L*(r-S.card) ≤ 2*n →
      ∀ F : ZMod n × ZMod n × ZMod n →+ ZMod n × ZMod n,
        Nat.card F.ker ≤ B*n → PlanarData L B a ι π A S F →
      ∀ (I : Type) [Fintype I] [DecidableEq I] (M : PlanarModel I L a ι π A S F),
        (∑ i, M.mass i * (|((M.v i).1 : ℝ)| + |((M.v i).2 : ℝ)|)) ≤ C → False

theorem planar_of_normalized {m : ℕ} (hm : 2 ≤ m) (h : NormalizedCase m) : PlanarCase m := by
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by unfold η; positivity
  have hmp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  let σ := η/(4*(m+η))
  have hσ : 0 < σ := by unfold σ; positivity
  have hs : σ < 1/2 := (div_lt_iff₀ (by positivity : 0 < 4*(m+η))).mpr (by linarith)
  have hσm : 2*σ*(m+η) ≤ η := by unfold σ; field_simp; linarith
  obtain ⟨D,hD⟩ := subgroup_scale η hη
  obtain ⟨R,hR⟩ := exists_nat_gt (2/σ)
  obtain ⟨T,hT⟩ := exists_nat_gt (4/ε)
  obtain ⟨L,hL,hcase⟩ := h ε hε (8*m/σ) (by positivity) (4+R+T)
  have hεL : 4 ≤ ε*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hε).mp (hT.le.trans (Nat.cast_le.mpr (by omega)))
  have hsL : 2 ≤ σ*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hσ).mp (hR.le.trans (Nat.cast_le.mpr (by omega)))
  refine ⟨L,by omega,hεL,fun B hB => ?_⟩
  obtain ⟨N,hN⟩ := hcase B hB
  refine ⟨N+D^3*B,?_⟩
  intro p k hp hn n q hq hqp G _ _ ι π hi hsur he r a hr hfree A hA h0 hper ha hu S hS F hf hd
  have ht : (m+2+2*η)*n < (S.card:ℝ) := by
    have hsmall : (L:ℝ)*(r-(S.card:ℝ)) ≤ 2*n := by
      have h := Nat.cast_le (α := ℝ) |>.mpr hS
      rw [Nat.cast_mul,Nat.cast_sub (by simpa using S.card_le_univ)] at h
      simpa using h
    have hh : (S.card:ℝ) ≤ r := by exact_mod_cast (show S.card ≤ r by simpa using S.card_le_univ)
    have hle : 4*((r:ℝ)-S.card) ≤ ε*(2*n) := (mul_le_mul_of_nonneg_right hεL (sub_nonneg.mpr hh)).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsmall hε.le)
    unfold η; linarith
  obtain ⟨I,inst,dec,M,e,hw⟩ := planar_width hp (show n = p^k from rfl) hη hD
    (by change N+D^3*B ≤ n at hn; omega) he hf (by omega : 1 ≤ m) (by omega) (by omega)
    h0 (fun T _ hne b hb => ha b ⟨T,hne,hb⟩) ht hσ hs hσm hsL hd
  exact hN p k hp (by omega) q hq hqp G ι π hi hsur he r a hr hfree A hA h0 hper ha hu S hS F hf hd
    I (M.changeBasis e) ((le_div_iff₀ hσ).mpr (by rw [mul_comm]; exact hw))

end UniformCount
