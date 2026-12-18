module

public import UniformCount.PlaneProjection
import Mathlib.Tactic.Linarith

/-! The new boundary implies the original projection input. -/

public section
namespace UniformCount

theorem projection_of_row {m : ℕ} (hm : 2 ≤ m) (h : RowCase m) : ProjectionCase m := by
  intro ε hε
  obtain ⟨L,_,hL⟩ := h ε hε
  obtain ⟨B,hB,hrow⟩ := first_projection m L (by omega)
  obtain ⟨N,hN⟩ := hL B hB
  refine ⟨max N B,?_⟩
  intro p k hp hn n q hq hpq G _ _ ι π hi hs he r a hr hfree A hA h0 hperiod ha hu
  have hlen : (m+2)*p^k ≤ r := by
    have h' : (m+2 : ℝ) * ↑(p^k : ℕ) < r := by
      linarith [mul_nonneg hε.le (Nat.cast_nonneg (p^k))]
    exact_mod_cast h'.le
  obtain ⟨S,hS,f,hf,ht⟩ := hrow p k hp (le_of_max_le_right hn) r hlen (π ∘ a)
    (by
      intro t hne hz
      have h' : (↑(p^k : ℕ) : ℝ) < t.card := by
        linarith [hfree t hne hz, mul_nonneg hε.le (Nat.cast_nonneg (p^k))]
      exact_mod_cast h')
    (by
      intro pack
      have := pack.marks he A h0 (fun s _ hne c hc => ha c ⟨s,hne,hc⟩)
      omega)
  exact hN p k hp (le_of_max_le_left hn) q hq hpq G ι π hi hs he r a hr hfree A hA h0
    hperiod ha hu S hS f hf ht

theorem projection_of_plane {m : ℕ} (hm : 2 ≤ m) (h : PlaneCase m) : ProjectionCase m := by
  intro ε hε
  obtain ⟨L,_,hL⟩ := h ε hε
  obtain ⟨B,hB,hrow⟩ := second_projection m L (by omega) ε hε
  obtain ⟨N,hN⟩ := hL B hB
  refine ⟨max N B,?_⟩
  intro p k hp hn n q hq hpq G _ _ ι π hi hs he r a hr hfree A hA h0 hperiod ha hu
  obtain ⟨S,hS,f,g,hfg,ht⟩ := hrow p k hp (le_of_max_le_right hn) r hr (π ∘ a)
    hfree (by
      intro pack
      have := pack.marks he A h0 (fun s _ hne c hc => ha c ⟨s,hne,hc⟩)
      omega)
  exact hN p k hp (le_of_max_le_left hn) q hq hpq G ι π hi hs he r a hr hfree A hA h0
    hperiod ha hu S hS f g hfg ht

theorem row_of_plane {m : ℕ} (hm : 2 ≤ m) (h : PlaneCase m) : RowCase m := by
  intro ε hε
  obtain ⟨N,hN⟩ := projection_of_plane hm h ε hε
  refine ⟨1,le_rfl,fun _ _ => ⟨N,?_⟩⟩
  intro p k hp hn n q hq hpq G _ _ ι π hi hs he r a hr hfree A hA h0 hperiod ha hu
  exact (hN p k hp hn q hq hpq G ι π hi hs he r a hr hfree A hA h0 hperiod ha hu).elim

end UniformCount
