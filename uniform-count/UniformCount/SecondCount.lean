module

public import UniformCount.PlaneReduction
public import UniformCount.RowReduction
public import UniformCount.Asymptotic
public import UniformCount.OneMark
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first new count in rank three. The threshold is independent
of the extension and of its kernel order. -/

public section
namespace UniformCount

theorem plane_two : PlaneCase 2 := plane_of_selection le_rfl Columns.selection_two

theorem two_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, CountAt n 2 ε := by
  have ht := finite_powers 2 (fun m hm hl => by
    have : m = 2 := by omega
    subst m; exact projection_of_plane le_rfl plane_two)
  obtain ⟨N,hN⟩ := ht (ε/2) (by positivity)
  have h := lift_powers hε (· = 2)
    ⟨N,fun p k hp hk _ he => he.symm ▸ hN p k hp hk 2 (by decide) le_rfl⟩
  exact h.imp fun _ ht n hn => ht n hn 2 rfl

theorem double_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      4 * (n:ℝ) - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*2)) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod (n*2)) : ℝ) ≤ 4*n - 2 + ε*n := by
  obtain ⟨N,hN⟩ := two_asymptotic (ε/2) (by positivity)
  obtain ⟨M,hM⟩ := surplus_cutoff 3 ε hε
  refine ⟨max N M + 1,fun n hn => ?_⟩
  have hh := davenport_of_count (by omega) (by decide) hε (hM n (by omega)) (hN n (by omega))
  simpa only [Nat.cast_ofNat,show (n:ℝ)*2+2*n = 4*n by ring] using hh

end UniformCount
