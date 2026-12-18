module

public import UniformCount.SixExclusion

/-! Supported cyclic selection for integer triples. The induction is
indexed by the number of allowed marks, one less than the target count. -/

public section
namespace UniformCount.Columns

theorem critical_small (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 3) : Critical k := by
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl
  · exact critical_one
  · exact critical_two
  exact critical_three

theorem critical_four : Critical 4 := critical_four_of_three critical_small

theorem critical (k : ℕ) (hk : 1 ≤ k) : Critical k := by
  rcases lt_trichotomy k 4 with h|rfl|h
  · exact critical_small k hk (by omega)
  · exact critical_four
  exact critical_five h

theorem selection {m : ℕ} (hm : 1 ≤ m) : Selection m :=
  selection_of_critical hm fun k hk _ => critical k hk

/-- In particular, both bounded cases hold, including the support requirement. -/
theorem bounded_selection (m : ℕ) : BoundedSelection m := by
  intro E _ _ _ _ w hw _ hmass _ q hq _ _ c A hA h0 _
  exact selection (by omega : 1 ≤ m) E (fun i => i.val) w
    (fun i => (hw i).1.le) hmass q hq c A (by omega) h0

end UniformCount.Columns
