module

public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
Section 8 uses rectangles whose four coordinates are in millionths. A binary
tree records cuts perpendicular to either axis. Leaves store the original row
number and endpoints, which are checked against the inherited region. The
coverage theorem works on the whole real rectangle, including the cut lines.
-/

namespace LonelyRunner.Gain55

/-- The first four columns of a row, in millionths. -/
structure GainBox where
  jLo : ℕ
  jHi : ℕ
  ellLo : ℕ
  ellHi : ℕ
  deriving DecidableEq

/-- Membership of the unscaled point in the closed rectangle. -/
def GainBox.Contains (b : GainBox) (J ell : ℝ) : Prop :=
  b.jLo / (1000000 : ℝ) ≤ J ∧ J ≤ b.jHi / (1000000 : ℝ) ∧
  b.ellLo / (1000000 : ℝ) ≤ ell ∧ ell ≤ b.ellHi / (1000000 : ℝ)

/-- An explicit subdivision. Row labels are one-based in the supplied data. -/
inductive BoxTree where
  | leaf (row : ℕ) (b : GainBox)
  | cutJ (t : ℕ) (left right : BoxTree)
  | cutEll (t : ℕ) (lower upper : BoxTree)

namespace BoxTree

/-- The mesh checker uses only comparisons of natural numbers. -/
def check : BoxTree → GainBox → Bool
  | .leaf _ b, r => decide (b = r)
  | .cutJ t l h, r =>
    decide (r.jLo < t ∧ t < r.jHi) &&
      l.check {r with jHi := t} && h.check {r with jLo := t}
  | .cutEll t l h, r =>
    decide (r.ellLo < t ∧ t < r.ellHi) &&
      l.check {r with ellHi := t} && h.check {r with ellLo := t}

/-- Traverse rows in subdivision order. The labels retain their input indices. -/
def rows : BoxTree → List (ℕ × GainBox)
  | .leaf i b => [(i, b)]
  | .cutJ _ l h => l.rows ++ h.rows
  | .cutEll _ l h => l.rows ++ h.rows

theorem covers {tree : BoxTree} {r : GainBox} {J ell : ℝ}
    (hc : tree.check r = true) (hp : r.Contains J ell) :
    ∃ i b, (i, b) ∈ tree.rows ∧ b.Contains J ell := by
  induction tree generalizing r with
  | leaf i b =>
    simp only [check, decide_eq_true_eq] at hc
    exact ⟨i, b, by simp [rows], hc.symm ▸ hp⟩
  | cutJ t l h ihl ihh =>
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨hJ, hJ', he, he'⟩ := hp
    rcases le_total J (t / (1000000 : ℝ)) with hlo | hhi
    · obtain ⟨i, b, hm, hb⟩ := ihl hc.1.2 ⟨hJ, hlo, he, he'⟩
      exact ⟨i, b, List.mem_append_left _ hm, hb⟩
    · obtain ⟨i, b, hm, hb⟩ := ihh hc.2 ⟨hhi, hJ', he, he'⟩
      exact ⟨i, b, List.mem_append_right _ hm, hb⟩
  | cutEll t l h ihl ihh =>
    simp only [check, Bool.and_eq_true] at hc
    obtain ⟨hJ, hJ', he, he'⟩ := hp
    rcases le_total ell (t / (1000000 : ℝ)) with hlo | hhi
    · obtain ⟨i, b, hm, hb⟩ := ihl hc.1.2 ⟨hJ, hJ', he, hlo⟩
      exact ⟨i, b, List.mem_append_left _ hm, hb⟩
    · obtain ⟨i, b, hm, hb⟩ := ihh hc.2 ⟨hJ, hJ', hhi, he'⟩
      exact ⟨i, b, List.mem_append_right _ hm, hb⟩

end BoxTree
end LonelyRunner.Gain55
