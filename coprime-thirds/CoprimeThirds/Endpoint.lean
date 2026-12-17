module

public import CoprimeThirds.ShortRows
public import CoprimeThirds.ExceptionalShort
public import CoprimeThirds.RankAllLong

/-!
# Combining the rank packings

Order the three cuts before splitting on the excess above p. The
admissibility condition and target inequality both respect all row
permutations. Only the first two rows of the exceptional short case
require a specified relative order.
-/

@[expose] public section
namespace CoprimeThirds.Rank

variable {p : ℕ} {f g h : Fin p → ℝ}

private lemma ordered (hp : 7 ≤ p)
    (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (hhg : cut h ≤ cut g) (hgf : cut g ≤ cut f) :
    score p f + score p g + score p h ≤ p := by
  by_cases hsmall : cut f + cut g + cut h ≤ p
  · exact sparse_cuts (by omega) hf hg hh hsmall
  let d := cut f + cut g + cut h - p
  have he : cut f + cut g + cut h = p + d := by unfold d; omega
  by_cases hshort : 2 * cut h < d
  · let s := d - cut h
    have hs : cut h < s := by unfold s; omega
    have he' : cut f + cut g = p + s := by unfold s; omega
    by_cases hc : cut h = 0 ∨ 3 ≤ cut h ∨ cut h + 2 ≤ s
    · exact short_rows hp hf hg hh ha he' hs hc
    exact exceptional_short hp hf hg hh ha hgf (by omega) (by omega)
  exact all_long hp hf hg hh ha he (by omega) (by omega) (by omega)

private lemma least_cut (hp : 7 ≤ p)
    (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (h₁ : cut h ≤ cut f) (h₂ : cut h ≤ cut g) :
    score p f + score p g + score p h ≤ p := by
  rcases le_total (cut g) (cut f) with h|h
  · exact ordered hp hf hg hh ha h₂ h
  rw [add_comm (score p f)]
  exact ordered hp hg hf hh ha.swap h₁ h

/-- The inequality holds also at even row lengths. -/
theorem endpoint_all (hp : 7 ≤ p) : Endpoint p := by
  intro f g h hf hg hh ha
  rcases (show cut h ≤ cut f ∧ cut h ≤ cut g ∨ cut f ≤ cut g ∧ cut f ≤ cut h ∨
    cut g ≤ cut h ∧ cut g ≤ cut f by omega) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact least_cut hp hf hg hh ha h₁ h₂
  · linarith only [least_cut hp hg hh hf ha.rotate h₁ h₂]
  · linarith only [least_cut hp hh hf hg ha.rotate.rotate h₁ h₂]

/-- The endpoint estimate in the odd-length formulation of the rank lemma. -/
theorem endpoint (hp : 7 ≤ p) (_ho : Odd p) : Endpoint p := endpoint_all hp

end CoprimeThirds.Rank
