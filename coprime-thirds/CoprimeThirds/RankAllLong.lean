module

public import CoprimeThirds.RankTwo
public import CoprimeThirds.RankFour
public import CoprimeThirds.RankSmallOdd

/-! # The signed endpoint bound when each positive part is long
Combine the five small excesses and the general balanced packings.
No ordering or parity assumption on the three row lengths is needed.
-/

@[expose] public section
namespace CoprimeThirds.Rank

variable {p d : ℕ} {f g h : Fin p → ℝ}

/-- Section 3 of the rank argument. Here d is the excess of the
total number of positive entries over p. -/
theorem all_long (hp : 7 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+d)
    (h₁ : d ≤ 2*cut f) (h₂ : d ≤ 2*cut g) (h₃ : d ≤ 2*cut h) :
    score p f + score p g + score p h ≤ p := by
  by_cases hd : 6 ≤ d
  · exact long_rows (by omega) hf hg hh ha he hd h₁ h₂ h₃
  by_cases h0 : d = 0
  · exact sparse_cuts (by omega) hf hg hh (by omega)
  by_cases h2 : d = 2
  · exact two_depths hp hf hg hh ha (by omega) (by omega) (by omega) (by omega)
  by_cases h4 : d = 4
  · exact four_depths hp hf hg hh ha (by omega) (by omega) (by omega) (by omega)
  exact odd_depths (j := d/2) hp hf hg hh ha (by omega) (by omega)
    (by omega) (by omega) (by omega)

end CoprimeThirds.Rank
