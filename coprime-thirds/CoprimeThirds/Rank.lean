module

public import CoprimeThirds.RankUnordered
public import CoprimeThirds.RankPermutation
public import CoprimeThirds.RankScore

/-! # Averaging from the endpoint inequality

An estimate for the signed rows at the single parameter p gives the
whole conclusion at each Q in [2,p]. Only the estimate is required at
the endpoint, where equality need not imply constancy.
-/

@[expose] public section
namespace CoprimeThirds.Rank

variable {p : ℕ} {Q : ℝ}

lemma signed_of_unit (hQ : 2 ≤ Q) {f : Fin p → ℝ}
    (hu : UnitRow f) (ha : Antitone f) : SignedRow (L Q ∘ f) :=
  ⟨fun _ _ h => (strict hQ).monotone (ha h),fun i => range_L hQ (hu i)⟩

/-- The strictness conclusion does not require an equality hypothesis
in the endpoint packing estimate. -/
theorem sorted_of_endpoint (h7 : 7 ≤ p) (ho : Odd p) (hQ : 2 ≤ Q) (hle : Q ≤ p)
    (hend : Endpoint p) : Sorted p Q := by
  intro f g h hfu hgu hhu hf hg hh ha
  let F := L Q ∘ f
  let G := L Q ∘ g
  let H := L Q ∘ h
  have hF : SignedRow F := signed_of_unit hQ hfu hf
  have hG : SignedRow G := signed_of_unit hQ hgu hg
  have hH : SignedRow H := signed_of_unit hQ hhu hh
  have h₁ := score_mono hQ hle F
  have h₂ := score_mono hQ hle G
  have h₃ := score_mono hQ hle H
  have hbound := hend F G H hF hG hH ha
  have hp : 0 < p := by omega
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have he : score Q F + score Q G + score Q H =
      p * (L Q (mean f) + L Q (mean g) + L Q (mean h)) := by
    rw [score_mean hp hQ f,score_mean hp hQ g,score_mean hp hQ h,mul_add,mul_add]
  constructor
  · apply le_of_mul_le_mul_left _ hp'
    rw [mul_one,← he]
    exact (add_le_add (add_le_add h₁ h₂) h₃).trans hbound
  · intro hlt ht
    rw [Fintype.card_fin] at hlt
    rw [ht,mul_one] at he
    have hu₁ := score_rigid hQ hlt F (by linarith only [he,hbound,h₂,h₃])
    have hu₂ := score_rigid hQ hlt G (by linarith only [he,hbound,h₁,h₃])
    have hu₃ := score_rigid hQ hlt H (by linarith only [he,hbound,h₁,h₂])
    obtain ⟨hf',hg',hh'⟩ := (ordinary h7 ho hF.1 hG.1 hH.1 ha).2
      (he ▸ add_le_add (add_le_add hu₁ hu₂) hu₃)
    exact ⟨fun i j => (strict hQ).injective (hf' i j),
      fun i j => (strict hQ).injective (hg' i j),fun i j => (strict hQ).injective (hh' i j)⟩

theorem prime_coordinate [NeZero p] (hp : p.Prime) (h7 : 7 ≤ p)
    (hQ : 2 ≤ Q) (hle : Q ≤ p) (hend : Endpoint p)
    (A B C : ZMod p → ℝ) (hA : UnitRow A) (hB : UnitRow B) (hC : UnitRow C)
    (h : ∀ x y, x ≠ 0 ∨ y ≠ 0 → L Q (A x) + L Q (B y) + L Q (C (x+y)) ≤ 1) :
    Conclusion Q A B C :=
  unordered hp hQ (sorted_of_endpoint h7 (hp.odd_of_ne_two (by omega)) hQ hle hend)
    A B C hA hB hC 0 0 h

end CoprimeThirds.Rank
