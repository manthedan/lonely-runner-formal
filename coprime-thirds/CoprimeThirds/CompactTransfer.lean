module

public import CoprimeThirds.CompactValid

/-!
# From a gap for free sets to stability for sparse sets

Only the number of outliers of a free set needs to be controlled.
The number of missing points then follows from the lower size bound
and the exact cardinality of a listed example.
-/

@[expose] public section
namespace CoprimeThirds
open Finset

variable {n K : ℕ} [NeZero n] {A : Finset (ZMod n)} {ε δ ρ : ℝ}

lemma Stable.mono (h : Stable K ε ρ A) (hd : δ ≤ ρ) : Stable K ε δ A := by
  refine ⟨h.1,fun hr ha => h.2 hr ?_⟩
  exact ha.trans (add_le_add_right (mul_le_mul_of_nonneg_right hd (by positivity)) _)

omit [NeZero n] in
lemma sparse_distance {S T : Finset (ZMod n)}
    (ht : #T = bound n)
    (hsize : (bound n : ℝ) ≤ #A + δ * n) (hδ : δ ≤ ε/5)
    (hdel : (#(A \ S) : ℝ) ≤ ε/5 * n)
    (hout : (#(S \ T) : ℝ) ≤ ε/5 * n) :
    (#(A \ T) : ℝ) + #(T \ A) ≤ ε * n := by
  have hsub : A \ T ⊆ (A \ S) ∪ (S \ T) := by grind
  have h₁ : (#(A \ T) : ℝ) ≤ (#(A \ S) : ℝ) + #(S \ T) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le ..)
  have h₂ : (#(T \ A) : ℝ) + #A = (bound n : ℝ) + #(A \ T) := by
    have h₁ := card_sdiff_add_card_inter T A
    have h₂ := card_sdiff_add_card_inter A T
    rw [inter_comm] at h₁
    exact_mod_cast (show #(T \ A) + #A = bound n + #(A \ T) by omega)
  have h₃ := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) n)
  linarith only [h₁,h₂,h₃,hsize,hdel,hout]

/-- Transfer any uniform outlier estimate for the free case to sets with
a small number of primitive solutions. -/
theorem sparse_from_outliers (P : ℕ → Prop) (ε : ℝ) (he : 0 < ε) (K : ℕ)
    (hr : ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) [NeZero n], 3 < n → Odd n → 3 ∣ n → P n →
      relevant n K → ∀ S : Finset (ZMod n), Free S → (bound n : ℝ) ≤ #S + ρ * n →
      ∃ T : Finset (ZMod n), Listed T ∧ (#(S \ T) : ℝ) ≤ ε/5 * n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], 3 < n → Odd n → 3 ∣ n → P n →
      ∀ A : Finset (ZMod n), ((triples A).card : ℝ) ≤ δ * n^2 → Stable K ε δ A := by
  obtain ⟨r,hr,hgap⟩ := hr
  let η := min (ε/5) (r/2)
  have hη : 0 < η := by unfold η; positivity
  have hηe : η ≤ ε/5 := min_le_left ..
  have hηr : η ≤ r/2 := min_le_right ..
  obtain ⟨_,d,hd,hrem⟩ := directed_removal η hη
  let δ := min d η
  have hδ : δ ≤ η := min_le_right ..
  refine ⟨δ,lt_min hd hη,?_⟩
  intro n inst hn ho h3 hp A ha
  obtain ⟨S,hs,ht,hdel⟩ := hrem n A (ha.trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)))
  have hsize : (#(A \ S) : ℝ) + #S = #A := by exact_mod_cast card_sdiff_add_card_eq_card hs
  have hmax : (#S : ℝ) ≤ bound n := Nat.cast_le.mpr (Rank.all_upper ho h3 ht.free)
  have hδr := mul_le_mul_of_nonneg_right (show δ + η ≤ r by linarith)
    (Nat.cast_nonneg (α := ℝ) n)
  constructor
  · have hη' := mul_le_mul_of_nonneg_right (show η ≤ ε by linarith)
      (Nat.cast_nonneg (α := ℝ) n)
    linarith only [hdel,hsize,hmax,hη']
  intro hrel hnear
  obtain ⟨T,hl,hout⟩ := hgap n hn ho h3 hp hrel S ht.free
    (by linarith only [hnear,hsize,hdel,hδr])
  exact ⟨T,hl,sparse_distance (S := S) (listed_odd ho h3 hl).2 hnear (hδ.trans hηe)
    (hdel.trans (mul_le_mul_of_nonneg_right hηe (by positivity))) hout⟩

end CoprimeThirds
