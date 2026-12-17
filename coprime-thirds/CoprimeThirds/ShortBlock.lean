module

public import CoprimeThirds.RankPacking

/-!
# Blocks of reversed rank pairs

Take the last s positive ranks of the first two rows in opposite orders.
The cost X of a pair bounds the second entry of the third row. A cyclic
shift inside a block of j such pairs gives j-1 first entries and one
entry of rank j. The terms from the shift telescope.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank.Short
open Finset

variable {p s a j : ℕ} {f g h : Fin p → ℝ}

/-- Extend a row by zero for ease of indexing. -/
def entry (f : Fin p → ℝ) (k : ℕ) : ℝ := if hk : k < p then f ⟨k,hk⟩ else 0

lemma entry_le (hf : SignedRow f) {i j : ℕ} (hij : i ≤ j) (hj : j < p) :
    entry f j ≤ entry f i := by
  rw [entry,dite_eq_left hj,entry,dite_eq_left (hij.trans_lt hj)]
  exact hf.1 (Fin.le_def.mpr hij)

lemma entry_pos (hf : SignedRow f) {i : ℕ} (hi : i < cut f) : 0 < entry f i := by
  have h := hi.trans_le (cut_le f)
  rw [entry,dite_eq_left h]
  exact (mem_filter.mp ((positive_iff hf.1 ⟨i,h⟩).mpr hi)).2

lemma entry_nonpos (hf : SignedRow f) {i : ℕ} (hi : cut f ≤ i) : entry f i ≤ 0 := by
  unfold entry
  split
  next h =>
    by_contra! h'
    exact hi.not_gt ((positive_iff hf.1 ⟨i,h⟩).mp (mem_filter.mpr ⟨mem_univ _,h'⟩))
  exact le_rfl

def BlockBound (s : ℕ) (h : Fin p → ℝ) (X : ℕ → ℝ) : Prop :=
  (∀ i < s, entry h 1 ≤ X i) ∧
    ∀ a j : ℕ, a+j ≤ s → 1 ≤ j → j < p →
      ((j:ℝ)-1)*entry h 0 + entry h j ≤ ∑ i ∈ range j, X (a+i)

lemma shift {X G : ℕ → ℝ}
    (ht : ∀ i k r : ℕ, i < s → k < s → r < p → i+1 ≤ k+r →
      entry h r + G k - G i ≤ X i)
    (hp : 2 ≤ p) : BlockBound s h X := by
  constructor
  · intro i hi
    simpa using ht i i 1 hi hi (by omega) le_rfl
  · intro a j hsize hj hjp
    obtain _|j := j
    · omega
    have hd : (∑ i ∈ range j, (entry h 0 + (G (a+(i+1)) - G (a+i)))) ≤
        ∑ i ∈ range j, X (a+i) := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [← add_sub_assoc]
      exact ht _ _ _ (by omega) (by omega) (by omega) (by omega)
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,
      sum_range_sub (fun i => G (a+i)),Nat.add_zero] at hd
    have he := ht (a+j) a (j+1) (by omega) (by omega) hjp (by omega)
    rw [sum_range_succ,Nat.cast_succ]
    linarith only [hd,he]

private lemma reverse_depth (hp : 2 ≤ p) (hf : SignedRow f) (hs : s ≤ cut f) :
    score p f + s ≤ cut f + ∑ i ∈ range s, entry f (cut f - 1 - i) := by
  rw [← Fin.sum_univ_eq_sum_range]
  have he (i : Fin s) : entry f (cut f - 1 - i.val) = f (depth hs i) := by
    rw [entry,dite_eq_left (show cut f - 1 - i.val < p from (depth hs i).isLt)]
    rfl
  simp_rw [he]
  exact depth_budget hp hf hs

lemma pair_budget (hp : 2 ≤ p) (hf : SignedRow f) (hg : SignedRow g)
    (ha : Admissible f g h) (he : cut f + cut g = p+s) :
    ∃ X : ℕ → ℝ, BlockBound s h X ∧ score p f + score p g + (∑ i ∈ range s, X i) ≤ p := by
  have hfp := cut_le f
  have hgp := cut_le g
  have hs : s ≤ cut f := by omega
  have hs' : s ≤ cut g := by omega
  let F (i : ℕ) := entry f (cut f - 1 - i)
  let G (i : ℕ) := entry g (cut g - 1 - (s-1-i))
  let X (i : ℕ) := 1 - (F i + G i)
  refine ⟨X,shift (G := G) ?_ hp,?_⟩
  · intro i k r hi hk hr hkr
    have hu : F i + G k + entry h r ≤ 1 := by
      unfold F G entry
      rw [dite_eq_left (by omega),dite_eq_left (by omega),dite_eq_left hr]
      apply ha
      dsimp
      omega
    unfold X
    linarith only [hu]
  · have h₁ : score p f + s ≤ cut f + ∑ i ∈ range s, F i := reverse_depth hp hf hs
    have h₂ : score p g + s ≤ cut g + ∑ i ∈ range s, G i := by
      unfold G
      rw [sum_range_reflect (fun i => entry g (cut g - 1 - i))]
      exact reverse_depth hp hg hs'
    have h₃ : (cut f:ℝ) + cut g = (p:ℝ) + s := by exact_mod_cast he
    unfold X
    rw [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
    linarith only [h₁,h₂,h₃]

variable {X : ℕ → ℝ}

lemma BlockBound.plain (hx : BlockBound s h X) :
    s * entry h 1 ≤ ∑ i ∈ range s, X i := by
  simpa using sum_le_sum (s := range s) (fun i hi => hx.1 i (mem_range.mp hi))

lemma BlockBound.single (hx : BlockBound s h X) (hj : 1 ≤ j) (hjp : j < p) (hjs : j ≤ s) :
    ((j:ℝ)-1)*entry h 0 + entry h j + ((s:ℝ)-j)*entry h 1 ≤ ∑ i ∈ range s, X i := by
  have h₁ := hx.2 0 j (by omega) hj hjp
  simp only [Nat.zero_add] at h₁
  have h₂ : ((s:ℝ)-j)*entry h 1 ≤ ∑ i ∈ range (s-j), X (j+i) := by
    have hu := sum_le_sum (s := range (s-j)) (f := fun _ => entry h 1)
      (g := fun i => X (j+i)) (by intro i hi; apply hx.1; have := mem_range.mp hi; omega)
    simpa [Nat.cast_sub hjs] using hu
  have he := sum_range_add X j (s-j)
  rw [Nat.add_sub_of_le hjs] at he
  rw [he]
  exact add_le_add h₁ h₂

lemma BlockBound.double (hx : BlockBound s h X) (hh : SignedRow h)
    (hj : 1 ≤ j) (hja : j ≤ a) (hap : a < p) (hs : j+a = s) :
    ((s:ℝ)-2)*entry h 0 + 2 * entry h a ≤ ∑ i ∈ range s, X i := by
  have h₁ := hx.2 0 j (by omega) hj (by omega)
  simp only [Nat.zero_add] at h₁
  have h₂ := hx.2 j a hs.le (by omega) hap
  have he := sum_range_add X j a
  rw [hs] at he
  have h₃ := entry_le hh hja hap
  rw [he,← hs,Nat.cast_add]
  linarith only [h₁,h₂,h₃]

end CoprimeThirds.Rank.Short
