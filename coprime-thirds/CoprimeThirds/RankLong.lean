module

public import CoprimeThirds.RankPacking

/-! # Packing at large positive excess

For d = 6 and d ≥ 8 the balanced permutations on the final ceiling(d/2)
positive ranks suffice. At d = 7, averaging the three cyclic placements
of each of four depth triples gives the exceptional fractional packing.
-/

@[expose] public section
namespace CoprimeThirds.Rank

variable {p d l : ℕ} {f g h : Fin p → ℝ}

lemma regular_depths (ha : Admissible f g h)
    (hl : l ≤ cut f) (hm : l ≤ cut g) (hn : l ≤ cut h)
    (hs : ∀ t : ℕ, 2*t+2 ≤ 3*l → p+3+t ≤ cut f + cut g + cut h) :
    (∑ i, f (depth hl i)) + (∑ i, g (depth hm i)) + (∑ i, h (depth hn i)) ≤ (l:ℝ) := by
  obtain ⟨s,t,hst⟩ := nearly_balanced l
  have bound (i : Fin l) : f (depth hl i) + g (depth hm (s i)) + h (depth hn (t i)) ≤ 1 :=
    depth_test ha hl hm hn i (s i) (t i) (by have := hs _ (hst i); omega)
  have hf := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    Equiv.sum_comp s (fun i => g (depth hm i)), Equiv.sum_comp t (fun i => h (depth hn i))] at hf
  simpa using hf

private lemma seven {F G H : Fin 4 → ℝ}
    (ha : ∀ i j k : Fin 4, i.val + j.val + k.val ≤ 4 → F i + G j + H k ≤ 1)
    (hf : F 3 ≤ 1) (hg : G 3 ≤ 1) (hh : H 3 ≤ 1) :
    (∑ i, F i) + (∑ i, G i) + (∑ i, H i) ≤ 5 := by
  let S := fun i => F i + G i + H i
  have cyc (i j k : Fin 4) (h : i.val + j.val + k.val ≤ 4) :
      S i + S j + S k ≤ 3 := by
    unfold S
    linarith only [ha i j k h, ha j k i (by omega), ha k i j (by omega)]
  have h₀ := cyc 0 1 3 (by decide)
  have h₁ := cyc 0 2 2 (by decide)
  have h₂ := cyc 1 1 2 (by decide)
  have h₃ := cyc 0 1 2 (by decide)
  unfold S at h₀ h₁ h₂ h₃
  simp only [Fin.sum_univ_four]
  linarith only [h₀,h₁,h₂,h₃,hf,hg,hh]

lemma long_rows (hp : 2 ≤ p) (hf : SignedRow f) (hg : SignedRow g) (hh : SignedRow h)
    (ha : Admissible f g h) (he : cut f + cut g + cut h = p+d)
    (hd : 6 ≤ d) (h₁ : d ≤ 2*cut f) (h₂ : d ≤ 2*cut g) (h₃ : d ≤ 2*cut h) :
    score p f + score p g + score p h ≤ p := by
  let m := (d+1)/2
  have hl : m ≤ cut f := by dsimp [m]; omega
  have hm : m ≤ cut g := by dsimp [m]; omega
  have hn : m ≤ cut h := by dsimp [m]; omega
  have he' : (cut f:ℝ) + cut g + cut h = (p:ℝ) + d := by exact_mod_cast he
  have hb₁ := depth_budget hp hf hl
  have hb₂ := depth_budget hp hg hm
  have hb₃ := depth_budget hp hh hn
  by_cases h7 : d = 7
  · subst d
    have hs := seven (F := fun i => f (depth hl i)) (G := fun i => g (depth hm i))
      (H := fun i => h (depth hn i))
      (fun i j k hij => depth_test ha hl hm hn i j k (by omega))
      (hf.2 _).2 (hg.2 _).2 (hh.2 _).2
    have hm' : (m:ℝ) = 4 := by norm_num [m]
    norm_num at he'
    linarith only [he',hb₁,hb₂,hb₃,hs,hm']
  · have hs := regular_depths ha hl hm hn (by intro t ht; dsimp [m] at ht; omega)
    have hm' : (d:ℝ) ≤ 2 * m := by exact_mod_cast (show d ≤ 2 * m by dsimp [m]; omega)
    linarith only [he',hb₁,hb₂,hb₃,hs,hm']

end CoprimeThirds.Rank
