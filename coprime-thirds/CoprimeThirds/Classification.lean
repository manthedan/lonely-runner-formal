module

public import CoprimeThirds.CompactUnion
public import CoprimeThirds.EvenEquality
public import CoprimeThirds.NineGap

/-! The six rows and the two stability regimes. -/

@[expose] public section
namespace CoprimeThirds
open Finset Rank Rank.Nine

theorem classification (n : ℕ) [NeZero n] (h : 2 ∣ n ∨ 3 ∣ n) (A : Finset (ZMod n)) :
    Free A ∧ A.card = bound n ↔ Listed A := by
  by_cases h2 : 2 ∣ n
  · exact even_classification h2 _
  have ho : Odd n := by rw [Nat.odd_iff]; omega
  have hd := h.resolve_left h2
  refine ⟨fun ⟨hf,he⟩ => ?_,listed_odd ho hd⟩
  rcases (Nat.le_of_dvd ho.pos hd).eq_or_lt with h3|hn
  · subst n
    simpa [Listed,bound] using he
  by_cases hc : 15 ∣ n ∨ ¬ 9 ∣ n
  · exact union_equality hn ho hd hc hf he
  have h5 : ¬5 ∣ n := by omega
  exact nine_equality ho (by omega) h5 (sorted_six ho h5) hf he

theorem nine_outliers (ε : ℝ) (he : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (n : ℕ) [NeZero n], Odd n → 9 ∣ n → ¬5 ∣ n →
      ∀ A : Finset (ZMod n), Free A → (bound n : ℝ) ≤ #A + ρ * n →
      ∃ T : Finset (ZMod n), Listed T ∧ (#(A \ T) : ℝ) ≤ ε * n := by
  let η := min ε (1/1000)
  have hη : 0 < η := by unfold η; positivity
  have hsmall : η ≤ 1/1000 := min_le_right ..
  obtain ⟨B,hB⟩ := trim_cutoff η hη
  obtain ⟨ρ,hρ,hgap⟩ := bounded_gap (∏ i ∈ Icc 1 (max 3 B), i)
  refine ⟨ρ,hρ,?_⟩
  intro n inst ho h9 h5 A hf ha
  obtain ⟨m,hle,h3,hsq,hd,hp⟩ := cutoff n B h9
  have : NeZero m := ⟨hsq.ne_zero⟩
  have hm := (dvd_mul_left m 3).trans hd
  have ht := hB n m hm hp A hf
  have hr := rigid h3 (ho.of_dvd_nat hm) (fun h => h5 (h.trans hm)) hsq
  obtain ⟨a,b,h₁,h₂,hs,hu⟩ := hgap m hle hr _ (density_unit A hm)
    (valid_six ho h5 hm h3 hsq hf) (near_good h9 h5 ho hm ha)
  obtain ⟨hh,hdiff⟩ := rounding ho hd hm h3 hη hsmall h₁ h₂ hs (fun i => (hu i).le) ht
  obtain ⟨u,hu',hshape⟩ := high_shape ho h5 hd hm h3 hsmall ht hh
  have h2 : ¬2 ∣ n := by have := Nat.odd_iff.mp ho; omega
  have h15 : ¬15 ∣ n := by omega
  refine ⟨nineSet n u,?_,?_⟩
  · rw [Listed,ite_eq_right h2,ite_eq_right h15,ite_eq_left h9]
    exact ⟨_,hu',rfl⟩
  have hc (x : ZMod n) : ((ZMod.castHom hd (ZMod (3*m)) x).val : ZMod 9) = (x.val : ZMod 9) := by
    have h := DFunLike.congr_fun (ZMod.castHom_comp (show 9 ∣ 3*m by omega) hd) x
    simpa only [RingHom.comp_apply,ZMod.castHom_apply,ZMod.cast_eq_val] using h
  have heq : A \ nineSet n u = A.filter fun x => ZMod.castHom hd (ZMod (3*m)) x ∉ high A hd := by
    ext x
    simp only [mem_sdiff,hshape,nineSet,mem_filter,mem_univ,true_and,hc]
  rw [heq]
  exact hdiff.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity))

theorem stability (ε : ℝ) (he : 0 < ε) (K : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], 3 < n → Odd n → 3 ∣ n →
      ∀ A : Finset (ZMod n), ((triples A).card : ℝ) ≤ δ * n^2 → Stable K ε δ A := by
  obtain ⟨r,hr,hu⟩ := union_outliers (ε/5) (by positivity) K
  obtain ⟨s,hs,hv⟩ := nine_outliers (ε/5) (by positivity)
  suffices ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) [NeZero n], 3 < n → Odd n → 3 ∣ n →
      True → ∀ A : Finset (ZMod n), ((triples A).card : ℝ) ≤ δ * n^2 → Stable K ε δ A by
    simpa only [true_implies] using this
  refine sparse_from_outliers (fun _ => True) ε he K ⟨min r s,lt_min hr hs,?_⟩
  intro n inst hn ho hd _ hk A hf ha
  by_cases hc : 15 ∣ n ∨ ¬9 ∣ n
  · exact hu n hn ho hd hc hk A hf (ha.trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)) _))
  exact hv n ho (by omega) (by omega) A hf (ha.trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) _))

end CoprimeThirds
