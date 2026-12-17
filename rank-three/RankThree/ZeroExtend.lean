module

public import RankThree.BooleanDegree
public import RankThree.Cocycle
import Mathlib.Tactic.Ring

/-! Remove positions with zero vector one by one. Their singleton weights
lift exactly, so each removal replaces the test function by one difference. -/

public section
namespace RankThree
open Finset

theorem zero_extend {p q : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]
    (S : Finset ι) (y : ι → ZMod p × ZMod p) (M : ℤ)
    (hm : 0 ≤ M) (he : 4*M < ((p*q : ℕ) : ℤ))
    (c : ι → ZMod (p*q)) (f : Finset ι → ℤ)
    (hf : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → |f I| ≤ M ∧ (f I : ZMod (p*q)) = ∑ i ∈ I, c i)
    (hn : ∀ T ⊆ S, (∀ i ∈ T, y i ≠ 0) → ∀ (d : ℕ) (F : ℤ → ZMod p), DiffDegree d F →
      d+2*(p-1) < T.card → ∑ I ∈ T.powerset, (if ∑ i ∈ I, y i = 0 then
        (-1 : ZMod p)^I.card * F (f I) else 0) = 0)
    (d : ℕ) (F : ℤ → ZMod p) (hF : DiffDegree d F) (hsize : d+2*(p-1) < S.card) :
    ∑ I ∈ S.powerset, (if ∑ i ∈ I, y i = 0 then
      (-1 : ZMod p)^I.card * F (f I) else 0) = 0 := by
  induction S using Finset.strongInductionOn generalizing d F with
  | _ S ih =>
    by_cases hall : ∀ i ∈ S, y i ≠ 0
    · exact hn S (Subset.refl _) hall d F hF hsize
    push Not at hall
    obtain ⟨i, hi, hzero⟩ := hall
    obtain ⟨hiM, hei⟩ := hf {i} (singleton_subset_iff.mpr hi) (by simpa using hzero)
    rw [sum_singleton] at hei
    let D (x : ℤ) := F x - F (x + f {i})
    have hD : ∑ I ∈ (S.erase i).powerset, (if ∑ j ∈ I, y j = 0 then
        (-1 : ZMod p)^I.card * D (f I) else 0) = 0 := by
      cases d with
      | zero => simp [D, hF _ (f {i})]
      | succ d =>
        have hd : DiffDegree d D := by simpa only [D, neg_sub] using (hF (f {i})).neg
        exact ih (S.erase i) (erase_ssubset hi)
          (fun I hI => hf I (hI.trans (erase_subset i S)))
          (fun T hT => hn T (hT.trans (erase_subset i S))) d D hd
          (by rw [card_erase_of_mem hi]; omega)
    rw [← insert_erase hi, sum_powerset_insert (notMem_erase i S), ← sum_add_distrib]
    refine Eq.trans (sum_congr rfl ?_) hD
    intro I hI
    have ht := mem_powerset.mp hI
    have hs := ht.trans (erase_subset i S)
    have hni : i ∉ I := fun h => notMem_erase _ _ (ht h)
    rw [sum_insert hni, hzero, zero_add, card_insert_of_notMem hni, pow_succ]
    by_cases hz : ∑ j ∈ I, y j = 0
    · obtain ⟨hM, hmod⟩ := hf I hs hz
      obtain ⟨hM', hmod'⟩ := hf (insert i I) (insert_subset hi hs)
        (by rw [sum_insert hni, hzero, hz, zero_add])
      have hsum : f (insert i I) = f I + f {i} := by
        apply small_unique (M := 2*M) (e := p*q) (by omega) (hM'.trans (by omega))
        · exact (abs_add_le _ _).trans (by omega)
        rw [Int.cast_add, hmod, hei, hmod', sum_insert hni, add_comm]
      simp only [ite_eq_left hz, hsum, D]
      ring
    · simp [hz]

end RankThree
