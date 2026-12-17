module

public import EvenCubes.Direction
public import EvenCubes.UniformRemovalProof

/-! # Exceptional totals for the two directions

Discard the large links in the first-coordinate count and their
reflections. For every remaining total, removal works simultaneously
for all tests containing the small common prime factors.
-/

@[expose] public section

namespace EvenCubes.Screen

open Finset

/-- Clean a link if its length reaches the threshold. -/
def Removable (n L : ℕ) (A : Finset ℕ) (κ : ℝ) (m : ℕ) : Prop :=
  κ*n ≤ m → ∃ Z ⊆ link m A, Symmetric m Z ∧
    (#(link m A \ Z) : ℝ) ≤ κ * m ∧ Clean n m L Z

variable {κ η ξ : ℝ} {A : Finset ℕ} {n L : ℕ}

private theorem clean_links (hk : 0 < κ) :
    ∃ L₀ : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ L ≥ L₀, ∀ n m d : ℕ, 0 < m → d ∣ m → d ∣ n →
      ∀ A : Finset ℕ, (#(testedPairs m d (link m A)) : ℝ) < η * (m : ℝ)^2 →
        Removable n L A κ m := by
  obtain ⟨L₀,η,hη,h⟩ := uniformRemoval (κ/6) (by positivity)
  refine ⟨L₀,η,hη,?_⟩
  intro L hL n m d hm hdm hdn A hsmall _
  let Y := link m A
  have hy : Symmetric m Y := link_symmetric _ _
  obtain ⟨D,hc,htest⟩ := h m d hm hdm Y hy hsmall
  obtain ⟨F,hF,hD,hneg⟩ := symmetric_loss D hc
  refine ⟨Y \ F,sdiff_subset,?_,?_,?_⟩
  · intro v hv
    obtain ⟨hv,hf⟩ := mem_sdiff.mp hv
    obtain ⟨hp,hl,hr⟩ := hy v hv
    exact ⟨hp,hl,mem_sdiff.mpr ⟨hr,hneg _ hl.le hf⟩⟩
  · have hs : Y \ (Y \ F) ⊆ F := by grind
    exact (Nat.cast_le.mpr (card_le_card hs)).trans hF
  · intro q hq
    apply eq_empty_of_forall_notMem
    rintro ⟨v,w⟩ hpair
    obtain ⟨⟨hv,hw⟩,hs,hcop⟩ := mem_testedPairs.mp hpair
    have retain (i : Fin 3) (a : ℕ) (ha : a ∈ Y \ F) : a ∈ Y \ D i := by
      obtain ⟨ha,hf⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨ha,fun hd => hf (hD i a hd (hy _ ha).2.1.le)⟩
    obtain ⟨p,hp,hb,hpd,hv',hw'⟩ := htest v (retain 0 _ hv) w (retain 1 _ hw) (retain 2 _ hs)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd hv' hw')
      (hq p hp (hb.trans hL) (hpd.trans hdm) (hpd.trans hdn)) hcop

private theorem exceptional_links (hk : 0 < κ) (hη : 0 < η) (hn : 0 < n) (ha : Symmetric n A)
    (hs : (#(cubes n A) : ℝ) ≤ ξ * η * κ^2 / 4 * (n : ℝ)^3) :
    ∃ E : Finset ℕ, (2:ℝ) * #E ≤ ξ * n ∧
      ∀ x ∈ A, x ∉ E → κ*n ≤ ((n-x : ℕ) : ℝ) →
        (#(testedPairs (n-x) (x.gcd n) (link (n-x) A)) : ℝ) < η * ((n-x : ℕ) : ℝ)^2 := by
  let c (x : ℕ) : ℝ := #(testedPairs (n-x) (x.gcd n) (link (n-x) A))
  let v := η * (κ * n)^2
  let E := A.filter fun x => v ≤ c x
  have hv : 0 < v := by unfold v; positivity
  refine ⟨E,?_,?_⟩
  · have hE : (#E : ℝ) * v ≤ 2 * #(cubes n A) := by
      calc
        _ = ∑ _ ∈ E, v := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ E, c x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
        _ ≤ ∑ x ∈ A, c x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun x _ _ => by unfold c; positivity
        _ = _ := by simp only [c, ← Nat.cast_sum, sum_link_count ha, Nat.cast_mul, Nat.cast_ofNat]
    apply le_of_mul_le_mul_right _ hv
    unfold v at *
    linarith only [hE,hs]
  · intro x hx he hm
    have h : c x < v := lt_of_not_ge fun h => he (mem_filter.mpr ⟨hx,h⟩)
    exact h.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) hη.le)

/-- A single set of exceptions suffices for both orientations and all
intervals, with a cutoff chosen before the exceptional proportion. -/
theorem removable_links (hk : 0 < κ) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ ξ : ℝ, 0 < ξ → ∃ δ : ℝ, 0 < δ ∧
      ∀ n : ℕ, 0 < n → ∀ A : Finset ℕ, Symmetric n A →
      (#(cubes n A) : ℝ) ≤ δ * (n : ℝ)^3 →
        ∃ B : Finset ℕ, (#B : ℝ) ≤ ξ*n ∧
          ∀ y ∈ A \ B, Removable n L A κ y ∧ Removable n L A κ (n-y) := by
  obtain ⟨L₀,η,hη,hclean⟩ := clean_links hk
  refine ⟨L₀, fun L hL ξ hξ => ⟨ξ * η * κ^2 / 4, by positivity, ?_⟩⟩
  intro n hn A ha hs
  obtain ⟨E,hE,hsmall⟩ := exceptional_links hk hη hn ha hs
  have hgood (x : ℕ) (hx : x ∈ A) (he : x ∉ E) : Removable n L A κ (n-x) := by
    intro hm
    exact hclean L hL n (n-x) (x.gcd n) (Nat.sub_pos_of_lt (ha x hx).2.1)
      (Nat.dvd_sub (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_left x n)) (Nat.gcd_dvd_right x n)
      A (hsmall x hx he hm) hm
  refine ⟨E ∪ E.image (n - ·),?_,?_⟩
  · have h : #(E ∪ E.image (n - ·)) ≤ 2 * #E := by
      rw [two_mul]
      exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    exact le_trans (by exact_mod_cast h) hE
  · intro y hy
    obtain ⟨hy,hb⟩ := mem_sdiff.mp hy
    have heq := Nat.sub_sub_self (ha y hy).2.1.le
    refine ⟨?_, hgood y hy (fun h => hb (mem_union_left _ h))⟩
    have h := hgood (n-y) (ha _ hy).2.2
      (fun h => hb (mem_union_right _ (mem_image.mpr ⟨_,h,heq⟩)))
    rwa [heq] at h

end EvenCubes.Screen
