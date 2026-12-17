module

public import OddCubes.Stopping
public import OddCubes.Valuation

/-! # From three deletion sets to a cleaned link

The uniform primitive removal theorem for three copies of the same set
is proved in UniformRemovalProof. All link representatives are positive.
-/

@[expose] public section

namespace OddCubes
open Finset

/-- The instance of uniform primitive removal needed here. `d` specifies
the tested primes by its prime divisors. A triple surviving the deletion
must have a common prime divisor through the cutoff. -/
def UniformRemoval : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ m d : ℕ, 0 < m → d ∣ m → ∀ Y : Finset ℕ, Symmetric m Y →
      (#(testedPairs m d Y) : ℝ) < η * (m : ℝ)^2 →
      ∃ D : Fin 3 → Finset ℕ, (∀ i, ((D i).card : ℝ) ≤ ε * m) ∧
        ∀ v ∈ Y \ D 0, ∀ w ∈ Y \ D 1, (v+w) % m ∈ Y \ D 2 →
          ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∣ d ∧ p ∣ v ∧ p ∣ w

def CleanLink (n M x : ℕ) (A : Finset ℕ) (loss : ℝ) : Prop :=
  ∃ Z ⊆ link (n-x) A, Symmetric (n-x) Z ∧
    (#(link (n-x) A \ Z) : ℝ) ≤ loss * n ∧ testedPairs (n-x) (x.gcd M) Z = ∅

private lemma symmetric_loss {m : ℕ} {ε : ℝ} (D : Fin 3 → Finset ℕ)
    (hc : ∀ i, ((D i).card : ℝ) ≤ ε / 6 * m) :
    ∃ F : Finset ℕ, (F.card : ℝ) ≤ ε * m ∧ (∀ i, ∀ v ∈ D i, v ≤ m → v ∈ F) ∧
      ∀ v : ℕ, v ≤ m → v ∉ F → m-v ∉ F := by
  let R := (D 0 ∪ D 1 ∪ D 2).filter (· ≤ m)
  let F := R ∪ R.image (m - ·)
  refine ⟨F,?_,?_,?_⟩
  · have hr : R.card ≤ (D 0).card + (D 1).card + (D 2).card :=
      (card_filter_le ..).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
    have hf : F.card ≤ R.card + R.card :=
      (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    have h := Nat.cast_le (α := ℝ) |>.mpr hr
    have k := Nat.cast_le (α := ℝ) |>.mpr hf
    push_cast at h k
    linarith [hc 0,hc 1,hc 2]
  · intro i v hv hl
    apply mem_union_left
    simp [R,hl]
    fin_cases i
    · exact Or.inl hv
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  · intro v hv hnot h
    apply hnot
    rcases mem_union.mp h with h | h
    · exact mem_union_right _ (mem_image.mpr ⟨_,h,Nat.sub_sub_self hv⟩)
    obtain ⟨u,hu,he⟩ := mem_image.mp h
    have hu' := (mem_filter.mp hu).2
    exact mem_union_left _ (by rwa [show v = u by omega])

theorem UniformRemoval.clean (hr : UniformRemoval) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ L : ℕ, B ≤ L → ∀ n : ℕ, Odd n →
      ∀ A : Finset ℕ, Symmetric n A → ∀ x ∈ good n A η, CleanLink n (modulus n L) x A ε := by
  obtain ⟨B,η,hη,h⟩ := hr (ε/6) (by positivity)
  refine ⟨B,η,hη,?_⟩
  intro L hL n hn A hA x hx
  obtain ⟨ha,_,ht⟩ := mem_filter.mp hx
  have hx' := (hA x ha).2.1
  have hd := Nat.dvd_sub (Nat.gcd_dvd_right x n) (Nat.gcd_dvd_left x n)
  let Y := link (n-x) A
  have hy : Symmetric (n-x) Y := link_symmetric _ _
  obtain ⟨D,hc,htest⟩ := h (n-x) _ (by omega) hd Y hy ht
  obtain ⟨F,hF,hD,hneg⟩ := symmetric_loss D hc
  refine ⟨Y \ F,sdiff_subset,?_,?_,?_⟩
  · intro v hv
    obtain ⟨hv,hf⟩ := mem_sdiff.mp hv
    obtain ⟨hp,hl,hr⟩ := hy v hv
    exact ⟨hp,hl,mem_sdiff.mpr ⟨hr,hneg _ hl.le hf⟩⟩
  · have hs : Y \ (Y \ F) ⊆ F := by grind
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (hF.trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le ..)) hε.le))
  · apply eq_empty_of_forall_notMem
    rintro ⟨v,w⟩ hpair
    obtain ⟨⟨hv,hw⟩,hs,hcop⟩ := mem_testedPairs.mp hpair
    have retain (i : Fin 3) (a : ℕ) (ha : a ∈ Y \ F) : a ∈ Y \ D i := by
      obtain ⟨ha,hf⟩ := mem_sdiff.mp ha
      exact mem_sdiff.mpr ⟨ha,fun hd => hf (hD i a hd (hy _ ha).2.1.le)⟩
    obtain ⟨p,hp,hb,hpd,hv',hw'⟩ := htest v (retain 0 _ hv) w (retain 1 _ hw) (retain 2 _ hs)
    have hpn := Nat.dvd_gcd_iff.mp hpd
    have hpM : p ∣ modulus n L := by
      simpa using prime_pow_dvd_modulus hn.pos.ne' hp (hb.trans hL) (k := 1)
        (by decide) (by simpa using hpn.2)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd hv' hw')
      (Nat.dvd_gcd hpn.1 hpM) hcop

end OddCubes
