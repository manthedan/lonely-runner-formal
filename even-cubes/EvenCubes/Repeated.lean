module

public import EvenCubes.UniformRemovalProof

/-! # Repeated steps

A cube on z, x, x corresponds to the diagonal of the link for z.  On
this diagonal the output is twice the input, with no wrap. Thus the
three deletion sets already bound the repeated-step count directly. -/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset

def repeated (n : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ A).filter fun (z, x) => (z, x, x) ∈ cubes n A

variable {n z : ℕ} {A : Finset ℕ}

private theorem diagonal_image
    (U : Finset ℕ) (hu : ∀ x, (z, x, x) ∈ cubes n A → x ∈ U) :
    #((repeated n A).filter fun p => p.1 = z) ≤ #U := by
  apply card_le_card_of_injOn Prod.snd
  · rintro ⟨a, b⟩ h
    obtain ⟨hu₁, rfl⟩ := mem_filter.mp h
    exact hu b (mem_filter.mp hu₁).2
  · intro p hp q hq h
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) h

private theorem diagonal_removal (hA : Symmetric n A) (hz : z ∈ A)
    {t : ℝ} (D : Fin 3 → Finset ℕ) (hd : ∀ i, (#(D i) : ℝ) ≤ t / 3 * n)
    (h : ∀ v ∈ link (n-z) A \ D 0, ∀ w ∈ link (n-z) A \ D 1,
      (v+w) % (n-z) ∈ link (n-z) A \ D 2 →
        ∃ p : ℕ, p.Prime ∧ p ∣ z.gcd n ∧ p ∣ v) :
    (#((repeated n A).filter fun p => p.1 = z) : ℝ) ≤ t * n := by
  let U := D 0 ∪ D 1 ∪ (D 2).image (· / 2)
  have hs : #U ≤ #(D 0) + #(D 1) + #(D 2) :=
    (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) card_image_le)
  have hx (x : ℕ) (hc : (z, x, x) ∈ cubes n A) : x ∈ U := by
    obtain ⟨hp,hl⟩ := (mem_link_pair_iff_cube hA hz).mpr hc
    obtain ⟨⟨hv,_⟩,hw,hcop⟩ := mem_testedPairs.mp hp
    by_contra hn
    simp only [U, mem_union, not_or] at hn
    have hm : (x+x) % (n-z) ∉ D 2 := by
      rw [Nat.mod_eq_of_lt hl]
      exact fun hm => hn.2 (mem_image.mpr ⟨_,hm,by omega⟩)
    obtain ⟨p,hp,hpd,hpx⟩ := h x (mem_sdiff.mpr ⟨hv,hn.1.1⟩) x
      (mem_sdiff.mpr ⟨hv,hn.1.2⟩) (mem_sdiff.mpr ⟨hw,hm⟩)
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.dvd_gcd hpx hpx) hpd hcop
  have hc := Nat.cast_le (α := ℝ) |>.mpr ((diagonal_image (z := z) (n := n) (A := A) U hx).trans hs)
  push_cast at hc
  linarith [hd 0,hd 1,hd 2]

/-- A uniform positive density of repeated-step cubes implies a uniform
positive density of all cubes. -/
theorem repeated_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset ℕ, Symmetric n A →
      (#(cubes n A) : ℝ) ≤ δ * (n : ℝ)^3 →
      (#(repeated n A) : ℝ) ≤ ε * (n : ℝ)^2 := by
  let t := ε / 2
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨B,η,hη,hclean⟩ := uniformRemoval (t/3) (by positivity)
  refine ⟨η * t^2 / 2, by positivity, ?_⟩
  intro n hn A hA hsmall
  let T (z : ℕ) := #(testedPairs (n-z) (z.gcd n) (link (n-z) A))
  let F (z : ℕ) := #((repeated n A).filter fun p => p.1 = z)
  have ha : (#A : ℝ) ≤ n := by
    have h : A ⊆ range n := fun a h => mem_range.mpr (hA a h).2.1
    exact_mod_cast (card_le_card h).trans_eq (card_range _)
  have hf : Set.MapsTo Prod.fst (repeated n A : Set (ℕ × ℕ)) (A : Set ℕ) :=
    fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  have hf' : (∑ z ∈ A, (F z : ℝ)) = #(repeated n A) := by
    exact_mod_cast (card_eq_sum_card_fiberwise hf).symm
  have hT : (∑ z ∈ A, (T z : ℝ)) = 2 * #(cubes n A) := by
    exact_mod_cast sum_link_count hA
  have hz (z : ℕ) (hz : z ∈ A) :
      η * (t*n) * F z ≤ η * (t*n) * (t*n) + T z := by
    let m := n-z
    have hm : 0 < m := Nat.sub_pos_of_lt (hA _ hz).2.1
    have hmn : (m : ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le ..)
    have hfm : (F z : ℝ) ≤ m := by
      have h := diagonal_image (z := z) (n := n) (A := A) (range m) (fun x h =>
        mem_range.mpr (show x < n-z by have := ((mem_link_pair_iff_cube hA hz).mpr h).2; omega))
      exact_mod_cast h.trans_eq (card_range m)
    rcases le_or_gt (F z : ℝ) (t*n) with h|h
    · exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    have hbig : η * (m : ℝ)^2 ≤ T z := by
      by_contra! hbad
      have hd : z.gcd n ∣ m := Nat.dvd_sub (Nat.gcd_dvd_right z n) (Nat.gcd_dvd_left z n)
      obtain ⟨D,hD,hrem⟩ := hclean m _ hm hd _ (link_symmetric _ A) hbad
      apply h.not_ge
      apply diagonal_removal hA hz D (fun i => (hD i).trans (by gcongr))
      intro v hv w hw hu
      obtain ⟨p,hp,_,hpd,hpv,_⟩ := hrem v hv w hw hu
      exact ⟨p,hp,hpd,hpv⟩
    have htm := h.le.trans hfm
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    apply le_trans _ hbig
    rw [sq, mul_assoc η]
    gcongr
  have hu := sum_le_sum hz
  rw [← mul_sum, hf', sum_add_distrib, sum_const, nsmul_eq_mul, hT] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < η * (t*n))
  have hh := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ η * (t*n) * (t*n))
  rw [show ε = 2*t by unfold t; ring]
  linarith only [hu,hh,hsmall]

end EvenCubes.Midpoint
