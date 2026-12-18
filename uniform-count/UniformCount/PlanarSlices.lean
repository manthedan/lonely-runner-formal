module

public import UniformCount.LineSites
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Horizontal adjustment on integer levels. This handles the long-slice
case of the planar count; it imposes no condition on the translate. -/

public section
namespace UniformCount
open Finset
variable {G : Type} [AddCommGroup G] [Finite G]

/-- Any interval of length strictly above the period hits each residue. -/
theorem hit_progression (c : G) (a b : ℝ) (hab : a + addOrderOf c < b)
    (x : G) (hx : x ∈ AddSubgroup.zmultiples c) :
    ∃ j : ℤ, a < j ∧ j < b ∧ j • c = x := by
  obtain ⟨u,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  let d := addOrderOf c
  let k := ⌊a⌋+1
  let s := (u-k) % d
  have hd : 0 < (d : ℤ) := by exact_mod_cast addOrderOf_pos c
  have hs : 0 ≤ s := Int.emod_nonneg _ hd.ne'
  have hs' : s < d := Int.emod_lt_of_pos _ hd
  refine ⟨k+s,?_,?_,?_⟩
  · unfold k
    push_cast
    linarith [Int.lt_floor_add_one a, show (0:ℝ) ≤ s by exact_mod_cast hs]
  · have hle : (s:ℝ)+1 ≤ addOrderOf c := by exact_mod_cast (show s+1 ≤ d by omega)
    unfold k
    push_cast
    linarith [Int.floor_le a]
  · have he : s • c = (u-k) • c := zsmul_eq_zsmul_iff_modEq.mpr (Int.emod_emod ..)
    rw [add_smul, he, sub_smul, add_sub_cancel]

/-- In lattice coordinates each integer height has a horizontal open
interval. Its location may vary arbitrarily with height. -/
theorem planar_slices (c d : G) (A : Finset G) (h0 : 0 ∉ A)
    {a b : ℝ} {m : ℕ} (hlen : a+m < b)
    (slice : ∀ j : ℤ, a < j → j < b →
      ∃ l u : ℝ, l + addOrderOf c < u ∧
        ∀ i : ℤ, l < i → i < u → i • c + j • d ∈ A) :
    m * addOrderOf c ≤ A.card := by
  rw [← Nat.card_zmultiples]
  apply interval_cosets _ d A h0 hlen
  intro j hj hj' x hx
  obtain ⟨l,u,hu,ha⟩ := slice j hj hj'
  obtain ⟨i,hi,hi',rfl⟩ := hit_progression c l u hu x hx
  rw [add_comm]
  exact ha i hi hi'

/-- A translated planar box with horizontal mass larger than the order
of the horizontal color and off-line mass above m. Columns are expressed
in primitive lattice coordinates, with the horizontal columns indexed by I. -/
theorem translated_plane_long {I J : Type} [Fintype I] [Fintype J]
    (v : I → ℤ) (w : I → ℝ) (x y : J → ℤ) (u : J → ℝ)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, 0 < w i) (hy : ∀ j, y j ≠ 0) (hu : ∀ j, 0 < u j)
    (c d : G) (hgen : ∀ g : G, ∃ i j : ℤ, i • c + j • d = g)
    {m : ℕ} (hl : (addOrderOf c : ℝ) < ∑ i, w i) (hm : (m : ℝ) < ∑ j, u j)
    (z₁ z₂ : ℝ) (A : Finset G)
    (ha : ∀ (s : I → ℝ) (t : J → ℝ), (∀ i, 0 < s i ∧ s i < w i) →
      (∀ j, 0 < t j ∧ t j < u j) → ∀ i j : ℤ,
      z₁ + (∑ k, s k * (v k : ℝ)) + (∑ k, t k * (x k : ℝ)) = i →
      z₂ + (∑ k, t k * (y k : ℝ)) = j → i • c + j • d ∈ A) :
    min (m * addOrderOf c) (Nat.card G) ≤ A.card := by
  classical
  let : Fintype G := Fintype.ofFinite G
  by_cases hall : ∀ g, g ∈ A
  · apply (min_le_right ..).trans
    rw [Nat.card_eq_fintype_card, show A = univ from eq_univ_of_forall hall, card_univ]
  push Not at hall
  obtain ⟨g,hg⟩ := hall
  obtain ⟨p,q,rfl⟩ := hgen g
  let B := A.image (· - (p • c + q • d))
  have h0 : 0 ∉ B := by
    intro he
    obtain ⟨a,ha,h⟩ := mem_image.mp he
    exact hg (sub_eq_zero.mp h ▸ ha)
  obtain ⟨l,r,hwidth,ht⟩ := line_interval y u hy hu hm
  obtain ⟨lo,hi,hwide,hs⟩ := line_interval v w hv hw hl
  have hlen : (z₂+l-q)+(m:ℝ) < z₂+r-q := by linarith
  apply (min_le_left ..).trans
  apply le_trans _ (show B.card ≤ A.card from card_image_le)
  apply planar_slices c d B h0 hlen
  intro j hj hj'
  obtain ⟨t,ht,hyt⟩ := ht (j+q-z₂) (by linarith) (by linarith)
  let z := z₁ + (∑ k, t k * (x k : ℝ)) - p
  refine ⟨z+lo,z+hi,by linarith,?_⟩
  intro i hi hi'
  obtain ⟨s,hs,hvs⟩ := hs (i-z) (by linarith) (by linarith)
  refine mem_image.mpr ⟨_,ha s t hs ht (i+p) (j+q) ?_ ?_,?_⟩
  · unfold z at hvs
    push_cast
    linarith
  · push_cast
    linarith
  · simp only [add_smul]
    abel

end UniformCount
