module

public import UniformCount.PlanarSlices
import Mathlib.Tactic.Linarith

/-! Short horizontal slices. Use only a partial run in each distinct
quotient class. The horizontal offset can vary arbitrarily with level.
No generation or cyclicity hypothesis is needed for this estimate. -/

public section
namespace UniformCount
open Finset
variable {G : Type} [AddCommGroup G]

private theorem first_hits (l r : ℝ) {n : ℕ} (h : l+n < r) (i : Fin n) :
    l < ((⌊l⌋+1+(i.val:ℤ) : ℤ):ℝ) ∧ ((⌊l⌋+1+(i.val:ℤ) : ℤ):ℝ) < r := by
  have hi : (i.val : ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  push_cast
  constructor <;> linarith [Int.floor_le l,Int.lt_floor_add_one l,Nat.cast_nonneg (α := ℝ) i.val]

theorem partial_slices (c d : G) (A : Finset G)
    {a b : ℝ} {m n : ℕ} (hlen : a+m < b)
    (hm : m ≤ addOrderOf (QuotientAddGroup.mk' (AddSubgroup.zmultiples c) d))
    (hn : n ≤ addOrderOf c)
    (slice : ∀ j : ℤ, a < j → j < b → ∃ l r : ℝ, l+n < r ∧
      ∀ i : ℤ, l < i → i < r → i • c + j • d ∈ A) :
    m*n ≤ A.card := by
  let u := ⌊a⌋+1
  let j (k : Fin m) := u+(k.val:ℤ)
  choose l r hl ha using fun k => slice (j k) (first_hits a b hlen k).1 (first_hits a b hlen k).2
  let v (k : Fin m) := ⌊l k⌋+1
  let i (k : Fin m) (s : Fin n) := v k+(s.val:ℤ)
  let f (p : Fin m × Fin n) : A := ⟨_,ha p.1 (i p.1 p.2)
    (first_hits _ _ (hl p.1) p.2).1 (first_hits _ _ (hl p.1) p.2).2⟩
  have hinj : Function.Injective f := by
    rintro ⟨k,s⟩ ⟨k',s'⟩ he
    have hh : i k s • c + j k • d = i k' s' • c + j k' • d := congrArg Subtype.val he
    let q := QuotientAddGroup.mk' (AddSubgroup.zmultiples c)
    have hz : q c = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples c)
    have hq := congrArg q hh
    simp only [map_add,map_zsmul,hz,smul_zero,zero_add,j,add_smul,natCast_zsmul,
      add_right_inj] at hq
    have ek : k = k' := Fin.ext (nsmul_injOn_Iio_addOrderOf (x := q d)
      (k.isLt.trans_le hm) (k'.isLt.trans_le hm) hq)
    subst k'
    simp only [add_left_inj,i,add_smul,natCast_zsmul,add_right_inj] at hh
    exact Prod.ext rfl (Fin.ext (nsmul_injOn_Iio_addOrderOf (x := c)
      (s.isLt.trans_le hn) (s'.isLt.trans_le hn) hh))
  have h := Fintype.card_le_of_injective _ hinj
  simpa using h

theorem translated_plane_short {I J : Type} [Fintype I] [Fintype J]
    (v : I → ℤ) (w : I → ℝ) (x y : J → ℤ) (u : J → ℝ)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, 0 < w i) (hy : ∀ j, y j ≠ 0) (hu : ∀ j, 0 < u j)
    (c d : G) {m n : ℕ} (hn : (n : ℝ) < ∑ i, w i) (hm : (m : ℝ) < ∑ j, u j)
    (z₁ z₂ : ℝ) (A : Finset G)
    (ha : ∀ (s : I → ℝ) (t : J → ℝ), (∀ i, 0 < s i ∧ s i < w i) →
      (∀ j, 0 < t j ∧ t j < u j) → ∀ i j : ℤ,
      z₁ + (∑ k, s k * (v k : ℝ)) + (∑ k, t k * (x k : ℝ)) = i →
      z₂ + (∑ k, t k * (y k : ℝ)) = j → i • c + j • d ∈ A) :
    min m (addOrderOf (QuotientAddGroup.mk' (AddSubgroup.zmultiples c) d)) *
      min n (addOrderOf c) ≤ A.card := by
  obtain ⟨a,b,hb,ht⟩ := line_interval y u hy hu hm
  obtain ⟨l,r,hr,hs⟩ := line_interval v w hv hw hn
  let k := min m (addOrderOf (QuotientAddGroup.mk' (AddSubgroup.zmultiples c) d))
  have hl : z₂+a+(k:ℝ) < z₂+b := by
    have hk : (k:ℝ) ≤ m := Nat.cast_le.mpr (min_le_left ..)
    linarith
  apply partial_slices c d A hl (min_le_right ..) (min_le_right ..)
  intro j hj hj'
  obtain ⟨t,ht,hyt⟩ := ht (j-z₂) (by linarith) (by linarith)
  let z := z₁ + ∑ k, t k * (x k : ℝ)
  have hmin : (↑(min n (addOrderOf c)):ℝ) ≤ n := Nat.cast_le.mpr (min_le_left ..)
  refine ⟨z+l,z+r,by linarith,?_⟩
  intro i hi hi'
  obtain ⟨s,hs,hvs⟩ := hs (i-z) (by linarith) (by linarith)
  apply ha s t hs ht i j
  · unfold z at hvs; linarith
  linarith

end UniformCount
