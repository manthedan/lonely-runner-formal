module

public import UniformCount.PlaneVolume
public import UniformCount.SmallSubgroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Limits §§7–8. Finite versions of the line bound, zero-column bound
and the residual survival condition. -/

public section
namespace UniformCount
open Finset
variable {p k n B D m q : ℕ} {P G W : Type} [AddCommGroup G] [AddCommGroup W]
  {η : ℝ}

/-- A line projects to a cyclic subgroup with at most n elements. Its
mark group H can vary with both the line and the index of the sequence. -/
theorem plane_line [Finite W] (hp : p.Prime) (hn : n = p^k)
    (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^3 * B ≤ n)
    (a : P → G) {ι : ZMod q →+ G} (π : G →+ Row.Cube n) (he : π.ker = ι.range)
    (F : Row.Cube n →+ W) (hf : Nat.card F.ker ≤ B*n)
    (L : AddSubgroup W) (hl : Nat.card L ≤ n)
    (S : Finset P) (hs : ∀ i ∈ S, F (π (a i)) ∈ L)
    (hm : 1 ≤ m) (hq : 0 < q) (A : Finset (ZMod q)) (hA : A.card < m) (h0 : 0 ∉ A)
    (H : AddSubgroup (ZMod q))
    (ha : ∀ t ⊆ S, t.Nonempty → ∀ c, ∑ i ∈ t, a i = ι c → c ∈ A ∧ c ∈ H) :
    (S.card:ℝ) ≤ (↑(min m (Nat.card H)) + 1 + η)*n := by
  classical
  let : NeZero n := ⟨by rw [hn]; exact pow_ne_zero _ hp.ne_zero⟩
  let : NeZero q := ⟨hq.ne'⟩
  let C := A.filter (· ∈ H)
  have hc : C.card < Nat.card H := by
    rw [Nat.card_eq_fintype_card,← card_univ]
    let e (x : C) : H := ⟨_,(mem_filter.mp x.property).2⟩
    have hi : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun t : H => t.val) h)
    have hsub : (univ.image e) ⊂ univ := by
      refine ⟨subset_univ _,fun h => ?_⟩
      obtain ⟨x,_,hx⟩ := mem_image.mp (h (mem_univ 0))
      have h' : x.val = 0 := congrArg (fun t : H => t.val) hx
      exact h0 (h' ▸ (mem_filter.mp x.property).1)
    simpa [card_image_of_injective _ hi] using card_lt_card hsub
  have hpack : ¬ Packs (π ∘ a) S (min m (Nat.card H)) := by
    intro h
    have hh := h.marks he C (fun h => h0 (mem_filter.mp h).1)
      (fun t ht hn c h => mem_filter.mpr (ha t ht hn c h))
    exact (lt_min ((card_filter_le ..).trans_lt hA) hc).not_ge hh
  by_contra! hbad
  have big := (subgroup_density hp hn hη hD (L.comap F) (π ∘ a) S hs
    (le_min hm Nat.card_pos) hpack).2 hbad
  have small := Row.map_bound F (L.comap F) L (fun _ hx => hx)
  apply big.not_ge
  calc
    _ ≤ D^3*(B*n*n) := Nat.mul_le_mul_left _ (small.trans (Nat.mul_le_mul hf hl))
    _ = D^3*B*n^2 := by ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ hb
    _ = n^3 := by ring

/-- The short-zero bound applies to a truncation of the zero class. -/
theorem plane_zero (hp : p.Prime) (hn : n = p^k)
    (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^2 * B ≤ n)
    (v : P → Row.Cube n) (K : AddSubgroup (Row.Cube n)) (hK : Nat.card K ≤ B*n)
    (S : Finset P) (hs : ∀ i ∈ S, v i ∈ K)
    (hf : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, v i = 0 → (1+η)*n+1 < (t.card:ℝ)) :
    (S.card:ℝ) ≤ (1+η)*n := by
  by_contra! h
  have hc : ⌊(1+η)*n⌋₊ + 1 ≤ S.card :=
    (Nat.floor_lt (by positivity : 0 ≤ (1+η)*n)).mpr h
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq hc
  have np : ¬ Packs v T 1 := by
    rintro ⟨U,_,hu⟩
    obtain ⟨hs,hne,hz⟩ := hu 0
    have hi := hf _ (hs.trans ht) hne hz
    have hh : ((U 0).card : ℝ) ≤ T.card := Nat.cast_le.mpr (card_le_card hs)
    rw [he,Nat.cast_add,Nat.cast_one] at hh
    linarith [Nat.floor_le (show 0 ≤ (1+η)*n by positivity)]
  have big := (subgroup_density hp hn hη hD K v T (fun i hi => hs i (ht hi)) le_rfl np).1
    (by rw [he,Nat.cast_add,Nat.cast_one]; exact Nat.lt_floor_add_one _)
  exact big.not_ge ((Nat.mul_le_mul_left (D^2) hK).trans (by
    rw [← mul_assoc,pow_two n]; exact Nat.mul_le_mul_right _ hb))

/-- The last strict packet inequality already forces trivial kernel
intersection. -/
theorem trivial_intersection {h : ℕ} (hh : 0 < h) (hm : 2 ≤ m)
    {z u v R : ℝ} (hz : z ≤ 1) (hu : 0 ≤ u) (hu' : u ≤ R) (hv : v ≤ R)
    (hR : 0 < R) (hr : R ≤ 1) (hgap : (min h m:ℕ) < z + u*v/R) : h = 1 := by
  have hw : u*v/R ≤ R := (div_le_iff₀ hR).mpr
    ((mul_le_mul_of_nonneg_left hv hu).trans (mul_le_mul_of_nonneg_right hu' hR.le))
  have hlt : (↑(min h m):ℝ) < 2 := by linarith
  have : min h m < 2 := by exact_mod_cast hlt
  omega

end UniformCount
