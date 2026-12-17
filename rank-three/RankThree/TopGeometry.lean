module

public import RankThree.Flag
import Mathlib.Tactic.FinCases

/-! Lines and affine coordinates in a two-dimensional vector space. -/

public section
namespace RankThree
open Finset Module
open scoped Classical
variable {ι G : Type} [AddCommGroup G] [Fintype G] {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

theorem plane_kernel (hd : finrank (ZMod p) G = 2)
    (l : G →ₗ[ZMod p] ZMod p) (hl : l ≠ 0) : finrank (ZMod p) l.ker = 1 := by
  have h := l.finrank_range_add_finrank_ker
  have hu := (Submodule.finrank_le l.range).trans_eq (finrank_self (ZMod p))
  have ht := Submodule.finrank_lt (show l.ker ≠ ⊤ from mt LinearMap.ker_eq_top.mp hl)
  omega

/-- Choose a pair of independent coordinate forms. -/
theorem plane_forms (hd : finrank (ZMod p) G = 2) :
    ∃ a b : G →ₗ[ZMod p] ZMod p, a ≠ 0 ∧
      (∀ t : ZMod p, b + t • a ≠ 0) ∧
      ∀ x y, a x = a y → b x = b y → x = y := by
  let B := finBasisOfFinrankEq (ZMod p) G hd
  refine ⟨B.coord 0, B.coord 1, ?_, ?_, ?_⟩
  · intro h
    have he := LinearMap.congr_fun h (B 0)
    simp [Basis.coord_apply, B.repr_self] at he
  · intro t h
    have he := LinearMap.congr_fun h (B 1)
    simp [Basis.coord_apply, B.repr_self] at he
  · intro x y hx hy
    apply B.ext_elem
    intro i
    fin_cases i
    · exact hx
    · exact hy

omit [Fintype G] in
/-- A prescribed slope of a nonvertical vector specifies a line. -/
theorem slope_mem (a b : G →ₗ[ZMod p] ZMod p) (x : G) (ha : a x ≠ 0) (t : ZMod p)
    (he : -b x / a x = t) : x ∈ (b + t • a).ker := by
  rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    ← he, div_mul_cancel₀ _ ha, add_neg_cancel]

/-- Nonzero vectors in a line represent each point when there are at least p−1. -/
theorem line_cover (V : Submodule (ZMod p) G) (hv : finrank (ZMod p) V = 1)
    (S : Finset ι) (y : ι → G) (hy : ∀ i ∈ S, y i ∈ V ∧ y i ≠ 0)
    (hs : p-1 ≤ S.card) (g : G) (hg : g ∈ V) : ∃ U ⊆ S, ∑ i ∈ U, y i = g := by
  have ht : (⊥ : Submodule (ZMod p) G) < V := by
    refine bot_lt_iff_ne_bot.mpr ?_
    intro h
    rw [h, finrank_bot] at hv
    contradiction
  obtain ⟨x, hx, hx'⟩ := exists_mem_notMem_of_lt ht
  obtain ⟨l, hl, _⟩ := Submodule.exists_le_ker_of_notMem hx'
  have hi : V ⊓ l.ker < V := by
    refine lt_of_le_of_ne inf_le_left ?_
    intro he
    exact hl (LinearMap.mem_ker.mp (Submodule.mem_inf.mp (show x ∈ V ⊓ l.ker from he.symm ▸ hx)).2)
  have hz : V ⊓ l.ker = ⊥ :=
    Submodule.finrank_eq_zero.mp (by have := Submodule.finrank_lt_finrank_of_lt hi; omega)
  have he (z : G) (hm : z ∈ V) (h : l z = 0) : z = 0 := by
    have : z ∈ V ⊓ l.ker := Submodule.mem_inf.mpr ⟨hm, LinearMap.mem_ker.mpr h⟩
    rwa [hz, Submodule.mem_bot] at this
  obtain ⟨U, hu, hs'⟩ := cyclic_cover (fun i => l (y i)) S
    (fun i hi => mt (he _ (hy i hi).1) (hy i hi).2) hs (l g)
  refine ⟨U, hu, sub_eq_zero.mp (he _ (V.sub_mem (V.sum_mem fun i hi => (hy i (hu hi)).1) hg) ?_)⟩
  rw [map_sub, map_sum, hs', sub_self]

/-- First cover the quotient from outside the line, then correct on the line. -/
theorem plane_cover_of_line (hd : finrank (ZMod p) G = 2)
    (S : Finset ι) (y : ι → G) (hy : ∀ i ∈ S, y i ≠ 0)
    (V : Submodule (ZMod p) G) (hv : finrank (ZMod p) V = 1)
    (hin : p-1 ≤ (S.filter fun i => y i ∈ V).card)
    (hout : p-1 ≤ (S.filter fun i => y i ∉ V).card) (g : G) :
    ∃ U ⊆ S, ∑ i ∈ U, y i = g := by
  obtain ⟨U, hu, he⟩ := flag_cover V ⊤ hv (by rwa [finrank_top]) le_top
    _ y (fun i hi => ⟨Submodule.mem_top, (mem_filter.mp hi).2⟩) hout (-g) Submodule.mem_top
  have hm : g - ∑ i ∈ U, y i ∈ V := by
    simpa only [← sub_eq_add_neg, neg_sub] using V.neg_mem he
  obtain ⟨T, ht, ht'⟩ := line_cover V hv _ y
    (fun i hi => ⟨(mem_filter.mp hi).2, hy i (mem_filter.mp hi).1⟩) hin _ hm
  have hd' : Disjoint T U := disjoint_left.mpr fun i hit hiu =>
    (mem_filter.mp (hu hiu)).2 (mem_filter.mp (ht hit)).2
  refine ⟨T ∪ U, union_subset (ht.trans (filter_subset _ _)) (hu.trans (filter_subset _ _)), ?_⟩
  rw [sum_union hd', ht', sub_add_cancel]

end RankThree
