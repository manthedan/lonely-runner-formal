module

public import RankThree.LineLinear
public import RankThree.Conclusion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The plane claims of the linear-label chapter. If fewer than 2p−1 terms
are outside a line, both the line and its complement have at least p+1
positions. The two one-dimensional linear rules then combine. -/

public section
namespace RankThree
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [Fintype G] [AddCommGroup G]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

private theorem linear_split (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (V : Submodule (ZMod p) G) (hv : finrank (ZMod p) V = 1)
    (hin : p+1 ≤ (S.filter fun i => y i ∈ V).card)
    (hout : p+1 ≤ (S.filter fun i => y i ∉ V).card)
    (v : ι → ZMod p) (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → ∑ i ∈ I, v i = 0) :
    ∃ l : G →ₗ[ZMod p] ZMod p, ∀ i ∈ S, v i = l (y i) := by
  let A := S.filter fun i => y i ∈ V
  let B := S.filter fun i => y i ∉ V
  change p+1 ≤ A.card at hin
  have hA : A ⊆ S := filter_subset _ _
  have hB : B ⊆ S := filter_subset _ _
  have hdj : Disjoint A B := disjoint_left.mpr fun _ hi hj =>
    (mem_filter.mp hj).2 (mem_filter.mp hi).2
  obtain ⟨a, ha⟩ := flag_form V ⊤ hv (by rwa [finrank_top]) le_top
  have hav (g : G) : a g = 0 ↔ g ∈ V := ha g Submodule.mem_top
  have han (i) (hi : i ∈ B) : a (y i) ≠ 0 := mt (hav _).mp (mem_filter.mp hi).2
  obtain ⟨j, hj⟩ := card_pos.mp ((Nat.succ_pos p).trans_le hout)
  obtain ⟨b, hab⟩ := plane_companion hd a (fun h => han j hj (by rw [h, LinearMap.zero_apply]))
  have hbn (i) (hi : i ∈ A) : b (y i) ≠ 0 :=
    fun e => hy i (hA hi) (hab _ ((hav _).mpr (mem_filter.mp hi).2) e)
  obtain ⟨l, hl⟩ := line_linear A (fun i => b (y i)) hbn hin v (by
    intro I hi h
    apply hz I (hi.trans hA)
    exact hab _ ((hav _).mpr (V.sum_mem fun i h => (mem_filter.mp (hi h)).2)) (by rwa [map_sum]))
  let L := l.comp b
  let w := fun i => v i - L (y i)
  have hw (i) (hi : i ∈ A) : w i = 0 := sub_eq_zero.mpr (hl i hi)
  obtain ⟨k, hk⟩ := line_linear B (fun i => a (y i)) han hout w (by
    intro I hi h
    have hmem : -(∑ i ∈ I, y i) ∈ V := V.neg_mem ((hav _).mp (by rwa [map_sum]))
    obtain ⟨J,hj,he⟩ := line_cover V hv A y
      (fun i h => ⟨(mem_filter.mp h).2, hy i (hA h)⟩) (by omega) _ hmem
    have d := hdj.mono hj hi
    have he' : ∑ i ∈ J ∪ I, y i = 0 := by rw [sum_union d, he, neg_add_cancel]
    have wz : ∑ i ∈ J ∪ I, w i = 0 := by
      unfold w
      rw [sum_sub_distrib, ← map_sum, he', map_zero,
        hz _ (union_subset (hj.trans hA) (hi.trans hB)) he', sub_zero]
    rwa [sum_union d, sum_eq_zero (fun i h => hw i (hj h)), zero_add] at wz)
  refine ⟨L + k.comp a, fun i hi => ?_⟩
  rw [LinearMap.add_apply, ← sub_eq_iff_eq_add']
  change w i = k (a (y i))
  by_cases h : y i ∈ V
  · rw [(hav _).mpr h, map_zero]
    exact hw i (mem_filter.mpr ⟨hi,h⟩)
  exact hk i (mem_filter.mpr ⟨hi,h⟩)

/-- The plane linear-label theorem under the upper bound on every line size. -/
theorem plane_linear_full (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 3*p-1 ≤ S.card)
    (hline : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      (S.filter fun i => y i ∈ V).card ≤ 2*p-2)
    (v : ι → ZMod p) (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → ∑ i ∈ I, v i = 0) :
    ∃ a : G →ₗ[ZMod p] ZMod p, ∀ i ∈ S, v i = a (y i) := by
  by_cases h : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      2*p-1 ≤ (S.filter fun i => y i ∉ V).card
  · exact plane_linear hd S y hy hs (fun V hv => ⟨hline V hv, h V hv⟩) v hz
  push Not at h
  obtain ⟨V,hv,hout⟩ := h
  have := hline V hv
  have := card_filter_add_card_filter_not (s := S) (fun i => y i ∈ V)
  have := (Fact.out : p.Prime).two_le
  exact linear_split hd S y hy V hv (by omega) (by omega) v hz

/-- A nontrivial lift of a plane label by one digit forces an exceptional line. -/
theorem plane_lift_obstruction (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hy : ∀ i ∈ S, y i ≠ 0) (hs : 3*p-1 ≤ S.card)
    (hline : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      (S.filter fun i => y i ∈ V).card ≤ 2*p-2)
    (v : ι → ZMod (p^2)) (hz : ∀ I ⊆ S, ∑ i ∈ I, y i = 0 → ∑ i ∈ I, v i = 0)
    (hn : ∃ i ∈ S, ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (v i) ≠ 0) :
    ∃ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 ∧
      p+1 ≤ (S.filter fun i => y i ∈ V).card ∧ (S.filter fun i => y i ∉ V).card ≤ 2*p-2 := by
  have hp := (Fact.out : p.Prime).two_le
  by_cases h : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      2*p-1 ≤ (S.filter fun i => y i ∉ V).card
  · have hb : Balanced p S y := ⟨hd,hy,hs,fun V hv => ⟨hline V hv, h V hv⟩⟩
    let x := fun i => ((v i).val : ℤ)
    have hx (i) : (x i : ZMod (p^2)) = v i := by simp [x]
    have hk := hb.kill x (by
      intro I hi he
      rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sum,
        sum_congr rfl (fun i _ => hx i), hz I hi he])
    obtain ⟨i,hi,hne⟩ := hn
    exfalso
    apply hne
    rw [← hx i, map_intCast, hk i hi]
  push Not at h
  obtain ⟨V,hv,hout⟩ := h
  have := card_filter_add_card_filter_not (s := S) (fun i => y i ∈ V)
  exact ⟨V,hv,by omega,by omega⟩

end RankThree
