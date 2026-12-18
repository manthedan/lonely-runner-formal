module

public import UniformCount.Marks
public import UniformCount.Composite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer along a divisor. We apply the count for the smaller cube to
the pullback of the extension, then replace each selected block by its
positions. The loss in the length estimate is independent of the kernel. -/

public section
namespace UniformCount
open Finset

variable {G V : Type} [AddCommGroup G] [AddCommGroup V]
  {q r m k c d : ℕ} {ε : ℝ}

/-- A list of lifted vectors may be tested in the pullback extension.
The first coordinate recovers the original sums with their marks. -/
theorem CountAt.pullback [Finite G] (h : CountAt d m ε)
    (hd : 0 < d) (hq : 1 ≤ q) (hm : m ≤ q)
    (ι : ZMod q →+ G) (π : G →+ V)
    (hi : Function.Injective ι) (hp : Function.Surjective π) (he : π.ker = ι.range)
    (f : ZMod d × ZMod d × ZMod d →+ V) (a : Fin r → G)
    (b : Fin r → ZMod d × ZMod d × ZMod d) (hb : ∀ i, π (a i) = f (b i))
    (hr : (m + 2 + ε) * d < (r : ℝ)) : Success ι a m := by
  let : NeZero d := ⟨hd.ne'⟩
  let W := ZMod d × ZMod d × ZMod d
  let fst := AddMonoidHom.fst G W
  let snd := AddMonoidHom.snd G W
  let P := (π.comp fst).eqLocus (f.comp snd)
  have hmem (x : ZMod q) : (ι.prod (0 : ZMod q →+ W)) x ∈ P := by
    change π (ι x) = f 0
    rw [map_zero, ← AddMonoidHom.mem_ker, he]
    exact AddMonoidHom.mem_range.mpr ⟨x, rfl⟩
  let j := (ι.prod (0 : ZMod q →+ W)).codRestrict P hmem
  let σ := snd.comp P.subtype
  let ρ := fst.comp P.subtype
  have hj : Function.Injective j := fun x y e => hi (congrArg ρ e)
  have hσ : Function.Surjective σ := by
    intro y
    obtain ⟨g, hg⟩ := hp (f y)
    exact ⟨⟨(g, y), hg⟩, rfl⟩
  have hex : σ.ker = j.range := by
    ext x
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
    constructor
    · intro hx
      have hπ : π (ρ x) = f (σ x) := x.property
      rw [hx, map_zero, ← AddMonoidHom.mem_ker, he, AddMonoidHom.mem_range] at hπ
      obtain ⟨z, hz⟩ := hπ
      exact ⟨z, Subtype.ext (Prod.ext hz hx.symm)⟩
    · rintro ⟨z, rfl⟩
      rfl
  let u (i : Fin r) : P := ⟨(a i, b i), hb i⟩
  have hu : Success j u m := h q hq hm P j σ hj hσ hex r u hr
  refine hu.transfer ?_
  intro z T ht hz
  have hl := congrArg ρ hz
  rw [map_sum] at hl
  exact ⟨T, ht, hl⟩

/-- Undo the enumeration of disjoint nonempty blocks. -/
theorem Success.blocks {ι : ZMod q →+ G} {a : Fin r → G}
    {B : Finset (Finset (Fin r))} (hdis : (↑B : Set (Finset (Fin r))).PairwiseDisjoint id)
    (hne : ∀ t ∈ B, t.Nonempty) (e : Fin k ↪ Finset (Fin r)) (he : ∀ i, e i ∈ B)
    (h : Success ι (fun i => ∑ j ∈ e i, a j) m) : Success ι a m := by
  refine h.transfer ?_
  intro z T ht hz
  have hsub : T.map e ⊆ B := by
    intro t hu
    obtain ⟨i, _, rfl⟩ := mem_map.mp hu
    exact he i
  have hu : (↑(T.map e) : Set (Finset (Fin r))).PairwiseDisjoint id :=
    Set.Pairwise.mono (coe_subset.mpr hsub) hdis
  refine ⟨(T.map e).biUnion id, ht.map.biUnion (fun t h => hne t (hsub h)), ?_⟩
  rw [sum_biUnion hu, sum_map]
  exact hz

private theorem transfer_budget (hc : 0 < c) (hε : 0 < ε)
    (hD : (2 * 10^114 : ℝ) ≤ ε / 2 * d) (hr : (m + 2 + ε) * ↑(c*d) < (r : ℝ)) :
    2 * adBound 3 * (c - 1) + 1 + c * ⌊(m + 2 + ε/2) * d⌋₊ ≤ r := by
  let x := (m + 2 + ε / 2) * d
  have hA : 2 * adBound 3 * (c - 1) + 1 ≤ 2 * adBound 3 * c := by
    have h : 0 < 2 * adBound 3 := by decide
    calc
      _ ≤ 2 * adBound 3 * (c - 1) + 2 * adBound 3 := Nat.add_le_add_left h _
      _ = _ := by rw [← Nat.mul_succ, show (c - 1).succ = c by omega]
  apply le_trans (Nat.add_le_add_right hA _)
  rw [show adBound 3 = 10^114 by decide]
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  calc
    _ ≤ ε / 2 * d * c + c * x :=
      add_le_add (mul_le_mul_of_nonneg_right hD (by positivity))
        (mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ x by unfold x; positivity))
          (by positivity))
    _ = (m + 2 + ε) * ↑(c*d) := by unfold x; push_cast; ring
    _ ≤ _ := hr.le

/-- The same kernel count holds for large multiples of a good divisor,
with half the surplus reserved for the construction of the blocks. -/
theorem count_transfer {c d m : ℕ} {ε : ℝ} (hc : 0 < c) (hd : 0 < d) (hε : 0 < ε)
    (hD : (2 * 10^114 : ℝ) ≤ ε / 2 * d) (h : CountAt d m (ε/2)) : CountAt (c*d) m ε := by
  intro q hq hm G _ _ ι π hi hp he r a hr
  let k := ⌊(m + 2 + ε/2) * d⌋₊
  have hS : 2 * adBound 3 * (c - 1) + 1 + c * k ≤ (univ : Finset (Fin r)).card := by
    rw [card_univ, Fintype.card_fin]
    exact transfer_budget hc hε hD hr
  obtain ⟨B, b, hb, hdis, ha, hl, _⟩ :=
    block_descent hc hd (fun i => π (a i)) univ hS
  let e : Fin (k+1) ↪ Finset (Fin r) :=
    (equivFinOfCardEq hb).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heB (i : Fin (k+1)) : e i ∈ B := ((equivFinOfCardEq hb).symm i).property
  apply Success.blocks hdis (fun t ht => card_pos.mp ((ha t ht).2.symm ▸ hc)) e heB
  apply h.pullback hd hq hm ι π hi hp he (cubeInclusion c d) _ (fun i => b (e i))
  · intro i
    rw [map_sum]
    exact hl _ (heB i)
  · rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _

end UniformCount
