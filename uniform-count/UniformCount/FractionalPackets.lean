module

public import UniformCount.Allocation
public import UniformCount.SmallSubgroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Limits §8. A fractional packing of weight greater than one in
a subgroup projecting injectively to a small vector group forces zero.
Only the total number of packet types enters the rounding loss. -/

public section
namespace UniformCount
open Finset

variable {I J P G W : Type} [DecidableEq P] [Fintype I] [Fintype J]
  [AddCommGroup G] [AddCommGroup W]

theorem fractional_packets_of_cancel {p k n B D : ℕ} (hp : p.Prime) (hn : n = p^k)
    {η : ℝ} (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^2 * B ≤ n)
    (a : P → G) (π : G →+ ZMod n × ZMod n × ZMod n) (H : AddSubgroup G)
    (hsmall : Nat.card (H.map π) ≤ B*n) (hinj : ∀ x ∈ H, π x = 0 → x = 0)
    (C : I → Finset P) (hd : Pairwise (Function.onFun Disjoint C))
    (v : P → W) (hcancel : ∀ T ⊆ univ.biUnion C, ∑ p ∈ T, v p = 0 → ∑ p ∈ T, a p ∈ H) (c : I → W)
    (hc : ∀ i, ∀ x ∈ C i, v x = c i)
    (d : J → I → ℕ) (hne : ∀ j, ∃ i, 0 < d j i) (hz : ∀ j, ∑ i, d j i • c i = 0)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ i, (n:ℝ) * (∑ j, w j * d j i) ≤ (C i).card)
    (ht : (1+η)*n + Fintype.card J < (n:ℝ) * ∑ j, w j) :
    ∃ T ⊆ univ.biUnion C, T.Nonempty ∧ ∑ x ∈ T, a x = 0 := by
  classical
  let r (j : J) := ⌊n * w j⌋₊
  let L := Σ j, Fin (r j)
  have hcard : (1+η)*n < (Fintype.card L : ℝ) := by
    have h : (n:ℝ)*∑ j, w j ≤ (∑ j, (r j : ℝ)) + Fintype.card J := by
      rw [mul_sum]
      apply (sum_le_sum (s := univ) (fun j _ => (Nat.lt_floor_add_one ((n:ℝ)*w j)).le)).trans
      simp [sum_add_distrib,r]
    simp only [L,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum]
    linarith
  have hcL (i : I) : ∑ l : L, d l.1 i ≤ (C i).card := by
    rw [Fintype.sum_sigma]
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_sum]
    apply le_trans _ (hs i)
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [Nat.cast_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw j)))
      (Nat.cast_nonneg _)
  obtain ⟨E,hdis,hsub,hpos,hsum⟩ := allocate C hd (fun l : L => d l.1) hcL
  let b (l : L) := ∑ x ∈ E l, a x
  have hmem (l : L) : b l ∈ H := by
    apply hcancel _ (hsub l)
    rw [hsum v c hc,hz]
  have pack : Packs (π ∘ b) univ 1 := by
    by_contra hf
    have h := (subgroup_density hp hn hη hD (H.map π) _ _
      (fun l _ => ⟨_,hmem l,rfl⟩) le_rfl hf).1 (by simpa using hcard)
    exact h.not_ge ((Nat.mul_le_mul_left _ hsmall).trans (by
      rw [← mul_assoc,pow_two n]; exact Nat.mul_le_mul_right _ hb))
  obtain ⟨F,_,hf⟩ := pack
  obtain ⟨_,hne',he⟩ := hf 0
  refine ⟨(F 0).biUnion E,biUnion_subset.mpr fun j _ => hsub j,
    hne'.biUnion (fun l _ => hpos l (hne _)),?_⟩
  rw [sum_biUnion (show (↑(F 0) : Set L).PairwiseDisjoint E from fun _ _ _ _ h => hdis h)]
  exact hinj _ (H.sum_mem fun j _ => hmem j) (by rw [map_sum]; exact he)

theorem fractional_packets {p k n B D : ℕ} (hp : p.Prime) (hn : n = p^k)
    {η : ℝ} (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^2 * B ≤ n)
    (a : P → G) (π : G →+ ZMod n × ZMod n × ZMod n) (q : G →+ W)
    (hsmall : Nat.card (q.ker.map π) ≤ B*n) (hinj : ∀ x ∈ q.ker, π x = 0 → x = 0)
    (C : I → Finset P) (hd : Pairwise (Function.onFun Disjoint C)) (c : I → W)
    (hc : ∀ i, ∀ x ∈ C i, q (a x) = c i)
    (d : J → I → ℕ) (hne : ∀ j, ∃ i, 0 < d j i) (hz : ∀ j, ∑ i, d j i • c i = 0)
    (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (hs : ∀ i, (n:ℝ) * (∑ j, w j * d j i) ≤ (C i).card)
    (ht : (1+η)*n + Fintype.card J < (n:ℝ) * ∑ j, w j) :
    ∃ T ⊆ univ.biUnion C, T.Nonempty ∧ ∑ x ∈ T, a x = 0 := by
  apply fractional_packets_of_cancel hp hn hη hD hb a π q.ker hsmall hinj C hd (q ∘ a) _ c hc d hne hz w hw hs ht
  intro T _ hz'
  rw [AddMonoidHom.mem_ker,map_sum]
  exact hz'

end UniformCount
