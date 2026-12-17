module

public import RankThree.DensityBasis
public import RankThree.TopGeometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Growing subset sums on a short reserve in a plane. -/

@[expose] public section
namespace RankThree.Dense
open Finset Module
open scoped Classical

variable {ι G : Type} [DecidableEq ι] [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Sums supported on a set of positions, allowing the empty sum. -/
def sums (y : ι → G) (S : Finset ι) := S.powerset.image (fun I => ∑ i ∈ I, y i)

omit [Fintype G] [DecidableEq ι] in
theorem mem_sums (y : ι → G) (S : Finset ι) (a : G) :
    a ∈ sums y S ↔ ∃ I ⊆ S, ∑ i ∈ I, y i = a := by
  simp only [sums, mem_image, mem_powerset]

omit [Fintype G] in
private theorem grow (y : ι → G) (S : Finset ι) {i : ι} (hi : i ∉ S) :
    let Y := sums y S
    Y.card + (Y.filter fun a => a + y i ∉ Y).card ≤ (sums y (insert i S)).card := by
  intro Y
  let Z := Y.filter fun a => a + y i ∉ Y
  have hd : Disjoint Y (Z.image (· + y i)) := by
    apply disjoint_left.mpr
    intro a ha hz
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hb).2 ha
  change Y.card + Z.card ≤ _
  rw [← card_image_of_injective Z (add_left_injective (y i)), ← card_union_of_disjoint hd]
  apply card_le_card
  intro a ha
  rw [mem_sums]
  rcases mem_union.mp ha with h | h
  · obtain ⟨I, hI, he⟩ := (mem_sums y S _).mp h
    exact ⟨I, hI.trans (subset_insert _ _), he⟩
  · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
    obtain ⟨I, hI, rfl⟩ := (mem_sums y S _).mp (mem_filter.mp hb).1
    exact ⟨insert i I, insert_subset_insert i hI, by
      rw [sum_insert (fun h => hi (hI h)), add_comm]⟩

variable {p : ℕ} [Fact p.Prime] [Module (ZMod p) G]

omit [DecidableEq G] in
private theorem spanning (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hout : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      p ≤ (S.filter fun i => y i ∉ V).card)
    (T : Finset ι) (ht : T.card < p) :
    Submodule.span (ZMod p) (y '' ↑(S \ T)) = ⊤ := by
  by_contra hne
  obtain ⟨l, hl, hl'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr hne) inferInstance
  have hle : S.filter (fun i => y i ∉ l.ker) ⊆ T := by
    intro i hi
    obtain ⟨his, hil⟩ := mem_filter.mp hi
    by_contra hit
    apply hil
    rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ZMod p), ← hl']
    exact Submodule.mem_map.mpr ⟨y i, Submodule.subset_span
      ⟨i, mem_sdiff.mpr ⟨his, hit⟩, rfl⟩, rfl⟩
  have := (hout l.ker (plane_kernel hd l hl)).trans (card_le_card hle)
  omega

private theorem increment {x a b t : ℕ} (hx : 1 ≤ x) (ht : 18*t ≤ x)
    (ha : x^2 ≤ 20000*a) (hb : a ≤ 6*t*b) : (x+1)^2 ≤ 20000*(a+b) := by
  have h₁ : 3*x ≤ 20000*b := by
    apply Nat.le_of_mul_le_mul_left _ hx
    calc
      x*(3*x) = 3*x^2 := by ring
      _ ≤ 3*(20000*(6*t*b)) := Nat.mul_le_mul_left _ (ha.trans (Nat.mul_le_mul_left _ hb))
      _ = (18*t)*(20000*b) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ ht
  nlinarith

/-- Find a reserve of at most p/16 positions whose subset sums have
positive absolute density, avoiding a prescribed short set of positions. -/
theorem reserve (hd : finrank (ZMod p) G = 2) (S : Finset ι) (y : ι → G)
    (hout : ∀ V : Submodule (ZMod p) G, finrank (ZMod p) V = 1 →
      p ≤ (S.filter fun i => y i ∉ V).card)
    (X : Finset ι) (hx : X.card ≤ p/2) :
    ∃ T ⊆ S \ X, T.card ≤ p/16 ∧ Fintype.card G ≤ 10^15 * (sums y T).card := by
  have hp := (Fact.out : p.Prime).two_le
  have aux (m : ℕ) (hm : m ≤ p/16) : ∃ T ⊆ S \ X, T.card ≤ m ∧
      (m+100)^2 ≤ 20000*(sums y T).card := by
    induction m with
    | zero =>
      refine ⟨∅, empty_subset _, by simp, ?_⟩
      simp [sums]
    | succ m ih =>
      obtain ⟨T,hT,hc,hs⟩ := ih (by omega)
      let Y := sums y T
      change (m+100)^2 ≤ 20000*Y.card at hs
      by_cases hn : (m+1+100)^2 ≤ 20000*Y.card
      · exact ⟨T,hT,by omega,hn⟩
      let t := m/100 + 2
      have hsize : 2*Y.card < t ^ finrank (ZMod p) G := by
        rw [hd]
        have hh := Nat.pow_le_pow_left (show m+1+100 ≤ 100*t by unfold t; omega) 2
        rw [mul_pow] at hh
        omega
      have hY : Y.Nonempty := ⟨0, (mem_sums y T _).mpr ⟨∅, empty_subset _, sum_empty⟩⟩
      obtain ⟨_, ⟨i, hi, rfl⟩, hg⟩ := spanning_growth (hd.trans_le (by decide))
        (show t ≤ p by unfold t; omega) Y hY hsize _
        (spanning hd S y hout (X ∪ T) (lt_of_le_of_lt (card_union_le X T) (by omega)))
      obtain ⟨his, hit⟩ := mem_sdiff.mp hi
      have hiT : i ∉ T := fun h => hit (mem_union_right X h)
      refine ⟨insert i T, insert_subset (mem_sdiff.mpr ⟨his, fun h => hit (mem_union_left T h)⟩)
        hT, (card_insert_le _ _).trans (by omega), ?_⟩
      rw [show m.succ+100 = m+100+1 by omega]
      exact (increment (by omega) (by unfold t; omega) hs hg.le).trans
        (Nat.mul_le_mul_left _ (grow y T hiT))
  obtain ⟨T,hs,hc,hn⟩ := aux (p/16) le_rfl
  refine ⟨T,hs,hc,?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hd]
  have hh := Nat.pow_le_pow_left (show p ≤ 16*(p/16+100) by omega) 2
  rw [mul_pow] at hh
  omega

end RankThree.Dense
