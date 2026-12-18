module

public import UniformCount.ShortSupport
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Inherited mass caps, with no restriction on the index of the
lattice generated on a line or plane. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

def Parallel (a b : XYZ) := ∀ j k, a j*b k = a k*b j

theorem cast_ne {p : ℕ} {x : ℤ} (hx : x ≠ 0) (hp : x.natAbs < p) :
    (x : ZMod p) ≠ 0 := by
  intro h
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h)
  rw [Int.natAbs_natCast] at hd
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hx) hd)

theorem cheap_line (a : XYZ) (ha : a ≠ 0) (hl : ∀ i, Parallel a (y i))
    (hm : 1 < ∑ i, w i) : CheapSupport y w := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  change a j ≠ 0 at hj
  apply cheap_from_prime y w 1 (a j).natAbs (by simpa using hm)
  intro p hp hb J _ f h
  let : Fact p.Prime := ⟨hp⟩
  let g (i : J) := (y (f i) j : ZMod p)
  obtain ⟨S,hS,he⟩ := exists_subset_card_eq (show p ≤ (univ : Finset J).card by simpa using h)
  obtain ⟨T,hT,hn,hz⟩ := force_of_card g S (by rw [ZMod.card,he])
  refine ⟨T,hn,(card_le_card hT).trans_eq he,fun k => ?_⟩
  apply mul_left_cancel₀ (cast_ne hj hb)
  rw [mul_zero,show (0:ZMod p) = (a k:ZMod p)*∑ i ∈ T, g i by rw [hz,mul_zero],mul_sum,mul_sum]
  exact sum_congr rfl fun i _ => by unfold g; rw [← Int.cast_mul,← Int.cast_mul,hl (f i) j k]

theorem cheap_plane (a : XYZ) (ha : a ≠ 0)
    (hl : ∀ i, ∑ j, a j*y i j = 0) (hm : 3 < ∑ i, w i) : CheapSupport y w := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ha
  change a j ≠ 0 at hj
  apply cheap_from_prime y w 3 (a j).natAbs (by simpa using hm)
  intro p hp hb J _ f h
  let : Fact p.Prime := ⟨hp⟩
  let g (i : J) (k : Fin 3) := (y (f i) k : ZMod p)
  obtain ⟨T,_,hne,h0,hc⟩ := plane_short hp (fun i => (g i (j.succAbove 0),g i (j.succAbove 1)))
    univ (by rw [card_univ]; omega)
  rw [Prod.ext_iff,Prod.fst_sum,Prod.snd_sum] at h0
  have hz (k) (hk : k ≠ j) : ∑ i ∈ T, g i k = 0 := by
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
    fin_cases l
    · exact h0.1
    exact h0.2
  refine ⟨T,hne,hc,fun k => ?_⟩
  by_cases e : k = j
  · subst k
    apply mul_left_cancel₀ (cast_ne hj hb)
    rw [mul_zero]
    calc
      _ = ∑ k, (a k:ZMod p)*∑ i ∈ T, g i k := by
        rw [sum_eq_single_of_mem j (mem_univ _) (fun k _ hk => by rw [hz k hk,mul_zero])]
      _ = 0 := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun i _ => ?_
        simpa only [g,Int.cast_sum,Int.cast_mul,Int.cast_zero] using
          congrArg (Int.cast (R := ZMod p)) (hl (f i))
  exact hz k e

theorem line_cap (h : ¬CheapSupport y w) (S : Finset I)
    (a : XYZ) (ha : a ≠ 0) (hl : ∀ i ∈ S, Parallel a (y i)) : ∑ i ∈ S, w i ≤ 1 := by
  classical
  by_contra! hm
  apply h
  exact CheapSupport.extend S (cheap_line _ ha (fun i => hl i i.property)
    (by rwa [sum_coe_sort]))

theorem plane_cap (h : ¬CheapSupport y w) (S : Finset I)
    (a : XYZ) (ha : a ≠ 0) (hl : ∀ i ∈ S, ∑ j, a j*y i j = 0) : ∑ i ∈ S, w i ≤ 3 := by
  classical
  by_contra! hm
  apply h
  exact CheapSupport.extend S (cheap_plane _ ha (fun i => hl i i.property)
    (by rwa [sum_coe_sort]))

end UniformCount.Columns
