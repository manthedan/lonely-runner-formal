module

public import CoprimeThirds.CoverLower

/-! # Two equal short cycles and one long cycle

The short cycles supply a small fixed set for powers of the permutation.
The long cycle gives many distinct images of every other point.
-/

@[expose] public section

namespace CoprimeThirds.Forced
open Equiv Equiv.Perm Finset MulAction

variable {n r : ℕ} {σ : Perm (Fin n)} {S : Finset (Fin n)}

/-- The permutation cycles through S, and its r-th power fixes the complement. -/
structure Rotation (σ : Perm (Fin n)) (S : Finset (Fin n)) (r : ℕ) : Prop where
  size : #S = n - 2*r
  cycle : σ.IsCycleOn S
  fixes : ∀ x ∉ S, (σ ^ r) x = x
  period : r ∣ orderOf σ

lemma rotation (hr : 2 ≤ r) (hn : 2*r+2 ≤ n)
    (h : σ.partition.parts = {n - 2*r,r,r}) : ∃ S, Rotation σ S r := by
  have hl : 2 ≤ n - 2*r := by omega
  have ht : σ.cycleType = {n - 2*r,r,r} := by
    rw [← filter_parts_partition_eq_cycleType,h]
    exact Multiset.filter_eq_self.mpr (by simp [hl,hr])
  have hd := dvd_of_mem_cycleType (σ := σ) (n := r) (by rw [ht]; simp)
  obtain ⟨c,t,rfl,hct,hc,hs⟩ := mem_cycleType_iff.mp
    (show n - 2*r ∈ σ.cycleType by rw [ht]; simp)
  have ht' : t.cycleType = {r,r} := by
    rw [hct.cycleType_mul,hc.cycleType,hs,Multiset.singleton_add] at ht
    exact (Multiset.cons_inj_right _).mp ht
  have hp : t ^ r = 1 := by
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, ht', Multiset.lcm_dvd]
    simp
  refine ⟨c.supportFinset,hs,?_,?_,hd⟩
  · apply isCycleOn_supportFinset_of_mem_cycleFactorsFinset
    refine mem_cycleFactorsFinset_iff.mpr ⟨hc, fun x hx => ?_⟩
    rw [Perm.mul_apply,(hct x).resolve_left (mem_supportFinset_iff.mp hx)]
  · intro x hx
    rw [hct.commute.mul_pow,hp,mul_one]
    exact pow_apply_eq_self_of_apply_eq_self (notMem_supportFinset_iff.mp hx) _

lemma Rotation.fixed (h : Rotation σ S r) {x : Fin n} (hx : x ∉ S) (k : ℕ) :
    (σ ^ (r*k)) x = x := by
  rw [pow_mul]
  exact pow_apply_eq_self_of_apply_eq_self (h.fixes _ hx) _

lemma Rotation.inj (h : Rotation σ S r) (hr : 0 < r) {x : Fin n} (hx : x ∈ S)
    {m : ℕ} (hm : r*m ≤ #S) :
    Set.InjOn (fun k : ℕ => (σ ^ (r*k)) x) (range m) := by
  intro a ha b hb he
  exact Nat.eq_of_mul_eq_mul_left hr (((h.cycle.pow_apply_eq_pow_apply hx).mp he).eq_of_lt_of_lt
    ((Nat.mul_lt_mul_of_pos_left (mem_range.mp ha) hr).trans_le hm)
    ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hb) hr).trans_le hm))

lemma Rotation.small (h : Rotation σ S 6) (ho : Odd n) (hn : 12 ≤ n) :
    (σ ^ #S).supportFinset.Nonempty ∧ #((σ ^ #S).supportFinset) ≤ 12 := by
  constructor
  · rw [← ne_empty_iff_nonempty,ne_eq,supportFinset_eq_empty_iff]
    intro he
    have he' := h.period.trans (orderOf_dvd_of_pow_eq_one he)
    rw [h.size] at he'
    rw [Nat.odd_iff] at ho
    omega
  · have hs : (σ ^ #S).supportFinset ⊆ Sᶜ := by
      intro x hx
      exact mem_compl.mpr fun h' => (mem_supportFinset_iff.mp hx) (h.cycle.pow_card_apply h')
    apply (card_le_card hs).trans
    rw [card_compl,Fintype.card_fin,h.size]
    omega

end CoprimeThirds.Forced
