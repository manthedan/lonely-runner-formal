module

public import UniformCount.PoolGrowth
public import UniformCount.ProjectionBudget
import Mathlib.Tactic.Positivity

/-! In dimension zero a covering pool directly contradicts the absence
of short zeros: cancel one unused position with a subset of the pool. -/

public section
namespace UniformCount
open Finset

variable {I V : Type} [DecidableEq I] [AddCommGroup V] [Finite V] [DecidableEq V]
  {n k C F J r B : ℕ}

/-- One attempt, with losses charged against the length of the input S. -/
theorem first_test [NeZero n] (hn : ∀ x : V, n • x = 0)
    (hJ : 1 ≤ J) (hF : 1 ≤ F) (hk : 4*k*F < n) (hk' : k/200+2 ≤ n)
    (hc : n^3*(200^3*(2*J)) ≤ C*(k+200)^3)
    (hr : 0 < r) (hC : C*(4*r*F) < k) (hB : n ≤ B*r)
    (v : I → V) (H : AddSubgroup V) (hH : Nat.card H ≤ n^3)
    (S : Finset I) (hs : ∀ i ∈ S, v i ∈ H) (hsize : 2*n ≤ S.card)
    (hfree : ∀ t ⊆ S, t.Nonempty → ∑ i ∈ t, v i = 0 → n < t.card)
    (hdense : ∀ U ⊆ S, S.card ≤ U.card+4*k →
      n^3 ≤ J * Nat.card (AddSubgroup.closure (↑(U.image v) : Set V))) :
    ∃ U ⊆ S, F*(S.card-U.card) ≤ 2*S.card ∧
      ((∃ K : AddSubgroup V, 2 * Nat.card K ≤ Nat.card H ∧ ∀ i ∈ U, v i ∈ K) ∨
       ∃ f : V →+ ZMod n, n ≤ B * Nat.card f.range ∧
         ∀ i ∈ U, ∃ t : ℤ, f (v i) = t ∧ t.natAbs ≤ B) := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let a (i) : H := if h : v i ∈ H then ⟨v i, h⟩ else 0
  have ha (i) (hi : i ∈ S) : H.subtype (a i) = v i := by simp [a, hs i hi]
  have hcost : 4*k ≤ n := (Nat.le_mul_of_pos_right _ hF).trans hk.le
  have hn' : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg (T : Finset I) (ht : T ⊆ S) (ht' : T.card ≤ 4*k) :
      (S \ T).Nonempty ∧ (1*n)^3 ≤ J *
        Nat.card (AddSubgroup.closure (↑((S \ T).image a) : Set H)) := by
    have hcard := card_sdiff_add_card_eq_card ht
    refine ⟨card_pos.mp (by omega), ?_⟩
    let K := AddSubgroup.closure (↑((S \ T).image a) : Set H)
    have hle : AddSubgroup.closure (↑((S \ T).image v) : Set V) ≤ K.map H.subtype := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact ⟨a i,AddSubgroup.subset_closure (mem_image.mpr ⟨i,hi,rfl⟩),ha i (mem_sdiff.mp hi).1⟩
    have hsub := AddSubgroup.card_le_of_le hle
    rw [AddSubgroup.card_map_of_injective H.subtype_injective] at hsub
    rw [one_mul]
    exact (hdense (S \ T) sdiff_subset (by omega)).trans (Nat.mul_le_mul_left _ hsub)
  have hcg : Fintype.card H * (200^3*(2*J)) ≤ C*(k+200)^3 :=
    (Nat.mul_le_mul_right _ ((Nat.card_eq_fintype_card (α := H)).symm.le.trans hH)).trans hc
  rcases pool_test (b := 1) Nat.one_pos hn H.subtype
      (fun x hx => by rw [one_smul]; exact Subtype.ext hx)
      (le_rfl : 3 ≤ 3) hJ (by rwa [one_mul]) hcg hr hF hC a (· ⊆ S) (fun T => S \ T)
      (empty_subset _) (fun T ht _ i hi =>
        ⟨(mem_sdiff.mp hi).2,insert_subset (mem_sdiff.mp hi).1 ht⟩)
      hg (fun _ _ => 1) (by intros; exact zero_lt_one) with
    ⟨T,ht,ht',cover⟩ | ⟨T,ht,ht',U,hu,hl,halt⟩
  · obtain ⟨i,hi⟩ := (hg T ht ht').1
    obtain ⟨t,hts,he⟩ := mem_image.mp (cover (-a i))
    have hsub := mem_powerset.mp hts
    have hne : i ∉ t := fun h => (mem_sdiff.mp hi).2 (hsub h)
    have hst := insert_subset (mem_sdiff.mp hi).1 (hsub.trans ht)
    have hz : ∑ j ∈ insert i t, v j = 0 := by
      rw [sum_congr rfl (fun j hj => (ha j (hst hj)).symm), ← map_sum, sum_insert hne,
        he, add_neg_cancel, map_zero]
    have hlt := hfree _ hst (insert_nonempty ..) hz
    rw [card_insert_of_notMem hne] at hlt
    have := card_le_card hsub
    have : 4*k < n := (Nat.le_mul_of_pos_right _ hF).trans_lt hk
    omega
  · have hsub : U ⊆ S := hu.trans sdiff_subset
    refine ⟨U,hsub,?_,?_⟩
    · simp only [sum_const, nsmul_eq_mul, mul_one] at hl
      have hnat : F*((S \ T) \ U).card < (S \ T).card := by exact_mod_cast hl
      have h₁ := card_sdiff_add_card_eq_card ht
      have h₂ := card_sdiff_add_card_eq_card hu
      rw [show S.card-U.card = T.card + ((S \ T) \ U).card by omega, Nat.mul_add]
      have hmul := (Nat.mul_le_mul_right F ht').trans hk.le
      rw [mul_comm F T.card]
      omega
    rcases halt with ⟨K,hK,hmem⟩ | ⟨f,hf,he⟩
    · exact Or.inl ⟨K.map H.subtype, by rwa [AddSubgroup.card_map_of_injective H.subtype_injective],
        fun i hi => ⟨_,hmem i hi,ha _ (hsub hi)⟩⟩
    rw [one_mul] at hf
    have hle : (f.comp H.subtype).range ≤ f.range := by
      rintro _ ⟨x,rfl⟩; exact ⟨x,rfl⟩
    refine Or.inr ⟨f,hB.trans (Nat.mul_le_mul_left _ (hf.trans (AddSubgroup.card_le_of_le hle))),?_⟩
    intro i hi
    obtain ⟨t,ht,ht'⟩ := he i hi
    rw [one_mul] at ht'
    exact ⟨t,by rw [← ha _ (hsub hi),ht],Nat.le_of_mul_le_mul_left
      (ht'.trans (by rw [mul_comm r B]; exact hB)) hr⟩

end UniformCount
