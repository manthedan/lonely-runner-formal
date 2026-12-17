module

public import Mathlib.Combinatorics.Additive.CauchyDavenport
public import Mathlib.Tactic

/-! Finite translation periods, their cosets and cardinal divisibility. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace CoprimeThirds.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The full stabilizer of a finite set under translations. -/
def period (S : Finset G) : Finset G :=
  univ.filter fun h => ∀ s ∈ S, s + h ∈ S

variable {S A B H J : Finset G} {a b x y : G}

@[simp] lemma mem_period : x ∈ period S ↔ ∀ s ∈ S, s + x ∈ S := by
  simp [period]

@[simp] lemma zero_period (S : Finset G) : 0 ∈ period S := by simp

omit [Fintype G] in
lemma extend (A : Finset G) (h : 0 ∈ H) : A ⊆ A + H := by
  intro a ha
  exact mem_add.mpr ⟨a, ha, 0, h, add_zero _⟩

lemma add_period (S : Finset G) : S + period S = S := by
  apply Subset.antisymm _ (extend S (zero_period S))
  exact add_subset_iff.mpr fun a ha b hb => mem_period.mp hb a ha

lemma period_add (hx : x ∈ period S) (hy : y ∈ period S) : x + y ∈ period S := by
  refine mem_period.mpr fun s hs => ?_
  rw [← add_assoc]
  exact mem_period.mp hy _ (mem_period.mp hx _ hs)

lemma period_neg (hx : x ∈ period S) : -x ∈ period S := by
  have e : S + {x} = S := eq_of_subset_of_card_le
    (add_subset_iff.mpr fun s hs t ht => (mem_singleton.mp ht).symm ▸ mem_period.mp hx s hs)
    (card_add_singleton S x).ge
  refine mem_period.mpr fun s hs => ?_
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (show s ∈ S + {x} by rwa [e])
  simpa [mem_singleton.mp hb, add_assoc] using ha

lemma period_sub (hx : x ∈ period S) (hy : y ∈ period S) : x - y ∈ period S := by
  rw [sub_eq_add_neg]
  exact period_add hx (period_neg hy)

lemma period_idem (S : Finset G) : period S + period S = period S :=
  Subset.antisymm (add_subset_iff.mpr fun _ h _ k => period_add h k)
    (extend _ (zero_period S))

lemma period_shift (S : Finset G) (x : G) : period (S + {x}) = period S := by
  ext h
  simp only [mem_period]
  constructor
  · intro hh s hs
    obtain ⟨t, ht, y, hy, he⟩ := mem_add.mp (hh _ (mem_add.mpr
      ⟨s, hs, x, mem_singleton_self _, rfl⟩))
    rw [mem_singleton.mp hy, add_right_comm s] at he
    rwa [← add_right_cancel he]
  · intro hh s hs
    obtain ⟨t, ht, y, hy, rfl⟩ := mem_add.mp hs
    exact mem_add.mpr ⟨_, hh t ht, y, hy, add_right_comm ..⟩

omit [Fintype G] in
lemma in_coset : x ∈ ({a} : Finset G) + H ↔ x - a ∈ H := by
  simp only [mem_add, mem_singleton, exists_eq_left]
  exact ⟨fun ⟨y, hy, he⟩ => by simpa [← he] using hy,
    fun hx => ⟨_, hx, by abel⟩⟩

lemma in_own (a : G) (S : Finset G) : a ∈ ({a} : Finset G) + period S :=
  extend _ (zero_period S) (mem_singleton_self _)

lemma coset_eq (h : b - a ∈ period S) :
    ({a} : Finset G) + period S = {b} + period S := by
  ext x
  rw [in_coset, in_coset]
  exact ⟨fun hx => by simpa using period_sub hx h,
    fun hx => by simpa using period_add hx h⟩

lemma coset_disjoint (h : ({a} : Finset G) + period S ≠ {b} + period S) :
    Disjoint (({a} : Finset G) + period S) ({b} + period S) := by
  refine disjoint_left.mpr fun x hx hy => h (coset_eq ?_)
  simpa using period_sub (in_coset.mp hx) (in_coset.mp hy)

/-- Cancellation of the period correction uses divisibility, even at small indices. -/
lemma period_dvd (h : period S ⊆ period A) : #(period S) ∣ #A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
    · simp
    let T := ({a} : Finset G) + period S
    have ht : T ⊆ A := by
      intro x hx
      simpa using mem_period.mp (h (in_coset.mp hx)) a ha
    have hi : A \ T ⊂ A := ⟨sdiff_subset, fun he =>
      (mem_sdiff.mp (he ha)).2 (in_own a S)⟩
    have hd := ih _ hi (by
      intro x hx
      refine mem_period.mpr fun y hy => mem_sdiff.mpr
        ⟨mem_period.mp (h hx) y (mem_sdiff.mp hy).1, fun hyx => (mem_sdiff.mp hy).2 ?_⟩
      apply in_coset.mpr
      convert period_sub (in_coset.mp hyx) hx using 1
      abel)
    rw [← card_sdiff_add_card_eq_card ht]
    exact dvd_add hd (by simp [T])

lemma dvd_thickening (A S : Finset G) : #(period S) ∣ #(A + period S) := by
  apply period_dvd
  intro x hx
  refine mem_period.mpr fun a ha => ?_
  obtain ⟨b, hb, y, hy, rfl⟩ := mem_add.mp ha
  exact mem_add.mpr ⟨b, hb, _, period_add hy hx, (add_assoc ..).symm⟩

end CoprimeThirds.Kneser
