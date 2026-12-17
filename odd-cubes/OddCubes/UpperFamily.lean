module

public import OddCubes.SetStabilizer

/-! A family of set stabilizers indexed by multiples of three up to n/2
and by positive integers avoiding a chosen finite list of prime divisors.
The latter need not be restricted to the first half. -/

@[expose] public section
open Equiv Finset
namespace OddCubes

/-- The selected sizes of invariant subsets. -/
def selected (n : ℕ) (P : Finset ℕ) : Finset ℕ :=
  ((Icc 1 (n / 6)).image (3 * ·) ∪
    ((range n).filter fun x => ∀ p ∈ P, ¬ p ∣ x)).filter fun x => 0 < x ∧ x < n

lemma selected_card (n : ℕ) (P : Finset ℕ) :
    (selected n P).card ≤ n / 6 + ((range n).filter fun x => ∀ p ∈ P, ¬ p ∣ x).card := by
  refine le_trans (card_filter_le ..) ((card_union_le ..).trans (Nat.add_le_add_right ?_ _))
  exact card_image_le.trans (by simp)

variable {n : ℕ} {P : Finset ℕ}

/-- This predicate avoids choosing any particular conjugator in advance. -/
def Covered (C : Finset (Subgroup (Perm (Fin n)))) (σ : Perm (Fin n)) : Prop :=
  ∃ H ∈ C, ∃ g : Perm (Fin n), g * σ * g⁻¹ ∈ H

theorem selected_family (n : ℕ) (P : Finset ℕ) :
    ∃ C : Finset (Subgroup (Perm (Fin n))), (∀ H ∈ C, H ≠ ⊤) ∧
      C.card ≤ (selected n P).card ∧
      ∀ σ : Perm (Fin n), ∀ a ≤ σ.partition.parts, a.sum ∈ selected n P → Covered C σ := by
  classical
  have ex (i : ↥(selected n P)) := set_group (n := n) (k := i.val)
    (mem_filter.mp i.property).2.1 (mem_filter.mp i.property).2.2
  choose H hh cover using ex
  refine ⟨univ.image H,?_,card_image_le.trans (by simp),?_⟩
  · intro K hk
    obtain ⟨i,_,rfl⟩ := mem_image.mp hk
    exact hh i
  · intro σ a ha h
    let i : ↥(selected n P) := ⟨a.sum,h⟩
    exact ⟨H i,mem_image_of_mem H (mem_univ i),cover i σ a ha rfl⟩

lemma selected_three {k : ℕ} (hk : 0 < k) (hl : 2*k ≤ n) (hd : 3 ∣ k) :
    k ∈ selected n P := by
  obtain ⟨d,rfl⟩ := hd
  exact mem_filter.mpr ⟨mem_union_left _ (mem_image.mpr
    ⟨d,mem_Icc.mpr ⟨by omega,by omega⟩,rfl⟩),hk,by omega⟩

lemma selected_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : a+b=n)
    (hp : ∀ p ∈ P, p ∣ n) :
    a ∈ selected n P ∨ ∃ p ∈ P, p ∣ a ∧ p ∣ b := by
  by_cases h : ∃ p ∈ P, p ∣ a
  · obtain ⟨p,hp',hd⟩ := h
    exact Or.inr ⟨p,hp',hd,(Nat.dvd_add_iff_right hd).mpr (he.symm ▸ hp p hp')⟩
  push Not at h
  exact Or.inl (mem_filter.mpr ⟨mem_union_right _
    (mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩),ha,by omega⟩)

lemma alternating_proper (hn : 5 ≤ n) : alternatingGroup (Fin n) ≠ ⊤ := by
  let x : Fin n := ⟨0,by omega⟩
  let y : Fin n := ⟨1,by omega⟩
  have h : x ≠ y := by simp [x,y]
  intro he
  have hx : swap x y ∈ alternatingGroup (Fin n) := by rw [he]; trivial
  rw [Perm.mem_alternatingGroup,Perm.sign_swap h] at hx
  exact absurd hx (by decide)

end OddCubes
