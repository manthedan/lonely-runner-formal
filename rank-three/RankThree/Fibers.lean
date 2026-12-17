module

public import RankThree.LongLine
import Mathlib.Tactic.Ring

/-! Encode the two lists by opposite scalar fibers. A bounded modular
identity on a rectangle of four compatible sets is exact over ℤ. -/

@[expose] public section
namespace RankThree
open Finset
variable {ι : Type} [DecidableEq ι] {p q : ℕ} [Fact p.Prime]
  {S T : Finset ι} {a : ι → ZMod p} {c : ι → ZMod (p*q)}
  {f : Finset ι → ℤ} {M : ℤ}

def targets (T : Finset ι) (P : Finset ι → Prop) [DecidablePred P]
    (a : ι → ZMod p) : Finset (ZMod p) :=
  (T.powerset.filter P).image fun J => -(∑ i ∈ J, a i)

variable {P : Finset ι → Prop} [DecidablePred P]

omit [DecidableEq ι] in
theorem mem_targets {z : ZMod p} :
    z ∈ targets T P a ↔ ∃ J ⊆ T, P J ∧ -(∑ i ∈ J, a i) = z := by
  simp [targets, and_assoc]

structure Fibers (S T : Finset ι) (P : Finset ι → Prop) (a : ι → ZMod p)
    (c : ι → ZMod (p*q)) (f : Finset ι → ℤ) (M : ℤ) : Prop where
  disj : Disjoint S T
  size : 4*M < ((p*q : ℕ) : ℤ)
  cover : ∀ t, ∃ I ⊆ S, ∑ i ∈ I, a i = t
  compat : ∀ I ⊆ S, ∀ J ⊆ T, P J → (∑ i ∈ I, a i) = -(∑ i ∈ J, a i) →
    |f (I ∪ J)| ≤ M ∧ (f (I ∪ J) : ZMod (p*q)) = (∑ i ∈ I, c i) + ∑ i ∈ J, c i

theorem Fibers.target_labels (h : Fibers S T P a c f M) :
    ∃ b : ZMod p → ZMod (p*q), ∀ I ⊆ S, (∑ i ∈ I, a i) ∈ targets T P a →
      ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod (p*q)) = (∑ i ∈ I, c i) - b (∑ i ∈ I, a i) := by
  have ex (t : ZMod p) : ∃ J : Finset ι, t ∈ targets T P a →
      J ⊆ T ∧ P J ∧ -(∑ i ∈ J, a i) = t := by
    by_cases ht : t ∈ targets T P a
    · obtain ⟨J,hj,hp,he⟩ := mem_targets.mp ht
      exact ⟨J, fun _ => ⟨hj,hp,he⟩⟩
    exact ⟨∅, fun h' => (ht h').elim⟩
  choose R hr using ex
  refine ⟨fun t => -(∑ i ∈ R t, c i), ?_⟩
  intro I hi ht
  obtain ⟨hj,hp,he⟩ := hr _ ht
  simpa only [sub_neg_eq_add] using
    (show ∃ z : ℤ, |z| ≤ M ∧ (z : ZMod (p*q)) =
      (∑ i ∈ I, c i) + ∑ i ∈ R (∑ i ∈ I, a i), c i from
      ⟨_, h.compat _ hi _ hj hp he.symm⟩)

theorem Fibers.factor (h : Fibers S T P a c f M)
    (x : ι → ℤ) (χ : ZMod p →+ ZMod (p*q))
    (hx : ∀ i ∈ S, (x i : ZMod (p*q)) = c i - χ (a i)) :
    ∃ (g r : Finset ι → ℤ), (∀ J ⊆ T, P J →
      (g J : ZMod (p*q)) = ∑ i ∈ J, (c i - χ (a i))) ∧
      ∀ I ⊆ S, ∀ J ⊆ T, P J → (∑ i ∈ I, a i) = -(∑ i ∈ J, a i) →
        f (I ∪ J) = (∑ i ∈ I, x i) + g J + p*r I := by
  choose U hu eu using h.cover
  let B (J : Finset ι) := U (-(∑ i ∈ J, a i))
  let g (J : Finset ι) := f (B J ∪ J) - ∑ i ∈ B J, x i
  have gh (J : Finset ι) (hj : J ⊆ T) (hp : P J) :
      (g J : ZMod (p*q)) = ∑ i ∈ J, (c i - χ (a i)) := by
    unfold g B
    rw [Int.cast_sub, (h.compat _ (hu _) J hj hp (eu _)).2, Int.cast_sum,
      sum_congr rfl (fun i hi => hx i (hu _ hi)), sum_sub_distrib, sum_sub_distrib,
      ← map_sum, ← map_sum, eu, map_neg]
    ring
  have ex (I : Finset ι) : ∃ r : ℤ, I ⊆ S → ∀ J ⊆ T, P J →
      (∑ i ∈ I, a i) = -(∑ i ∈ J, a i) →
      f (I ∪ J) = (∑ i ∈ I, x i) + g J + p*r := by
    by_cases ok : I ⊆ S ∧ (∑ i ∈ I, a i) ∈ targets T P a
    · obtain ⟨K,hk,pk,ek⟩ := mem_targets.mp ok.2
      have hz : ((f (I ∪ K) - ((∑ i ∈ I, x i) + g K) : ℤ) : ZMod (p*q)) = 0 := by
        rw [Int.cast_sub, Int.cast_add, (h.compat _ ok.1 _ hk pk ek.symm).2,
          Int.cast_sum, sum_congr rfl (fun i hi => hx i (ok.1 hi)), gh K hk pk,
          sum_sub_distrib, sum_sub_distrib, ← map_sum, ← map_sum, ← ek, map_neg]
        ring
      have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub 0
        (f (I ∪ K) - ((∑ i ∈ I, x i) + g K)) (p*q)).mp (by rw [Int.cast_zero]; exact hz.symm)
      rw [sub_zero, Nat.cast_mul] at hdiv
      obtain ⟨r, er⟩ := (dvd_mul_right (p : ℤ) (q : ℤ)).trans hdiv
      refine ⟨r, ?_⟩
      intro hi J hj pj ej
      let L := U (∑ i ∈ I, a i)
      obtain ⟨a₁,e₁⟩ := h.compat I hi J hj pj ej
      obtain ⟨a₂,e₂⟩ := h.compat I hi K hk pk ek.symm
      obtain ⟨a₃,e₃⟩ := h.compat L (hu _) J hj pj ((eu _).trans ej)
      obtain ⟨a₄,e₄⟩ := h.compat L (hu _) K hk pk ((eu _).trans ek.symm)
      have eq : f (I ∪ J) - f (L ∪ J) = f (I ∪ K) - f (L ∪ K) := by
        apply small_unique (e := p*q) (M := 2*M) (by have := h.size; omega)
          ((abs_sub _ _).trans (by omega)) ((abs_sub _ _).trans (by omega))
        rw [Int.cast_sub, Int.cast_sub, e₁, e₂, e₃, e₄]
        ring
      have hB : B J = L := congrArg U ej.symm
      have hK : B K = L := congrArg U ek
      unfold g at er ⊢
      rw [hB]
      rw [hK] at er
      omega
    exact ⟨0, fun hi J hj pj ej => (ok ⟨hi, mem_targets.mpr ⟨J,hj,pj,ej.symm⟩⟩).elim⟩
  choose r hr using ex
  exact ⟨g, r, gh, hr⟩

end RankThree
