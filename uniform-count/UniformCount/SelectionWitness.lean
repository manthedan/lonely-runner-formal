module

public import UniformCount.SupportedMoment
public import UniformCount.ParityCompression
public import UniformCount.Defs
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Linarith

/-! Two equivalent ways to track support: restrict the integer witness
to a nonempty subtype, or extend both functions by zero. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w t : I → ℝ} {z : I → ℤ}

def Witness (y : I → XYZ) (w t : I → ℝ) (z : I → ℤ) :=
  (∀ i, 0 ≤ t i ∧ (t i ≠ 0 → t i < w i) ∧ (t i = 0 → z i = 0)) ∧
  0 < ∑ i, t i ∧ ∀ j, ∑ i, t i * y i j = (eval y z j : ℝ)

def Trapped {q : ℕ} (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q)
    (A : Finset (ZMod q)) :=
  ∀ t z, Witness y w t z → eval c z ∈ A

theorem Witness.restrict (h : Witness y w t z) {q : ℕ} (c : I → ZMod q) :
    ∃ S : Finset I, S.Nonempty ∧ ∃ (u : S → ℤ) (s : S → ℝ),
      (∀ i, 0 < s i ∧ s i < w i) ∧
      (∀ j, ∑ i : S, s i * y i j = ↑(∑ i : S, u i * y i j : ℤ)) ∧
      (∑ i : S, u i • c i) = eval c z := by
  classical
  let S := univ.filter fun i => t i ≠ 0
  have outside (i) (hi : i ∉ S) : t i = 0 := by simpa [S] using hi
  have ne : S.Nonempty := by
    by_contra! he
    have hh := h.2.1
    rw [sum_eq_zero (fun i _ => outside i (by simp [he]))] at hh
    exact lt_irrefl _ hh
  refine ⟨S,ne,fun i => z i,fun i => t i,fun i => ?_,fun j => ?_,?_⟩
  · have hn := (mem_filter.mp i.property).2
    exact ⟨lt_of_le_of_ne (h.1 _).1 (Ne.symm hn),(h.1 _).2.1 hn⟩
  · have eq := h.2.2 j
    rw [eval_apply] at eq
    rw [sum_coe_sort S (fun i => t i * y i j),sum_coe_sort S (fun i => z i * y i j),
      sum_subset (subset_univ S) (fun i _ hi => by rw [outside i hi,zero_mul]),
      sum_subset (subset_univ S) (fun i _ hi => by rw [(h.1 i).2.2 (outside i hi),zero_mul])]
    exact eq
  rw [sum_coe_sort S (fun i => z i • c i)]
  exact sum_subset (subset_univ S) (fun i _ hi => by rw [(h.1 i).2.2 (outside i hi),zero_smul])

theorem Witness.extend [DecidableEq I] (S : Finset I) {s : S → ℝ} {u : S → ℤ}
    (h : Witness (fun i : S => y i) (fun i : S => w i) s u) {W : Type} [AddCommGroup W] (c : I → W) :
    ∃ t z, Witness y w t z ∧ eval c z = eval (fun i : S => c i) u := by
  let t (i) := if h : i ∈ S then s ⟨i,h⟩ else 0
  let z (i) := if h : i ∈ S then u ⟨i,h⟩ else 0
  have ts (i : S) : t i = s i := by simp [t]
  have zs (i : S) : z i = u i := by simp [z]
  have eq {G : Type} [AddCommGroup G] (v : I → G) :
      eval v z = eval (fun i : S => v i) u := by
    change ∑ i, z i • v i = ∑ i : S, u i • v i
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [z,hi]),← sum_coe_sort]
    simp only [zs]
  refine ⟨t,z,⟨fun i => ?_,?_,fun j => ?_⟩,eq c⟩
  · by_cases hi : i ∈ S
    · simpa [t,z,hi] using h.1 ⟨i,hi⟩
    simp [t,z,hi]
  · rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [t,hi]),← sum_coe_sort]
    simp only [ts]; exact h.2.1
  rw [eq,← sum_subset (subset_univ S) (fun i _ hi => by simp [t,hi]),← sum_coe_sort]
  simp only [ts]; exact h.2.2 j

theorem polynomial_witness (y : I → XYZ) (w : I → ℝ) (P : MvPolynomial (Fin 3) ℤ)
    (h0 : MvPolynomial.eval 0 P ≠ 0) (hm : 3+(P.totalDegree:ℝ) < ∑ i, w i) :
    ∃ t z, Witness y w t z ∧ MvPolynomial.eval (eval y z) P ≠ 0 := by
  classical
  obtain ⟨S,hs,z,t,ht,he,hP⟩ := supported_moment y w P h0 (by simpa using hm)
  let v (i : S) := y i
  have hw : Witness v (fun i : S => w i) t z := by
    refine ⟨fun i => ⟨(ht i).1.le,fun _ => (ht i).2,fun h => ((ht i).1.ne' h).elim⟩,
      sum_pos (fun i _ => (ht i).1) (univ_nonempty_iff.mpr hs.to_subtype),fun j => ?_⟩
    rw [eval_apply]; exact he j
  obtain ⟨s,u,hsu,hu⟩ := Witness.extend (y := y) (w := w) S hw y
  refine ⟨s,u,hsu,?_⟩
  rw [hu,show eval v z = (fun j => ∑ i : S, z i * y i j) from funext (eval_apply v z)]
  exact hP

theorem selection_one : Selection 1 := by
  intro I _ y w _ hm q _ c A hA _
  obtain ⟨t,z,h,_⟩ := polynomial_witness y w 1 (by simp) (by norm_num at hm ⊢; linarith)
  obtain ⟨S,hs,u,s,ht,he,_⟩ := h.restrict c
  exact ⟨S,hs,u,s,ht,he,by rw [card_eq_zero.mp (show A.card = 0 by omega)]; simp⟩

end UniformCount.Columns
