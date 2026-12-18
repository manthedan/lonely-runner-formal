module

public import UniformCount.Incidence
public import UniformCount.RowSize
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-! Groups (2) for the planar stage. The column lattice need not be
primitive. Its image in an exponent-n quotient has order at most n². -/

public section
namespace UniformCount.Columns
open Finset Module

variable {n k : ℕ} [NeZero n] {G : Type} [AddCommGroup G]

theorem lattice_image (M : AddSubgroup (Fin k → ℤ)) (f : M →+ G)
    (hn : ∀ g : G, n • g = 0) : Nat.card f.range ≤ n^k := by
  classical
  let L := M.toIntSubmodule
  let r := finrank ℤ L
  have hr : r ≤ k := L.finrank_le.trans (by simp)
  let e := Module.finBasis ℤ L
  let h : L →+ f.range := f.rangeRestrict
  let a (i : Fin r) := h (e i)
  have ha (i : Fin r) : n • a i = 0 := Subtype.ext (hn _)
  let u (i : Fin r) := ZMod.lift n (A := f.range)
    ⟨zmultiplesHom _ (a i),by change (n:ℤ) • a i = 0; rw [natCast_zsmul,ha]⟩
  let g (x : Fin r → ZMod n) := ∑ i, u i (x i)
  have hg : Function.Surjective g := by
    intro x
    obtain ⟨v,hv⟩ := f.rangeRestrict_surjective x
    let z := e.repr v
    refine ⟨fun i => (z i : ZMod n),?_⟩
    have he : ∑ i, z i • a i = x := by
      change ∑ i, z i • h (e i) = x
      simp_rw [← map_zsmul,← map_sum]
      exact (congrArg h (e.sum_repr v)).trans hv
    apply Eq.trans _ he
    apply sum_congr rfl
    intro i _
    unfold u
    rw [ZMod.lift_coe]; rfl
  have h := Nat.card_le_card_of_surjective g hg
  rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod] at h
  exact h.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne n)) hr)

theorem plane_volume {I P : Type} [Fintype I] [DecidableEq P] {D : ℕ}
    (S : Finset P) (v : P → Row.Cube n) (y : I → Fin 2 → ℤ)
    (K : AddSubgroup (Row.Cube n)) (f : (eval y).range →+ Row.Cube n ⧸ K)
    (h : ∀ p ∈ S, QuotientAddGroup.mk' K (v p) ∈ f.range)
    (hd : n^3 < D * Nat.card (AddSubgroup.closure (↑(S.image v) : Set (Row.Cube n)))) :
    n < D * Nat.card K := by
  let q := QuotientAddGroup.mk' K
  let U := AddSubgroup.closure (↑(S.image v) : Set (Row.Cube n))
  have hsub : U ≤ f.range.comap q := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact h p hp
  have hle := Row.map_bound q U f.range (fun _ hx => hsub hx)
  rw [show q.ker = K from QuotientAddGroup.ker_mk' _] at hle
  have hf : Nat.card f.range ≤ n^2 := lattice_image _ f (by
    intro x
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective K x
    rw [← map_nsmul,Row.kills,map_zero])
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (n^2))
  rw [← pow_succ',mul_assoc]
  exact hd.trans_le (Nat.mul_le_mul_left D (hle.trans (Nat.mul_le_mul_left _ hf)))


/-- The same endpoint bound works simultaneously on every surviving
sublist. Here F is the combined pair of rows and l reduces the bounded
integer labels. The lower bound applies to the projected exchange group
even when exchanges are first formed in the extension. -/
theorem plane_span {I : Type} [Fintype I] (y : I → Fin 2 → ℤ) :
    ∃ R : ℕ, 2 ≤ R ∧ ∀ (P G W : Type) [DecidableEq P] [AddCommGroup G] [AddCommGroup W]
      (n D : ℕ) [NeZero n] (a : P → G) (π : G →+ Row.Cube n)
      (F : Row.Cube n →+ W) (l : (Fin 2 → ℤ) →+ W) (S : Finset P)
      (tag : P → I) [DecidableEq I], (∀ i, R ≤ (S.filter fun p => tag p = i).card) →
      (∀ p ∈ S, F (π (a p)) = l (y (tag p))) →
      n^3 < D * Nat.card (AddSubgroup.closure (↑(S.image (π ∘ a)) : Set (Row.Cube n))) →
      let K := (spanMoves S a (y ∘ tag) R).map π
      n < D * Nat.card K ∧ K ≤ F.ker := by
  obtain ⟨R,hR,c,_,h⟩ := projected y
  refine ⟨R,hR,?_⟩
  intro P G W _ _ _ n D _ a π F l S tag _ hs hv hd K
  let H := spanMoves S a (y ∘ tag) R
  have sub := span_le S a (y ∘ tag) R (F.comp π) l hv
  have hK : K ≤ F.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact sub hx
  obtain ⟨f,hf⟩ := h P G S tag a hs
  let q := (QuotientAddGroup.mk' K).comp π
  have hle : H ≤ q.ker := fun x hx => (QuotientAddGroup.eq_zero_iff (π x)).mpr ⟨x,hx,rfl⟩
  let g := QuotientAddGroup.lift H q hle
  refine ⟨plane_volume S (π ∘ a) y K (g.comp f) ?_ hd,hK⟩
  intro p hp
  exact ⟨c (tag p),by rw [AddMonoidHom.comp_apply,hf p hp]; rfl⟩

end UniformCount.Columns
