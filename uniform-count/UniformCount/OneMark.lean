module

public import UniformCount.SiteResidues
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Exclusion with one permitted nonzero mark. Normalize a prime
relation separately at each index and reflect the four sites. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

namespace SiteFrame

variable {v : Basis3} {p : ℕ} {b : Fin 4 → ℤ} {T : Fin 4 → I → ℝ} {Z : Fin 4 → I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

variable (C : Circuit y w v p b T Z)
include C

theorem Circuit.reflection_row (H : Tight y w c A) (i : Fin 4) :
    ∃ A : Fin 4 → ℤ, (∑ j, A j = p) ∧ A i = -1 ∧
      (∀ j, i ≠ j → 1 ≤ A j) ∧ ¬OpenCounts y w (fun m => ∑ j, ((A j:ℝ)/p)*T j m) := by
  let : Fact p.Prime := ⟨C.prime⟩
  let : NeZero p := ⟨C.prime.ne_zero⟩
  have hi : (b i:ZMod p) ≠ 0 := by
    intro e
    have hh := (C.residues H (one_ne_zero (α := ZMod p))).2 i
    simp [residue,e] at hh
  let r : ZMod p := -(b i:ZMod p)⁻¹
  have hr : r ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hi)
  obtain ⟨hs,hp⟩ := C.residues H hr
  have ri : residue b r i = p-1 := by
    let : Fact (1 < p) := ⟨C.prime.one_lt⟩
    unfold residue r
    rw [neg_mul,inv_mul_cancel₀ hi,ZMod.val_neg_of_ne_zero,ZMod.val_one]
  let A (j) := (residue b r j:ℤ)-(if i = j then (p:ℤ) else 0)
  have ht : ∑ j, A j = p := by simp [A,sum_sub_distrib,← Nat.cast_sum,hs]; ring
  have hd : A i = -1 := by simp [A,ri]; have := C.prime.one_lt; omega
  have hv j (h : i ≠ j) : A j = residue b r j := by simp [A,h]
  refine ⟨A,ht,hd,fun j h => by rw [hv j h]; exact_mod_cast hp j,C.excluded hr ?_ ht ?_⟩
  · intro j; simp [A,residue,apply_ite (Int.cast (R := ZMod p))]
  intro j
  by_cases e : i = j
  · subst j; simpa [hd] using C.prime.one_lt
  rw [hv j e,Int.natAbs_natCast]
  exact ZMod.val_lt _

theorem Circuit.impossible (H : Tight y w c A) : False := by
  choose A hs hd hp he using C.reflection_row H
  let B (i j) := (A i j:ℝ)/p
  have pos : 0 < (p:ℝ) := by exact_mod_cast C.prime.pos
  have h : Reflection.Rows B (1/p) := by
    refine ⟨one_div_pos.mpr pos,fun i => ?_,fun i => by simp [B,hd,neg_div],fun i j hij => ?_⟩
    · unfold B
      rw [← sum_div,← Int.cast_sum,hs,Int.cast_natCast,div_self pos.ne']
    exact div_le_div_of_nonneg_right (by exact_mod_cast hp i j hij) pos.le
  have nz i : b i ≠ 0 := by
    let : Fact p.Prime := ⟨C.prime⟩
    intro e
    have hh := (C.residues H (one_ne_zero (α := ZMod p))).2 i
    simp [residue,e] at hh
  obtain ⟨i,hi⟩ := H.reflect h C.wit C.interior (fun i j => C.distinct (nz i) (nz j))
  exact he i hi

end SiteFrame

variable {q : ℕ} {c : I → ZMod q}

theorem Tight.saturated {A : Finset (ZMod q)} (H : Tight y w c A) {t z}
    (ht : Witness y w t z) (hpos : ∀ i, 0 < t i) {v}
    (hv : SiteFrame.Best y w (eval y z) v) (g : I → ℤ)
    (fill : ∀ i, SiteFrame.proj v i (eval y g) ≠ 0 → SiteFrame.Site y w (v i+eval y z)) :
    ∃ b : Fin 3 → ℤ, (∑ i, b i • v i) = eval y g ∧
      ∀ i, b i ≠ 0 → SiteFrame.Site y w (v i+eval y z) := by
  by_contra h
  obtain ⟨p,b,T,Z,C⟩ := SiteFrame.circuit ht hpos hv g fill h
  exact C.impossible H

theorem Tight.spanned {A : Finset (ZMod q)} (H : Tight y w c A) {t z}
    (ht : Witness y w t z) (hpos : ∀ i, 0 < t i) : SiteFrame.Spanned y w (eval y z) := by
  obtain ⟨v,hv⟩ := SiteFrame.best y w (eval y z)
  exact ⟨v,H.saturated ht hpos hv z (fun _ => hv.filled H.mass)⟩

theorem Single.impossible {a : ZMod q} (H : Single y w c a) : False := by
  obtain ⟨t,z,ht,hpos⟩ := H.interior
  obtain ⟨v,b,e,hb⟩ := H.spanned ht hpos
  have rep (i) : ∃ u, eval y u = b i • v i ∧ eval c u = 0 := by
    by_cases hi : b i = 0
    · exact ⟨0,by simp [hi],map_zero _⟩
    obtain ⟨s,u,hu,he⟩ := hb i hi
    exact ⟨b i • (u-z),by rw [map_zsmul,map_sub,he,add_sub_cancel_right],
      by rw [map_zsmul,map_sub,H.mark hu,H.mark ht,sub_self,smul_zero]⟩
  choose u hy hc using rep
  have eq : eval y (∑ i, u i) = eval y z := by simp only [map_sum,hy,e]
  exact H.ha (by rw [← H.mark ht,← H.descends eq,map_sum]; simp [hc])

theorem critical_one : Critical 1 := by
  classical
  intro I _ y w hw hm q hq c A hA h0 ht _ _ _ hc _
  obtain ⟨E,u,d,_,hn,_,hv,hu,hm',_,htrap⟩ :=
    eight_failure (fun i => (hw i).1) hm (expensive_of_cost hm hc) ht
  obtain ⟨a,rfl⟩ := card_eq_one.mp hA
  exact (show Single (fun i : E => i.val) u d a from
    ⟨hv,Subtype.val_injective,hn,hu,hq,by simpa using hm',h0,htrap,by
      rw [card_singleton]; exact smaller_of_critical 1 (fun k hk hl => by omega)⟩).impossible

theorem selection_two : Selection 2 :=
  selection_of_critical (by decide) fun k hk hl => by
    rw [show k = 1 by omega]; exact critical_one

end UniformCount.Columns
