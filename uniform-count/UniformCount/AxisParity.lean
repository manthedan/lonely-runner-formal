module

public import UniformCount.AxisCut
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Count directions in a plane through the axis by parity. Include
the axis itself as a fourth possible direction. Every mixed chord is
interior when the original counts are not confined to this plane. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w t : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {p r : Point}

theorem Tight.plane_chords (H : Tight y w c A) (z : J → I → ℤ) (s : J → I → ℝ)
    (hs : ∀ j, HullPoint y (z j) (s j)) (hn : ∀ j, eval y (z j) ≠ 0)
    (n : XYZ) (hn' : n ≠ 0) (hp : ∀ j, ∑ l, n l*eval y (z j) l = 0)
    (pair : ∀ a b, a ≠ b → ∃ i j, i ≠ j ∧ 0 < s a i+s b i ∧ 0 < s a j+s b j)
    (edge : ∀ a b, a ≠ b → ∀ F, Cut y F → (∀ i, 0 < s a i → F i = 0) →
      (∀ i, 0 < s b i → F i = 0) → False) : Fintype.card J ≤ 3 := by
  classical
  let v j := eval y (z j)
  obtain ⟨g,hg⟩ := colors_plane (y := v) n hn' hp
  choose d hd h0 using fun j => hg.ray j (hn j)
  choose f hf hf' e using hd
  have inj : Function.Injective (g ∘ d) := by
    intro a b he
    by_contra hne
    obtain ⟨x,hx⟩ := hg.2 _ _ he
    let u i := (f a*s a i+f b*s b i)/2
    have fit i : 0 ≤ u i := div_nonneg (add_nonneg (mul_nonneg (hf _).le ((hs a).1 i))
      (mul_nonneg (hf _).le ((hs b).1 i))) (by norm_num)
    have pos1 i (h : 0 < s a i) : 0 < u i := half_pos (add_pos_of_pos_of_nonneg
      (mul_pos (hf _) h) (mul_nonneg (hf _).le ((hs b).1 i)))
    have pos2 i (h : 0 < s b i) : 0 < u i := half_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (hf _).le ((hs a).1 i)) (mul_pos (hf _) h))
    have pos i (hi : 0 < s a i+s b i) : 0 < u i := by
      by_cases h : 0 < s a i
      · exact pos1 i h
      exact pos2 i (by linarith)
    have hp' : HullPoint y (eval z x) u := by
      refine ⟨fit,?_,fun l => ?_⟩
      · unfold u; rw [← sum_div,sum_add_distrib,← mul_sum,← mul_sum]
        linarith [mul_le_of_le_one_right (hf a).le (hs a).2.1,
          mul_le_of_le_one_right (hf b).le (hs b).2.1,hf' a,hf' b]
      have eq : eval y (eval z x) = eval v x := by
        change eval y (∑ j, x j • z j) = ∑ j, x j • v j
        simp only [map_sum,map_zsmul,v]
      have hh : 2*(eval v x l:ℝ) = eval v (d a) l+(eval v (d b) l:ℝ) := by exact_mod_cast hx l
      rw [e,e] at hh
      simp only [u,div_mul_eq_mul_div,add_mul,mul_assoc,← sum_div,sum_add_distrib,
        ← mul_sum,(hs a).2.2,(hs b).2.2,eq]
      unfold v at hh; linarith
    have hu : InteriorCounts y u := interior_of_cuts fit fun F h h' =>
      edge a b hne F h (fun i hi => h' i (pos1 i hi)) (fun i hi => h' i (pos2 i hi))
    have hv := H.hv _ (hu.available hp') u fit hp'.2.1 hp'.2.2
    obtain ⟨i,j,hij,hi,hj⟩ := pair a b hne
    exact hij (H.hi ((hv i (pos i hi)).trans (hv j (pos j hj)).symm))
  have sub : univ.image (g ∘ d) ⊆ (univ : Finset (ParityVector 2)).erase 0 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨h0 i,mem_univ _⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,card_erase_of_mem (mem_univ _),card_univ] at le
  simpa [ParityVector,Fintype.card_fun,ZMod.card] using le

namespace AxisBasis
variable (B : AxisBasis y)

def side (p : Point) := (B.plane p).filter fun i => B.v i ≠ 0

@[simp] theorem mem_side (p : Point) (i) : i ∈ B.side p ↔ i ∈ B.plane p ∧ B.v i ≠ 0 :=
  mem_filter

theorem few_side (H : Tight y w c A) (ht : HullPoint y B.e t)
    (h : Center.Frame p r) (ht' : ¬Confined (B.plane p) t) : (B.side p).card ≤ 2 := by
  classical
  by_cases small : (B.side p).card = 0
  · omega
  obtain ⟨i,hsi⟩ := card_pos.mp (Nat.pos_of_ne_zero small)
  obtain ⟨hi,ni⟩ := (B.mem_side p i).mp hsi
  have out := ht'
  unfold Confined at out; push Not at out
  obtain ⟨l,hl,hl'⟩ := out
  have pl := (ht.1 l).lt_of_ne (Ne.symm hl')
  have n : normal (eval y B.e) (y i) ≠ 0 := by
    intro e
    apply B.apart h hi hl ni
    have hz : triple (eval y B.e) (y i) (y l) = 0 := by simp [triple,e]
    rw [triple_formula] at hz ⊢; linarith
  let S := B.side p
  have mem (j : S) := (B.mem_side p j).mp j.property
  let z : Option S → I → ℤ := fun x => Option.elim x B.e (fun j => Pi.single j.val 1)
  let s : Option S → I → ℝ := fun x => Option.elim x t (fun j => Pi.single j.val 1)
  have ze (j : S) : eval y (z (some j)) = y j := by simp [z,eval,Pi.single_apply]
  have se (j : S) : s (some j) j = 1 := by simp [s]
  have nn (j) : HullPoint y (z j) (s j) := by
    cases j with
    | none => exact ht
    | some j =>
      refine ⟨fun m => ?_,by simp [s],fun l => ?_⟩
      · simp only [s,Option.elim_some,Pi.single_apply]; split <;> norm_num
      rw [ze]; simp [s,Pi.single_apply,ite_mul]
  have nz j : eval y (z j) ≠ 0 := by
    cases j with
    | none => exact B.nonzero
    | some j => rw [ze]; exact H.hn _
  have hp j : triple (eval y B.e) (y i) (eval y (z j)) = 0 := by
    cases j with
    | none => change triple (eval y B.e) (y i) (eval y B.e) = 0; rw [triple_formula]; ring
    | some j =>
      have := B.together h hi (mem j).1
      rw [ze]; rw [triple_formula] at this ⊢; linarith
  have ln (j : S) : l ≠ j.val := fun e => hl (e.symm ▸ (mem j).1)
  have both (j : S) (F) (hf : Cut y F) (ht0 : ∀ i, 0 < t i → F i = 0)
      (hj : ∀ i, 0 < s (some j) i → F i = 0) : False := by
    apply B.vanish ht.1 ht.2.2 h ht' hf (mem j).1 (mem j).2 (hj _ (by rw [se]; norm_num))
    apply sum_eq_zero
    intro i _
    rcases (ht.1 i).eq_or_lt with e|e
    · rw [← e,zero_mul]
    rw [ht0 i e,mul_zero]
  suffices Fintype.card (Option S) ≤ 3 by
    rw [Fintype.card_option,Fintype.card_coe] at this
    exact Nat.le_of_succ_le_succ this
  apply H.plane_chords z s nn nz _ n hp
  · intro a b ne
    cases a with
    | none =>
      cases b with
      | none => contradiction
      | some b =>
        exact ⟨l,b,ln b,add_pos_of_pos_of_nonneg pl ((nn _).1 _),
          add_pos_of_nonneg_of_pos ((nn _).1 _) (by rw [se]; norm_num)⟩
    | some a =>
      cases b with
      | none =>
        exact ⟨l,a,ln a,add_pos_of_nonneg_of_pos ((nn _).1 _) pl,
          add_pos_of_pos_of_nonneg (by rw [se]; norm_num) ((nn _).1 _)⟩
      | some b =>
        exact ⟨a,b,fun e => ne (congrArg some (Subtype.ext e)),
          add_pos_of_pos_of_nonneg (by rw [se]; norm_num) ((nn _).1 _),
          add_pos_of_nonneg_of_pos ((nn _).1 _) (by rw [se]; norm_num)⟩
  intro a b ne F hf ha hb
  cases a with
  | none =>
    cases b with
    | none => contradiction
    | some b => exact both b F hf ha hb
  | some a =>
    cases b with
    | none => exact both a F hf hb ha
    | some b =>
      exact B.two_vanish ht.1 ht.2.2 h ht' hf (mem a).1 (mem b).1 (mem a).2
        (ha _ (by rw [se]; norm_num)) (hb _ (by rw [se]; norm_num))
        (H.apart _ _ fun e => ne (congrArg some (Subtype.ext e)))

end AxisBasis
end UniformCount.Columns
