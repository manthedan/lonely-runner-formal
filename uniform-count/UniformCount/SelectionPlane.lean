module

public import UniformCount.SupportCaps
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! The exact supported theorem for arbitrary marked pairs. A short
supported selection lets us remove one mark and one unit of weight. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {q : ℕ}

theorem shift_exit {A : Finset (ZMod q)} (h0 : 0 ∉ A) {b : ZMod q} (hb : b ∈ A) :
    ∃ x ∈ A, x+b ∉ A := by
  classical
  by_contra! h
  have eq : A.image (· + b) = A := eq_of_subset_of_card_le
    (image_subset_iff.mpr h) (card_image_of_injective _ (add_left_injective b)).ge
  obtain ⟨x,hx,he⟩ := mem_image.mp (eq.symm ▸ hb : b ∈ A.image (· + b))
  have hx0 : x = 0 := add_right_cancel (he.trans (zero_add _).symm)
  exact h0 (hx0 ▸ hx)

theorem plane_escape (v : I → Fin 2 → ℤ) (w : I → ℝ)
    (c : I → ZMod q) (A : Finset (ZMod q)) (h0 : 0 ∉ A)
    (hw : ∀ i, 0 < w i) (hm : 2+(A.card:ℝ) < ∑ i, w i) :
    ∃ t z, Witness (fun i => Fin.cons (0:ℤ) (v i)) w t z ∧ eval c z ∉ A := by
  classical
  let y (i : I) : XYZ := Fin.cons 0 (v i)
  induction A using Finset.strongInductionOn generalizing w with
  | _ A ih =>
  by_cases h : A = ∅
  · subst A
    obtain ⟨S,hs,z,t,ht,he,_⟩ := supported_moment v w 1 (by simp)
      (by simpa using hm)
    have hz : Witness (fun i : S => y i) (fun i => w i) t z := by
      refine ⟨fun i => ⟨(ht i).1.le,fun _ => (ht i).2,fun h => ((ht i).1.ne' h).elim⟩,
        sum_pos (fun i _ => (ht i).1) (univ_nonempty_iff.mpr hs.to_subtype),fun j => ?_⟩
      rw [eval_apply]
      cases j using Fin.cases with
      | zero => simp [y]
      | succ j => simpa [y] using he j
    obtain ⟨s,u,h',_⟩ := Witness.extend (y := y) (w := w) S hz c
    exact ⟨s,u,h',notMem_empty _⟩
  have hc : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp h)
  obtain ⟨s,u,hs,hc'⟩ := cheap_plane (y := y) (w := w) (Pi.single 0 1)
    (fun h => by simpa using congrFun h 0) (fun _ => by simp [Pi.single_apply,ite_mul,y]) (by linarith)
  by_cases hb : eval c u ∈ A
  · obtain ⟨x,hx,hout⟩ := shift_exit h0 hb
    have hr (i) : 0 < (w-s) i := by
      apply sub_pos.mpr
      by_cases e : s i = 0
      · rw [e]; exact hw _
      exact (hs.1 i).2.1 e
    have size : ((A.erase x).card:ℝ)+1 = A.card := by exact_mod_cast card_erase_add_one hx
    obtain ⟨t,z,ht,hz⟩ := ih _ (erase_ssubset hx) (w-s) (fun h => h0 (mem_erase.mp h).2)
      hr (by simp only [Pi.sub_apply,sum_sub_distrib]; linarith)
    by_cases h' : eval c z ∈ A
    · have ex : eval c z = x := by_contra fun he => hz (mem_erase.mpr ⟨he,h'⟩)
      exact ⟨_,_,hs.plus ht,by rw [map_add,ex]; exact hout⟩
    refine ⟨t,z,⟨fun i => ⟨(ht.1 i).1,fun hne => ?_,(ht.1 i).2.2⟩,ht.2⟩,h'⟩
    exact ((ht.1 i).2.1 hne).trans_le (sub_le_self _ (hs.1 i).1)
  exact ⟨s,u,hs,hb⟩

theorem supported_plane (v : I → Fin 2 → ℤ) (w : I → ℝ)
    (c : I → ZMod q) (A : Finset (ZMod q)) (h0 : 0 ∉ A)
    (hw : ∀ i, 0 < w i) (hm : 2+(A.card:ℝ) < ∑ i, w i) :
    ∃ S : Finset I, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧
      (∀ j, ∑ i : S, t i * v i j = ↑(∑ i : S, z i * v i j : ℤ)) ∧
      (∑ i : S, z i • c i) ∉ A := by
  obtain ⟨t,z,hz,h⟩ := plane_escape v w c A h0 hw hm
  obtain ⟨S,hs,u,s,hu,he,hc⟩ := hz.restrict c
  exact ⟨S,hs,u,s,hu,fun j => by simpa using he j.succ,by rwa [hc]⟩

end UniformCount.Columns
