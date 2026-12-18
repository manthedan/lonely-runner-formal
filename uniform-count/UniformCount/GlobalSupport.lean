module

public import UniformCount.NormalBox
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-! In the compressed box even a boundary site is supported: its
positive counts include the diagonal column equal to the site. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

theorem Full.self (H : Full y w c A) : Compressed y w y w := by
  classical
  refine ⟨H.hi,H.solid,H.hw,?_,?_,fun i => ⟨Pi.single i 1,by simp [eval,Pi.single_apply]⟩,
    fun i => ⟨_,realizes_self y i,by simp⟩⟩
  · intro t ht hp
    refine ⟨t,fun i => ⟨(ht i).1,?_⟩,hp,le_rfl,fun _ => rfl⟩
    by_cases h : t i = 0
    · rw [h]; exact (H.hw i).1
    exact (ht i).2 h
  intro S T h
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (H.hw i).1.le)
  intro i hi
  by_contra hn
  have he := h i hi _ (realizes_self y i) i hn
  simp at he

theorem Full.support (H : Full y w c A) {z} (h : Global y w z) : Site y w (eval y z) := by
  classical
  obtain ⟨t,ht,hp,hv⟩ := h
  by_cases ho : OpenCounts y w t
  · obtain ⟨s,hs,_⟩ := H.open_witness ho hv.2
    exact ⟨_,_,hs,rfl⟩
  have fit i : 0 ≤ t i ∧ t i < w i := by
    refine ⟨(ht i).1,?_⟩
    by_cases h : t i = 0
    · rw [h]; exact (H.hw i).1
    exact (ht i).2 h
  obtain ⟨F,hf,e⟩ := separate_edge (fun i => (H.hw i).1) fit ho
  have G : Few y w c A := ⟨H.toTight,.inr H.card,H.descends_three H.card⟩
  obtain ⟨_,_,k,_,_,eq,_,_,hk⟩ := H.self.shape G (hf.flat H.apart) (hf.confined hv.1 e) ht hp hv
  have ek : eval y (Pi.single k 1) = eval y z := by rw [eq]; simp [eval,Pi.single_apply]
  refine ⟨t,Pi.single k 1,⟨fun i => ⟨(fit i).1,fun _ => (fit i).2,fun h => ?_⟩,
    hp,fun l => by rw [ek,hv.2]⟩,ek⟩
  exact Pi.single_eq_of_ne (by rintro rfl; exact hk.ne' h) _

theorem columns_surj (a b : Point) : Function.Surjective (eval (columns a b)) := by
  classical
  intro x
  let z (i : Fin 7) : Fin 7 → ℤ := Pi.single i (1:ℤ)
  have e i : eval (columns a b) (z i) = columns a b i := by simp [eval,z,Pi.single_apply]
  refine ⟨x 0 • z 3+x 1 • z 0+x 2 • z 1,?_⟩
  rw [map_add,map_add,map_zsmul,map_zsmul,map_zsmul,e,e,e]
  funext i
  fin_cases i <;> simp [columns,level]

variable {a b : Point} {u : Fin 7 → ℝ} {χ : XYZ →+ ZMod q}

theorem Normal.site (H : Normal a b u χ A) {t : Fin 7 → ℝ} {x : XYZ} (ht : ∀ i, 0 ≤ t i ∧ t i < u i)
    (hp : 0 < ∑ i, t i) (he : ∀ l, ∑ i, t i * columns a b i l = (x l:ℝ)) :
    Site (columns a b) u x := by
  obtain ⟨z,rfl⟩ := columns_surj a b x
  exact H.support ⟨t,fun i => ⟨(ht i).1,fun _ => (ht i).2⟩,hp,fun i => (ht i).1,he⟩

theorem Normal.mark (H : Normal a b u χ A) {x} (hx : Site (columns a b) u x) : χ x ∈ A := by
  obtain ⟨t,z,ht,rfl⟩ := hx
  rw [eval_map]
  exact H.trap _ _ ht

end UniformCount.Columns
