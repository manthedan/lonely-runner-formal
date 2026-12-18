module

public import UniformCount.ScarfRows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! White's width direction for an empty tetrahedron. If no two columns
are opposite, the decreases against the fourth distinguished row form
a directed two-cycle or three-cycle. Adding the corresponding rows
contradicts the decrease rule in either case. -/

@[expose] public section
namespace UniformCount.Columns.Tetra
open Finset

structure Chart (B : AddSubgroup Coeff) (D g : ℤ) (r : Fin 4 → Coeff) : Prop
    extends Scale B D g where
  rows : ∀ i, Row B D (r i)
  diag : ∀ i, r i i = D-g
  strict : ∀ i j, i ≠ j → g < r i j

variable {B : AddSubgroup Coeff} {D g : ℤ} {r : Fin 4 → Coeff}

namespace Chart

variable (H : Chart B D g r) {i j k : Fin 4}
include H

theorem other (h : i ≠ j) : r i j < D-g := by
  by_contra! ge
  have eq := ge.antisymm ((H.rows i).top H.toScale j)
  have hh := (H.rows i).total
  rw [Fin.sum_univ_four] at hh
  have h0 l := H.strict i l
  have h1 := H.diag i
  fin_cases i <;> fin_cases j <;> try exact (h rfl).elim
  all_goals norm_num at eq h1 hh
  all_goals have h2 := h0 0; have h3 := h0 1; have h4 := h0 2; have h5 := h0 3
  all_goals norm_num at h2 h3 h4 h5; omega

theorem decrease (hi : i ≠ 3) : ∃ j, j ≠ 3 ∧ i ≠ j ∧ r i j < r 3 j := by
  have ne : r i ≠ r 3 := by
    intro e
    exact (H.other hi).ne ((congrFun e 3).trans (H.diag 3))
  obtain ⟨j,hj,hl⟩ := (H.rows i).first H.toScale (H.rows 3) ne
  exact ⟨j,hj,by rintro rfl; rw [H.diag] at hl; exact hl.not_ge ((H.rows 3).top H.toScale _),hl⟩

theorem drop (hij : i ≠ j) : red D (r i+r j) j = r i j-g := by
  have lo := H.strict _ _ hij
  have hi := (H.rows i).bd j
  simp only [red,Pi.add_apply,H.diag]
  rw [show r i j+(D-g) = r i j-g+D by ring,Int.add_emod_right,Int.emod_eq_of_lt] <;>
    linarith [H.hp]

theorem join (hij : i ≠ j) : Row B D (red D (r i+r j)) := by
  apply H.good (add_mem (H.rows _).mem (H.rows _).mem)
  intro e
  exact (sub_pos.mpr (H.strict _ _ hij)).ne (by rw [← H.drop hij,e]; rfl)

theorem two (hi : i ≠ 3) (hj : j ≠ 3) (hij : i ≠ j)
    (e : r i j < r 3 j) (f : r j i < r 3 i) : False := by
  have h := (H.join hij).only H.toScale (H.rows 3) (H.diag 3) hj hi hij.symm
    (by rw [H.drop hij]; linarith [H.hp])
  rw [add_comm,H.drop hij.symm] at h
  linarith [H.hp]

theorem gain (_hi : i ≠ 3) (hj : j ≠ 3) (hk : k ≠ 3)
    (hij : i ≠ j) (hjk : j ≠ k) (_hki : k ≠ i)
    (e : r i j < r 3 j) (f : r j k < r 3 k) :
    r 3 k < red D (r i+r j+r k) k := by
  have up := (H.rows i).only H.toScale (H.rows 3) (H.diag 3) hj hk hjk e
  have lo := H.strict _ _ hjk
  have hi' := (H.rows i).bd k
  have hj' := (H.rows j).bd k
  have h := (H.join hij).only H.toScale (H.rows 3) (H.diag 3) hj hk hjk
    (by rw [H.drop hij]; linarith [H.hp])
  simp only [red,Pi.add_apply] at h
  have lt : r i k+r j k < D := by
    by_contra! ge
    have eq : r i k+r j k = (r i k+r j k-D)+D := by omega
    rw [eq,Int.add_emod_right,Int.emod_eq_of_lt] at h <;> omega
  simp only [red,Pi.add_apply,H.diag]
  rw [show r i k+r j k+(D-g) = (r i k+r j k-g)+D by ring,Int.add_emod_right,Int.emod_eq_of_lt] <;>
    linarith [H.hp]

theorem three (hi : i ≠ 3) (hj : j ≠ 3) (hk : k ≠ 3)
    (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i)
    (e : r i j < r 3 j) (f : r j k < r 3 k) (l : r k i < r 3 i) : False := by
  have x := H.gain hi hj hk hij hjk hki e f
  have y := H.gain hj hk hi hjk hki hij f l
  have z := H.gain hk hi hj hki hij hjk l e
  rw [show r j+r k+r i = r i+r j+r k by abel] at y
  rw [show r k+r i+r j = r i+r j+r k by abel] at z
  have h := H.good (add_mem (add_mem (H.rows i).mem (H.rows j).mem) (H.rows k).mem) (by
    intro eq
    rw [eq,Pi.zero_apply] at x
    exact x.not_ge (H.rows 3 |>.bd k).1.le)
  obtain ⟨m,hm,hh⟩ := h.first H.toScale (H.rows 3)
    (fun he => x.ne (congrFun he k).symm)
  rcases show m = i ∨ m = j ∨ m = k by omega with rfl|rfl|rfl <;> omega

theorem impossible : False := by
  obtain ⟨j,hj,hij,e⟩ := H.decrease (show (0 : Fin 4) ≠ 3 by decide)
  obtain ⟨k,hk,hjk,f⟩ := H.decrease hj
  by_cases hz : k = 0
  · subst k; exact H.two (by decide) hj hij e f
  obtain ⟨l,hl,hkl,d⟩ := H.decrease hk
  rcases show l = 0 ∨ l = j by omega with rfl|rfl
  · exact H.three (by decide) hj hk hij hjk hz e f d
  exact H.two hj hk hjk f d

end Chart

theorem Scale.white (S : Scale B D g) :
    ∃ i j : Fin 4, i ≠ j ∧ ∀ a ∈ B, D ∣ a i+a j := by
  choose r hr hd using S.last
  by_contra hn
  apply Chart.impossible (r := r) (B := B) (D := D) (g := g)
  refine ⟨S,hr,hd,fun i j hij => (S.gap (hr i).mem j ((hr i).bd j).1).lt_of_ne ?_⟩
  intro e
  exact hn ⟨i,j,hij,fun a ha => S.opposite (hr i).mem (hd i) e.symm ha⟩

end UniformCount.Columns.Tetra
