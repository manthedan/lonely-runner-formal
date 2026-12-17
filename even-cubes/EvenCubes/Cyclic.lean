module

public import EvenCubes.CyclicRows
public import EvenCubes.ProfileAssembly

/-! # From a cleaned link to the cyclic row bounds

The inputs concern counts in residue classes of actual integers. The row
coordinates and the period of the sumset are internal to this step.
-/

@[expose] public section

namespace EvenCubes
open Finset Kneser Cyclic
open scoped Pointwise

/-- Lemma 3 for a symmetric set of positive representatives. The refined
estimates are needed only for small divisors of the row order. -/
theorem cyclic_profile {m g : ℕ} [NeZero g] {Z : Finset ℕ} {h e : ZMod g → ℝ} {κ : ℝ}
    (hm : 0 < m) (hg : g ∣ m) (hs : Symmetric m Z) (ht : testedPairs m g Z = ∅)
    (hh : ∀ i, 0 ≤ h i) (he : ∀ i, 0 ≤ e i) (hκ : 0 < κ)
    (hhs : ∀ i, h (-i) = h i) (hes : ∀ i, e (-i) = e i)
    (ho : ∀ i, (1 - 2 * h i - e i) * ((m/g : ℕ) : ℝ) ≤
      #((Z.filter fun v : ℕ => (v : ZMod g) = i)))
    (hw : ∀ (q : ℕ) [NeZero q], κ * q ≤ 1 → q ∣ m/g →
      ∀ i ∈ Z.image (Nat.cast : ℕ → ZMod g), 0 < linkProfile h e κ i →
      ∃ (S : Finset (ZMod q)) (H E : ZMod q → ℝ),
        #S = #((Z.filter fun v : ℕ => (v : ZMod g) = i).image (Nat.cast : ℕ → ZMod (g*q))) ∧
        LiftWeights S H E ∧
        (q : ℝ) * linkProfile h e κ i ≤ q - 2 * ((∑ r, H r) + ∑ r, E r)) :
    Profile (Z.image (Nat.cast : ℕ → ZMod g)) (linkProfile h e κ) := by
  let k := m/g
  have hmk : m = g * k := (Nat.mul_div_cancel' hg).symm
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero k := ⟨(Nat.pos_of_mul_pos_left (hm.trans_eq hmk)).ne'⟩
  refine assemble_profile (R := row k Z) (fun _ => row_nonempty k)
    hh he hκ hhs hes ?_ ?_
  · intro i
    rw [ZMod.card, row_card hmk hs]
    exact ho i
  intro i hi j hj hij hcop
  obtain ⟨c,hc⟩ := row_disjoint hmk hs ht hcop
  refine ⟨c,hc,?_⟩
  intro hpi hpj hpij _ P q _ hq hk
  rw [ZMod.card] at hk
  have hd : q ∣ k := ⟨_,hk⟩
  obtain ⟨Si,Hi,Ei,hSi,hwi,hfi⟩ := hw q hq hd i hi hpi
  obtain ⟨Sj,Hj,Ej,hSj,hwj,hfj⟩ := hw q hq hd j hj hpj
  obtain ⟨Sk,Hk,Ek,hSk,hwk,hfk⟩ := hw q hq hd (i+j) hij hpij
  have hl := card_row_period (g := g) (q := q) (row k Z i + row k Z j) hk Z
  refine ⟨![Si,Sj,Sk], ![Hi,Hj,Hk], ![Ei,Ej,Ek], ?_, ?_, ?_, ?_, ?_⟩
  · exact (hl i).trans (congrArg (· * #P) hSi.symm)
  · exact (hl j).trans (congrArg (· * #P) hSj.symm)
  · rw [add_right_comm, card_add_singleton]
    exact (hl (i+j)).trans (congrArg (· * #P) hSk.symm)
  · intro a
    fin_cases a
    · exact hwi
    · exact hwj
    · exact hwk
  · intro a
    fin_cases a
    · exact hfi
    · exact hfj
    · exact hfk

end EvenCubes
