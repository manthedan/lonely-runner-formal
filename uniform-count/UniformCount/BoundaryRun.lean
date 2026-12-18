module

public import UniformCount.LineSites
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith

/-! Consecutive colors at the boundary, cyclic selection §§5–7.
Here A records quotient colors whose entire fiber occurs. A terminal
color is one whose successor in the horizontal direction is missing. -/

public section
namespace UniformCount.Levels
open Finset
variable {G : Type} [AddCommGroup G] [Finite G] {c d x : G} {A : Finset G} {n t : ℕ}

theorem forward (hx : x ∈ AddSubgroup.zmultiples c) : ∃ i : ℕ, i • c = x := by
  obtain ⟨k,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
  let r := k % addOrderOf c
  have hr : 0 ≤ r := Int.emod_nonneg _ (by exact_mod_cast (addOrderOf_pos c).ne')
  refine ⟨r.toNat,?_⟩
  rw [← natCast_zsmul,Int.toNat_of_nonneg hr]
  exact zsmul_eq_zsmul_iff_modEq.mpr (Int.emod_emod ..)

/-- One horizontal slice returns to the subgroup of the horizontal
step. Otherwise the first t levels are already too many full cosets. -/
theorem boundary_run (hn : 0 < n) (hA : A.card < t*addOrderOf c) (h0 : 0 ∉ A)
    (hstop : ∀ a ∈ A, a+c ∉ A → a ∈ AddSubgroup.zmultiples c)
    (hs : ∀ j : ℤ, 0 < j → j ≤ t →
      ∃ z r : ℝ, z+n < r ∧ ∀ i : ℤ, z < i → (i:ℝ) < r → i • c + j • d ∈ A) :
    ∃ x ∈ AddSubgroup.zmultiples c, ∀ i : ℕ, i < n → x + i • c ∈ A := by
  by_contra hmiss
  rw [← Nat.card_zmultiples] at hA
  apply hA.not_ge
  apply interval_cosets _ d A h0 (show (0:ℝ)+t < t+1 by linarith)
  intro j hj hj' b hb
  obtain ⟨z,r,hlen,hz⟩ := hs j (by exact_mod_cast hj)
    (by have h : j < (t:ℤ)+1 := by exact_mod_cast hj'
        omega)
  let k := ⌊z⌋+1
  let x := k • c + j • d
  have hit (i : ℕ) (hi : i < n) : x + i • c ∈ A := by
    unfold x
    rw [add_right_comm,← natCast_zsmul,← add_smul]
    apply hz
    · unfold k; push_cast; linarith [Int.lt_floor_add_one z,Nat.cast_nonneg (α := ℝ) i]
    have hi' : (i:ℝ)+1 ≤ n := by exact_mod_cast hi
    unfold k; push_cast; linarith [Int.floor_le z]
  have hnot (i : ℕ) : x + i • c ∉ AddSubgroup.zmultiples c := by
    intro h
    have hm := (AddSubgroup.zmultiples c).sub_mem h
      ((AddSubgroup.zmultiples c).nsmul_mem (AddSubgroup.mem_zmultiples c) i)
    exact hmiss ⟨x,by simpa using hm,hit⟩
  have all (i : ℕ) : x + i • c ∈ A := by
    induction i with
    | zero => exact hit _ hn
    | succ i ih =>
      rw [succ_nsmul,← add_assoc]
      exact of_not_not fun h => hnot i (hstop _ ih h)
  obtain ⟨i,hi⟩ := forward ((AddSubgroup.zmultiples c).sub_mem hb
    ((AddSubgroup.zmultiples c).zsmul_mem (AddSubgroup.mem_zmultiples c) k))
  have := all i
  rwa [hi,show x + (b - k • c) = j • d + b by unfold x; abel] at this

theorem first_gap (h0 : 0 ∉ A) (hx : x ∈ AddSubgroup.zmultiples c) (ha : x ∈ A) :
    ∃ i : ℕ, (∀ j : ℕ, j ≤ i → x+j • c ∈ A) ∧ x+i • c+c ∉ A := by
  classical
  obtain ⟨u,hu⟩ := forward ((AddSubgroup.zmultiples c).neg_mem hx)
  have miss : ∃ i : ℕ, x+i • c ∉ A := ⟨u,by rwa [hu,add_neg_cancel]⟩
  have h := Nat.find_spec miss
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find miss ≠ 0 by
    intro h'; rw [h',zero_smul,add_zero] at h; exact h ha)
  rw [hi,succ_nsmul,← add_assoc] at h
  exact ⟨i,fun j hj => of_not_not (Nat.find_min miss (by omega)),h⟩

/-- A pointed ray only allows terminal coefficients between zero and
n-1. A run of n colors in its subgroup is incompatible with this. -/
theorem pointed (hn : 0 < n) (h0 : 0 ∉ A) (hx : x ∈ AddSubgroup.zmultiples c)
    (hr : ∀ i : ℕ, i < n → x + i • c ∈ A)
    (hs : ∀ a ∈ A, a+c ∉ A → ∃ l : ℕ, l < n ∧ a = l • c) : False := by
  obtain ⟨i,h,hg⟩ := first_gap h0 hx (by simpa using hr 0 hn)
  have hi : n ≤ i+1 := by
    by_contra! hi
    exact hg (by simpa [succ_nsmul,add_assoc] using hr (i+1) hi)
  obtain ⟨l,hl,he⟩ := hs _ (h i le_rfl) hg
  have hz : x+(i-l) • c = 0 := by
    apply add_right_cancel (b := l • c)
    rw [zero_add,add_assoc,← add_smul,Nat.sub_add_cancel (by omega),he]
  exact h0 (hz ▸ h _ (Nat.sub_le ..))

end UniformCount.Levels
