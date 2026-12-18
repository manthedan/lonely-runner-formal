module

public import UniformCount.FullSites
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The hull of zero and the seven columns has no lattice points
except its vertices. Use integer barycentric coordinates, including
the coefficient of zero, so that any vertex can serve as the origin. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

structure Bare (M : AddSubgroup XYZ) (V : Finset XYZ) : Prop where
  mem : ∀ x ∈ V, x ∈ M
  extreme : ∀ {L : Type} [Fintype L] (v : L → XYZ), (∀ j, v j ∈ V) →
    ∀ (a : L → ℤ), (∀ j, 0 ≤ a j) → ∀ x ∈ M, ∑ j, a j • v j = (∑ j, a j) • x →
      ∀ j, 0 < a j → v j = x

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

def corners (y : I → XYZ) : Finset XYZ := insert 0 (univ.image y)

@[simp] theorem mem_corners {x} : x ∈ corners y ↔ x = 0 ∨ ∃ i, y i = x := by simp [corners]

theorem Full.eight (H : Full y w c A) : (corners y).card = 8 := by
  rw [corners,card_insert_of_notMem (by simpa using H.hn),card_image_of_injective _ H.hi,
    card_univ,H.count]

theorem Full.bare (H : Full y w c A) : Bare (eval y).range (corners y) := by
  classical
  constructor
  · intro x hx
    rcases mem_corners.mp hx with rfl|⟨i,rfl⟩
    · exact zero_mem _
    exact ⟨Pi.single i 1,by simp [eval,Pi.single_apply]⟩
  intro L _ v hv a ha x hx he j hj
  let D := ∑ l, a l
  have hD : 0 < D := hj.trans_le (single_le_sum (f := a) (fun i _ => ha i) (mem_univ _))
  let b i := ∑ l, if v l = y i then a l else 0
  have nn i l : 0 ≤ if v l = y i then a l else (0:ℤ) := by split; exact ha l; exact le_rfl
  have hn i : 0 ≤ b i := sum_nonneg (fun l _ => nn i l)
  have calcSum (g : XYZ → ℤ) : ∑ i, b i*g (y i) = ∑ l, if v l = 0 then 0 else a l*g (v l) := by
    simp only [b,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro l _
    rcases mem_corners.mp (hv l) with h|⟨i,h⟩
    · simp [h,Ne.symm (H.hn _)]
    simp [← h,H.hn,H.hi.eq_iff,ite_mul]
  have bound : (∑ i, b i) ≤ D := by
    have e := calcSum fun _ => 1
    simp only [mul_one] at e
    rw [e]
    exact sum_le_sum fun i _ => by split; exact ha i; exact le_rfl
  have val l : ∑ i, b i*y i l = D*x l := by
    have e := congrFun he l
    rw [Finset.sum_apply] at e
    simp only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id] at e
    rw [calcSum (fun p => p l),← show (∑ i, a i*v i l) = D*x l from e]
    apply sum_congr rfl
    intro i _
    split; next h => simp [h]
    rfl
  have pd : 0 < (D:ℝ) := by exact_mod_cast hD
  let t i := (b i:ℝ)/D
  have hr : Realizes y t x := by
    refine ⟨fun i => div_nonneg (by exact_mod_cast hn i) pd.le,fun l => ?_⟩
    simp only [t,div_mul_eq_mul_div,← sum_div]
    rw [div_eq_iff pd.ne',mul_comm]
    exact_mod_cast val l
  have eq := H.solid _ hx t hr (by
    simp only [t,← sum_div,← Int.cast_sum]
    rw [div_le_iff₀ pd,one_mul]
    exact_mod_cast bound)
  rcases mem_corners.mp (hv j) with h|⟨i,h⟩
  · rw [h]
    have e : (∑ i, b i) < D := by
      have e := calcSum fun _ => 1
      simp only [mul_one] at e
      rw [e]
      exact sum_lt_sum (fun i _ => by split; exact ha i; exact le_rfl) ⟨j,mem_univ _,by simpa [h]⟩
    funext l
    have hh : (∑ i, b i)*x l = D*x l := by
      rw [← val l,sum_mul]
      apply sum_congr rfl
      intro i _
      rcases (hn i).eq_or_lt with h'|h'
      · rw [← h',zero_mul,zero_mul]
      rw [eq i (div_pos (by exact_mod_cast h') pd)]
    by_contra hn'
    exact e.ne (mul_right_cancel₀ (Ne.symm hn') hh)
  rw [← h]
  apply eq
  have hp : 0 < b i := lt_of_lt_of_le hj (by
    simpa only [b,h,ite_true] using single_le_sum (f := fun l => if v l = y i then a l else 0)
      (fun l _ => nn i l) (mem_univ j))
  exact div_pos (by exact_mod_cast hp) pd

end UniformCount.Columns
