module

public import UniformCount.FaceCrossing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Write the original diagonal as an integral combination of the
compressed pair. One coefficient is one. An integral coordinate of
the vertical axis then forces one compressed ray to be vertical. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ} {a b l : J}
  {i j k : I} {r s α β δ ε : ℝ}

structure Aligned (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q))
    (v : J → XYZ) (u : J → ℝ) (i j k : I) (a b l : J) (z : I → ℤ)
    (r s β ε : ℝ) : Prop where
  X : Crossing y w c A v u i j k a b l z r s 1 β 0 ε
  gap : β+2*ε ≤ 1

namespace Crossing
variable (X : Crossing y w c A v u i j k a b l z r s α β δ ε)
include X

theorem positive : 0 < α*ε-β*δ :=
  sub_pos.mpr (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos X.h1.le X.h2 X.pd (X.pb.trans_lt X.h1))

theorem solve {x : XYZ} {g h : ℝ} (hx : x ∈ (eval y).range) (he : FaceCoords y i j r s x g h) :
    ∃ m n : ℤ, (m:ℝ)*(α*ε-β*δ) = g*ε-h*δ ∧ (n:ℝ)*(α*ε-β*δ) = h*α-g*β ∧
      g = m*α+n*δ ∧ h = m*β+n*ε := by
  let D := α*ε-β*δ
  have nz : D ≠ 0 := X.positive.ne'
  let M := (g*ε-h*δ)/D
  let N := (h*α-g*β)/D
  have eg : g = M*α+N*δ := by unfold M N; field_simp; unfold D; ring
  have eh : h = M*β+N*ε := by unfold M N; field_simp; unfold D; ring
  have eq j' : (x j':ℝ) = M*v a j'+N*v b j' := by
    rw [he j',X.p j',X.q' j']
    conv_lhs => rw [eg,eh]
    ring
  obtain ⟨m,n,em,en,_⟩ := X.D.comp.integral hx (X.D.comp.apart X.D.base _ _ X.D.diag.1) eq
  exact ⟨m,n,by rw [← em]; exact div_mul_cancel₀ _ nz,by rw [← en]; exact div_mul_cancel₀ _ nz,
    by rw [← em,← en]; exact eg,by rw [← em,← en]; exact eh⟩

theorem split :
    (∃ n : ℝ, 2 ≤ n ∧ 1 = α+n*δ ∧ 1 = β+n*ε) ∨
    (∃ n : ℝ, 2 ≤ n ∧ 1 = ε+n*β ∧ 1 = δ+n*α) := by
  obtain ⟨m,n,em,en,e1,e2⟩ := X.solve (x := y k) (g := 1) (h := 1)
    ⟨Pi.single k 1,by simp [eval,Pi.single_apply]⟩ (fun l => by rw [X.E.eq l]; ring)
  have pm : 1 ≤ m := by
    have h : 0 < (m:ℝ) := pos_of_mul_pos_left (em.symm ▸ (by linarith [X.h2])) X.positive.le
    exact Int.add_one_le_iff.mpr (by exact_mod_cast h)
  have pn : 1 ≤ n := by
    have h : 0 < (n:ℝ) := pos_of_mul_pos_left (en.symm ▸ (by linarith [X.h1])) X.positive.le
    exact Int.add_one_le_iff.mpr (by exact_mod_cast h)
  have ne (h : m = 1) (g : n = 1) : False := by
    rw [h,g] at e1 e2
    push_cast at e1 e2
    apply X.D.different X.E
    funext t
    have h' : (v l t:ℝ) = y k t := by
      rw [X.coords t,X.E.eq t]
      rw [show α+δ = 1 by linarith,show β+ε = 1 by linarith]; ring
    exact_mod_cast h'
  by_cases h : m = 1
  · rw [h] at e1 e2; push_cast at e1 e2
    exact .inl ⟨n,by exact_mod_cast (show 2 ≤ n by have nn : n ≠ 1 := ne h; omega),by linarith,by linarith⟩
  by_cases g : n = 1
  · rw [g] at e1 e2; push_cast at e1 e2
    exact .inr ⟨m,by exact_mod_cast (show 2 ≤ m by omega),by linarith,by linarith⟩
  have lm : (2:ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
  have ln : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  exfalso
  nlinarith [X.pb,X.pd,X.h1,X.h2,X.wide,mul_nonneg (by linarith : (0:ℝ) ≤ m) X.pb,
    mul_nonneg (by linarith : (0:ℝ) ≤ n) X.pd]

theorem aligned {n : ℝ} (hn : 2 ≤ n) (e1 : 1 = α+n*δ) (e2 : 1 = β+n*ε) :
    α = 1 ∧ δ = 0 ∧ β+2*ε ≤ 1 := by
  obtain ⟨d,hd⟩ := X.E.right
  obtain ⟨m,_,em,_⟩ := X.solve (x := eval y d) (g := 0) (h := 1) ⟨d,rfl⟩
    (fun l => by rw [hd]; ring)
  have hz : δ = 0 := by
    by_contra hne
    have pos := X.pd.lt_of_ne (Ne.symm hne)
    have neg : (m:ℝ) < 0 := neg_of_mul_neg_left (by linarith : (m:ℝ)*(α*ε-β*δ) < 0)
      X.positive.le
    have neg' : m < 0 := by exact_mod_cast neg
    have le : (m:ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    have eq : α*ε-β*δ = ε-δ := by rw [show α = 1-n*δ by linarith,
      show β = 1-n*ε by linarith]; ring
    nlinarith [X.wide,X.positive,mul_le_mul_of_nonneg_right le X.positive.le]
  rw [hz,mul_zero,add_zero] at e1
  exact ⟨e1.symm,hz,by nlinarith [X.pd.trans_lt X.h2]⟩

theorem cases :
    Aligned y w c A v u i j k a b l z r s β ε ∨ Aligned y w c A v u j i k b a l z s r δ α := by
  rcases X.split with ⟨n,hn,e1,e2⟩|⟨n,hn,e1,e2⟩
  · obtain ⟨rfl,rfl,g⟩ := X.aligned hn e1 e2
    exact .inl ⟨X,g⟩
  obtain ⟨rfl,rfl,g⟩ := X.swap.aligned hn e1 e2
  exact .inr ⟨X.swap,g⟩

end Crossing
end UniformCount.Columns
