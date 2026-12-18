module

public import UniformCount.PlaneVolume
public import UniformCount.LatticeRound
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Integral correction of the third character. Cramer's rule only needs
a scaled right inverse on the span. Include the deficient ranks so the
constants can be chosen before pruning small classes. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Row

abbrev XY := Fin 2 → ℤ

variable {I : Type} [Fintype I] {n : ℕ} [NeZero n]

theorem cramer (y : I → XY) :
    ∃ (d : ℕ) (u v : I → ℤ), 0 < d ∧
      ∀ i, eval y (y i 0 • u + y i 1 • v) = d • y i := by
  classical
  suffices h : ∃ (z : ℤ) (u v : I → ℤ), z ≠ 0 ∧
      ∀ i, eval y (y i 0 • u + y i 1 • v) = z • y i by
    obtain ⟨z,u,v,hz,he⟩ := h
    rcases lt_or_gt_of_ne hz with h | h
    · refine ⟨z.natAbs,-u,-v,Int.natAbs_pos.mpr hz,fun i => ?_⟩
      rw [smul_neg,smul_neg,← neg_add,map_neg,he,← natCast_zsmul,Int.natCast_natAbs,
        abs_of_neg h,neg_zsmul]
    exact ⟨z.natAbs,u,v,Int.natAbs_pos.mpr hz,fun i => by
      rw [← natCast_zsmul,Int.natCast_natAbs,abs_of_pos h,he]⟩
  let e (i : I) : I → ℤ := Pi.single i (1 : ℤ)
  have he (i) : eval y (e i) = y i := by simp [eval,e,Pi.single_apply]
  by_cases h : ∃ i j, y i 0 * y j 1 - y i 1 * y j 0 ≠ 0
  · obtain ⟨i,j,hij⟩ := h
    refine ⟨_,y j 1 • e i - y i 1 • e j,y i 0 • e j - y j 0 • e i,hij,fun k => ?_⟩
    simp only [map_add,map_sub,map_zsmul,he]
    funext t
    fin_cases t <;> simp [zsmul_eq_mul] <;> ring
  push Not at h
  by_cases hx : ∃ i, y i 0 ≠ 0
  · obtain ⟨i,hi⟩ := hx
    refine ⟨_,e i,0,hi,fun j => ?_⟩
    rw [smul_zero,add_zero,map_zsmul,he]
    funext t
    have := sub_eq_zero.mp (h i j)
    fin_cases t <;> simp [mul_comm,this]; exact mul_comm ..
  push Not at hx
  by_cases hy : ∃ i, y i 1 ≠ 0
  · obtain ⟨i,hi⟩ := hy
    refine ⟨_,0,e i,hi,fun j => ?_⟩
    rw [smul_zero,zero_add,map_zsmul,he]
    funext t
    fin_cases t <;> simp [hx]; exact mul_comm ..
  push Not at hy
  refine ⟨1,0,0,one_ne_zero,fun i => ?_⟩
  simp only [smul_zero,add_zero,map_zero,one_smul]
  funext t
  fin_cases t <;> simp [hx,hy]

def reduceXY (n : ℕ) : XY →+ ZMod n × ZMod n where
  toFun z := (z 0,z 1)
  map_zero' := by simp
  map_add' := by simp

def Third {P : Type} (F : Cube n →+ ZMod n × ZMod n) (v : P → Cube n)
    (S : Finset P) (M : ℕ) :=
  ∃ l : Cube n →+ ZMod n, Nat.card (F.prod l).ker ≤ M ∧
    ∀ p ∈ S, Near (Int.castAddHom _) M (l (v p))

theorem corrected {P G : Type} [AddCommGroup G] {d B D E : ℕ}
    (hd : 0 < d) (F : Cube n →+ ZMod n × ZMod n) (hf : Nat.card F.ker ≤ B*n)
    (v : P → Cube n) (S : Finset P) (π : G →+ Cube n) (hπ : ∀ x, π x ∈ F.ker)
    (g : Cube n →+ ZMod n) (hg : n ≤ D * Nat.card (g.comp π).range)
    (u w : ZMod n) (h : ∀ p ∈ S, Near (Int.castAddHom _) E
      (d • g (v p) - ((F (v p)).1 * u + (F (v p)).2 * w))) :
    Third F v S (B*D*d + E) := by
  let l : Cube n →+ ZMod n := d • g -
    ((AddMonoidHom.mulRight u).comp (AddMonoidHom.fst _ _) +
      (AddMonoidHom.mulRight w).comp (AddMonoidHom.snd _ _)).comp F
  have hl (x) : l x = d • g x - ((F x).1 * u + (F x).2 * w) := rfl
  refine ⟨l,le_trans ?_ (Nat.le_add_right (B*D*d) E),fun p hp => (h p hp).mono (by omega)⟩
  let r := l.comp F.ker.subtype
  let a := d • AddMonoidHom.id (ZMod n)
  have bound := map_bound a (g.comp π).range r.range (by
    rintro _ ⟨x,rfl⟩
    refine ⟨⟨π x,hπ x⟩,?_⟩
    change l (π x) = d • g (π x)
    simp [hl,AddMonoidHom.mem_ker.mp (hπ x)])
  have small : Nat.card a.ker ≤ d := by
    have hh := cyclic_kernel_bound (0 : ZMod n →+ ZMod n) (ι := AddMonoidHom.id _)
      (by ext x; exact ⟨fun _ => ⟨x,rfl⟩,fun _ => rfl⟩) a.ker hd (fun _ hx _ => hx)
    simpa using hh
  have hsize := hg.trans (Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul_right _ small)))
  let j (x : (F.prod l).ker) : r.ker := ⟨⟨x.val,congrArg Prod.fst
    (AddMonoidHom.mem_ker.mp x.property)⟩,congrArg Prod.snd (AddMonoidHom.mem_ker.mp x.property)⟩
  apply (Nat.card_le_card_of_injective j (fun _ _ he => Subtype.ext
    (congrArg (fun t => t.val.val) he))).trans
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero (NeZero.ne n))
  apply (Nat.mul_le_mul_left _ hsize).trans
  calc
    _ = D*d*(Nat.card r.ker * Nat.card r.range) := by ring
    _ ≤ D*d*(B*n) := by rw [AddSubgroup.card_ker_mul_card_range]; exact Nat.mul_le_mul_left _ hf
    _ = _ := by ring

end UniformCount.Columns
