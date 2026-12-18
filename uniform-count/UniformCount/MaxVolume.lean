module

public import UniformCount.SevenParity
public import UniformCount.White
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A maximum-volume tetrahedron among eight vertices cannot generate
the whole lattice. Otherwise the seven nonzero parity classes would
have totally unimodular representatives in its coordinates. -/

@[expose] public section
namespace UniformCount.Columns
open Finset SiteFrame Tetra

variable {M : AddSubgroup XYZ} {V : Finset XYZ} {v : Quad}

theorem Bare.mid (H : Bare M V) {x y z} (hx : x ∈ V) (hy : y ∈ V) (hz : z ∈ M)
    (he : x+y = z+z) : x = y := by
  have e := H.extreme ![x,y] (by intro i; fin_cases i <;> simp [hx,hy]) (fun _ => 1)
    (fun _ => by decide) z hz (by simp [Fin.sum_univ_succ,he,two_mul])
  exact (e 0 one_pos).trans (e 1 one_pos).symm

theorem Bare.parities (H : Bare M V) (hc : V.card = 8)
    (b : Basis3) (hb : ∀ i, b i ∈ M) (p : XYZ) (u : V → XYZ)
    (he : ∀ x : V, x.val-p = eval b (u x)) :
    Function.Surjective (fun x i => (u x i : ZMod 2)) := by
  classical
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩).2
  · intro x y hh
    have e i : ∃ z : ℤ, u y i-u x i = 2*z := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp (congrFun hh i)
      exact_mod_cast this
    choose z hz using e
    have h : u y-u x = (2:ℤ) • z := by funext i; exact hz i
    have eq : y.val-x.val = eval b z + eval b z := by
      rw [← sub_sub_sub_cancel_right y.val x.val p,he,he,← map_sub,h,map_zsmul,two_smul]
    have hz' : eval b z ∈ M := by
      change ∑ i, z i • b i ∈ M
      exact AddSubgroup.sum_mem _ (fun i _ => AddSubgroup.zsmul_mem _ (hb i) (z i))
    exact Subtype.ext (H.mid x.property y.property (add_mem (H.mem _ x.property) hz') (by
      rw [show y.val = eval b z+eval b z+x.val from sub_eq_iff_eq_add.mp eq]; abel))
  simp [Fintype.card_coe,hc,ZMod.card]

namespace Tetra

theorem num_proj (v : Quad) (x) (i : Fin 3) :
    num v x i.castSucc = proj (edges v) i (x-v 3) := by
  fin_cases i <;> simp [num,row]

theorem Maximal.nontrivial (T : Maximal V v) (H : Bare M V) (hc : V.card = 8) :
    ∃ a ∈ grid M v, ∃ i, ¬vol v ∣ a i := by
  classical
  by_contra! hard
  let b := edges v
  have db : det b = vol v := rfl
  have hb (i) : b i ∈ M := by
    change edges v i ∈ M
    fin_cases i <;> simp [edges] <;> exact sub_mem (H.mem _ (T.mem _)) (H.mem _ (T.mem 3))
  have ex (x : V) (i : Fin 3) : ∃ z : ℤ, num v x.val i.castSucc = vol v*z :=
    hard _ (num_mem (H.mem _ x.property) _) _
  choose u hu using ex
  have eq (x : V) : x.val-v 3 = eval b (u x) := by
    apply smul_right_injective XYZ T.pos.ne'
    change vol v • (x.val-v 3) = vol v • ∑ i, u x i • b i
    rw [← db,← cramer,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [← show num v x.val i.castSucc = proj b i (x.val-v 3) from num_proj ..,hu,db,mul_smul]
  let P (x : XYZ) := eval b x+v 3 ∈ V
  apply bad_triple P
  · intro x hx y hy z hz
    have h := T.bound ![eval b x+v 3,eval b y+v 3,eval b z+v 3,v 3]
      (by intro i; fin_cases i; exact hx; exact hy; exact hz; exact T.mem 3)
    change |triple (eval b x+v 3-v 3) (eval b y+v 3-v 3) (eval b z+v 3-v 3)| ≤ vol v at h
    rw [add_sub_cancel_right,add_sub_cancel_right,add_sub_cancel_right,eval_triple,db,
      abs_mul,abs_of_pos T.pos] at h
    exact le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) T.pos
  · intro i
    unfold P
    rw [unit_eval]
    have e : b i = v i.castSucc-v 3 := by fin_cases i <;> rfl
    rw [e,sub_add_cancel]; exact T.mem _
  intro f
  obtain ⟨x,hx⟩ := H.parities hc b hb (v 3) u eq f
  refine ⟨u x,by unfold P; rw [← eq,sub_add_cancel]; exact x.property,fun i => ?_⟩
  have h := T.le x.property i.castSucc
  rw [hu,abs_mul,abs_of_pos T.pos] at h
  have le := le_of_mul_le_mul_left (h.trans_eq (mul_one _).symm) T.pos
  have hi : f i = 0 ↔ (2:ℤ) ∣ u x i := by
    rw [← hx]; simp only [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_ofNat]
  rw [abs_le] at le
  simp only [hi]
  split
  · rw [abs_eq_zero]; omega
  rw [abs_eq (by decide)]; omega

theorem Maximal.scale (T : Maximal V v) (H : Bare M V) (hc : V.card = 8) :
    ∃ g, Scale (grid M v) (vol v) g :=
  (balanced H T.mem T.pos).scale (T.nontrivial H hc)

end Tetra
end UniformCount.Columns
