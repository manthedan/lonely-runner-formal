module

public import UniformCount.SiteFrame
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A least nonzero denominator supplies a prime relation on four
supported sites. Zero coefficients can be filled with the base site. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w t : I → ℝ} {z : I → ℤ}

namespace SiteFrame
variable {v : Basis3} {x : XYZ}

theorem Best.integral_or_prime {base : XYZ} (h : Best y w base v) (x : XYZ) :
    (∃ b : Fin 3 → ℤ, (∑ i, b i • v i) = x ∧ ∀ i, b i ≠ 0 → proj v i x ≠ 0) ∨
    ∃ (p : ℕ) (b : Fin 3 → ℤ) (d : ℤ), p.Prime ∧ (∃ i, ¬(p:ℤ) ∣ b i) ∧
      (∑ i, b i • v i) = (p:ℤ) • (d • x) ∧ ∀ i, b i ≠ 0 → proj v i x ≠ 0 := by
  classical
  let P (n : ℕ) := ∃ (b : Fin 3 → ℤ) (d : ℤ), d.natAbs = n ∧ d ≠ 0 ∧
    (∑ i, b i • v i) = d • x
  have hex : ∃ n, P n := ⟨_,fun i => proj v i x,det v,rfl,h.ne,cramer v x⟩
  obtain ⟨b,d,hd,hn,e⟩ := Nat.find_spec hex
  have active i (hi : b i ≠ 0) : proj v i x ≠ 0 := by
    have hh := congrArg (proj v i) e
    simp only [map_sum,map_zsmul,proj_basis] at hh
    simp only [zsmul_eq_mul,Int.cast_id,mul_ite,mul_zero,
      sum_ite_eq,mem_univ,ite_true] at hh
    exact fun he => mul_ne_zero hi h.ne (hh.trans (by rw [he,mul_zero]))
  by_cases hu : d.natAbs = 1
  · left
    rcases Int.natAbs_eq_iff.mp hu with hu|hu
    · exact ⟨b,by simpa [hu] using e,active⟩
    exact ⟨-b,by simpa [hu,neg_smul,sum_neg_distrib] using congrArg Neg.neg e,
      fun i hi => active _ (by simpa using hi)⟩
  right
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hu
  obtain ⟨k,hk⟩ := Int.natAbs_dvd_natAbs.mp (show (p:ℤ).natAbs ∣ d.natAbs by simpa)
  have nz : k ≠ 0 := by intro h; rw [hk,h,mul_zero] at hn; contradiction
  refine ⟨p,b,k,hp,?_,by rw [e,hk,mul_smul],active⟩
  by_contra! he
  choose u hu using he
  have eq : ∑ i, u i • v i = k • x := by
    apply (smul_right_inj (show (p:ℤ) ≠ 0 by exact_mod_cast hp.ne_zero)).mp
    simpa only [hu,hk,mul_smul,smul_sum] using e
  have hh := Nat.find_min' hex (m := k.natAbs) ⟨_,_,rfl,nz,eq⟩
  rw [← hd,hk,Int.natAbs_mul,Int.natAbs_natCast] at hh
  exact hh.not_gt (by nlinarith [hp.one_lt,Int.natAbs_pos.mpr nz])

structure Circuit (y : I → XYZ) (w : I → ℝ) (v : Basis3) (p : ℕ)
    (b : Fin 4 → ℤ) (T : Fin 4 → I → ℝ) (Z : Fin 4 → I → ℤ) : Prop where
  best : Best y w (eval y (Z 0)) v
  prime : p.Prime
  wit : ∀ i, Witness y w (T i) (Z i)
  interior : ∀ m, 0 < T 0 m
  active : ∀ i : Fin 3, b i.succ ≠ 0 → eval y (Z i.succ)-eval y (Z 0) = v i
  nonzero : ∃ i : Fin 3, ¬(p:ℤ) ∣ b i.succ
  total : ∑ i, b i = 0
  lift : ∃ z, ∑ i, b i • eval y (Z i) = (p:ℤ) • eval y z

def Spanned (y : I → XYZ) (w : I → ℝ) (x : XYZ) :=
  ∃ (v : Basis3) (b : Fin 3 → ℤ), (∑ i, b i • v i) = x ∧
    ∀ i, b i ≠ 0 → Site y w (v i+x)

theorem circuit (ht : Witness y w t z) (hpos : ∀ i, 0 < t i)
    (hv : Best y w (eval y z) v) (g : I → ℤ)
    (fill : ∀ i, proj v i (eval y g) ≠ 0 → Site y w (v i+eval y z))
    (bad : ¬∃ b : Fin 3 → ℤ, (∑ i, b i • v i) = eval y g ∧
      ∀ i, b i ≠ 0 → Site y w (v i+eval y z)) :
    ∃ p b T Z, Circuit y w v p b T Z := by
  classical
  rcases hv.integral_or_prime (eval y g) with ⟨b,e,hb⟩|⟨p,b,d,hp,hi,he,hb⟩
  · exact (bad ⟨b,e,fun i hi => fill i (hb i hi)⟩).elim
  have rep (i) : ∃ s u, Witness y w s u ∧ (b i ≠ 0 → eval y u-eval y z = v i) := by
    by_cases h : b i = 0
    · exact ⟨t,z,ht,fun h' => (h' h).elim⟩
    obtain ⟨s,u,hu,e⟩ := fill i (hb i h)
    exact ⟨s,u,hu,fun _ => by rw [e,add_sub_cancel_right]⟩
  choose s u hu hu' using rep
  refine ⟨p,Fin.cons (-(∑ i, b i)) b,Fin.cons t s,Fin.cons z u,hv,hp,?_,hpos,
    fun i => by simpa using hu' i,by simpa using hi,by simp [Fin.sum_univ_succ],d • g,?_⟩
  · intro i; cases i using Fin.cases with
    | zero => exact ht
    | succ j => simpa using hu j
  have eq (i) : b i • (eval y (u i)-eval y z) = b i • v i := by
    by_cases e : b i = 0
    · simp [e]
    rw [hu' i e]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,neg_smul,sum_smul,map_zsmul]
  rw [← he,← sum_congr rfl (fun i _ => eq i)]
  simp only [smul_sub,sum_sub_distrib]
  abel

end SiteFrame

end UniformCount.Columns
