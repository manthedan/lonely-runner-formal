module

public import UniformCount.SupportInterior
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Keep the small real representation and the support of an integral
representation separate. The latter can use arbitrarily large counts,
since mixing recovers strict slack. This property survives averaging
a pair with an integral and fully exposed midpoint. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ} {b : ℝ}

def Expensive (y : I → XYZ) (w : I → ℝ) :=
  ∀ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i < w i) → 0 < ∑ i, t i →
  ∀ (u : I → ℝ) (z : I → ℤ), (∀ i, 0 ≤ u i ∧ (u i = 0 → z i = 0)) →
    (∀ j, ∑ i, t i * y i j = (eval y z j : ℝ)) →
    (∀ j, ∑ i, u i * y i j = (eval y z j : ℝ)) → 1 < ∑ i, t i

theorem Expensive.noCheap (h : Expensive y w) (hw : ∀ i, 0 < w i) : ¬CheapSupport y w := by
  rintro ⟨t,z,hz,ht⟩
  have hf (i) : 0 ≤ t i ∧ t i < w i := by
    by_cases hi : t i = 0
    · simp [hi,hw]
    exact ⟨(hz.1 i).1,(hz.1 i).2.1 hi⟩
  exact ht.not_gt (h t hf hz.2.1 t z (fun i => ⟨(hz.1 i).1,(hz.1 i).2.2⟩) hz.2.2 hz.2.2)

theorem Expensive.average [DecidableEq I] (h : Expensive y (fun _ => b)) {i j : I}
    (hij : i ≠ j) (hex : ExposedPair y i j) (d : I → ℤ)
    (hd : ∀ l, 2 * eval y d l = y i l + y j l) :
    Expensive (fun k => if k = i ∨ k = j then eval y d else y k) (fun _ => b) := by
  let v k := if k = i ∨ k = j then eval y d else y k
  let cut {A : Type} [Zero A] (t : I → A) k := if k = i ∨ k = j then 0 else t k
  have splitR (a : I → ℝ) (l) : (∑ k, a k * v k l) =
      (∑ k, cut a k * y k l)+(a i+a j)*(eval y d l:ℝ) := by
    have hh := replace_two hij (fun k => a k * v k l) (fun k => cut a k * y k l)
      (by intro k hi hj; simp [cut,v,hi,hj])
    simp only [cut,v,or_true,true_or,ite_true,zero_mul,add_zero] at hh
    unfold v cut; linarith
  intro t ht hp u z hu he he'
  let z' := cut z + (z i+z j) • d
  have hz : eval v z = eval y z' := by
    funext l
    unfold z'; rw [map_add,map_zsmul,Pi.add_apply,Pi.smul_apply,zsmul_eq_mul,eval_apply,eval_apply]
    have hh := replace_two hij (fun k => z k * v k l) (fun k => cut z k * y k l)
      (by intro k hi hj; simp [cut,v,hi,hj])
    simp only [cut,v,or_true,true_or,ite_true,zero_mul,add_zero] at hh
    simp only [Int.cast_id]; unfold v cut; linarith
  let s k := if k = i ∨ k = j then (t i+t j)/2 else t k
  have hf (k) : 0 ≤ s k ∧ s k < b := by
    unfold s; split
    · constructor <;> linarith [(ht i).1,(ht j).1,(ht i).2,(ht j).2]
    exact ht k
  have hs : ∑ k, s k = ∑ k, t k := by
    have hh := replace_two hij t s (by intro k hi hj; simp [s,hi,hj])
    simp only [s,or_true,true_or,ite_true] at hh
    unfold s; linarith
  have hval (l) : ∑ k, s k*y k l = (eval y z' l:ℝ) := by
    rw [← hz,← he l]
    have hh := replace_two hij (fun k => t k * v k l) (fun k => s k * y k l)
      (by intro k hi hj; simp [s,v,hi,hj])
    have hd' : 2*(eval y d l:ℝ) = y i l+(y j l:ℝ) := by exact_mod_cast hd l
    simp only [s,v,or_true,true_or,ite_true] at hh
    change (∑ k, s k*y k l) = ∑ k, t k*v k l
    unfold s v
    nlinarith [congrArg (fun a => (t i+t j)*a) hd']
  rw [← hs]
  obtain ⟨a,ha,ha'⟩ := hex
  let r k := cut u k + (u i+u j)*a k
  apply h s hf (hp.trans_eq hs.symm) r z' _ hval
  · intro l
    rw [← hz,← he' l]
    change _ = ∑ k, u k * v k l
    rw [splitR]
    have hd' : ((y i l:ℝ)+y j l)/2 = (eval y d l:ℝ) := by
      have hh : 2*(eval y d l:ℝ) = y i l+(y j l:ℝ) := by exact_mod_cast hd l
      linarith
    simp only [r,add_mul,mul_assoc,sum_add_distrib,← mul_sum,ha',hd']
  intro k
  have hc : 0 ≤ cut u k := by unfold cut; split; exact le_rfl; exact (hu k).1
  have hmul := mul_nonneg (add_nonneg (hu i).1 (hu j).1) (ha k).le
  refine ⟨add_nonneg hc hmul,fun hk => ?_⟩
  unfold r at hk
  have sum := (mul_eq_zero.mp (show (u i+u j)*a k = 0 by linarith)).resolve_right (ha k).ne'
  have hi := (hu i).2 (by linarith [(hu i).1,(hu j).1])
  have hj := (hu j).2 (by linarith [(hu i).1,(hu j).1])
  have zero : cut u k = 0 := by linarith
  simp only [z',hi,hj,add_zero,zero_smul]
  unfold cut at *
  split
  · rfl
  next h => exact (hu k).2 (by simpa [h] using zero)

theorem Expensive.minimal (h : Expensive y (fun _ => b)) :
    ∃ v : I → XYZ, Expensive v (fun _ => b) ∧
      ∀ i j, v i ≠ v j → ExposedPair v i j →
        ¬∃ d : I → ℤ, ∀ l, 2 * eval v d l = v i l + v j l := by
  classical
  let E (x : I → XYZ) := ∑ i, energy (x i)
  have ex : ∃ n : ℕ, ∃ x : I → XYZ, Expensive x (fun _ => b) ∧ (E x).toNat = n :=
    ⟨_,y,h,rfl⟩
  obtain ⟨x,hx,hval⟩ := Nat.find_spec ex
  refine ⟨x,hx,?_⟩
  rintro i j hne he ⟨d,hd⟩
  have hij : i ≠ j := fun e => hne (congrArg x e)
  let v k := if k = i ∨ k = j then eval x d else x k
  have low := Nat.find_min' ex (m := (E v).toNat) ⟨v,hx.average hij he d hd,rfl⟩
  have hp : 0 ≤ E v := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hh := replace_two hij (energy ∘ x) (energy ∘ v) (by intro k hi hj; simp [v,hi,hj])
  change E v + (energy (x i)+energy (x j)) = E x + (energy (v i)+energy (v j)) at hh
  rw [show v i = eval x d by simp [v],show v j = eval x d by simp [v]] at hh
  have hlt : energy (eval x d) + energy (eval x d) < energy (x i)+energy (x j) := by
    unfold energy
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_lt_sum
    · intro k _
      nlinarith [congrArg (· ^ 2) (hd k),sq_nonneg (x i k-x j k)]
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hne
    exact ⟨k,mem_univ _,by nlinarith [congrArg (· ^ 2) (hd k),sq_pos_of_ne_zero (sub_ne_zero.mpr hk)]⟩
  omega

end UniformCount.Columns
