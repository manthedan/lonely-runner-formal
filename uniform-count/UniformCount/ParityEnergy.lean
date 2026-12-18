module

public import UniformCount.LatticeRound
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A discrete version of the compression in cyclic selection §8.
All particles have the same capacity. Averaging two of equal parity
preserves every attainable vector and its cost under pullback. Halving
one even particle can reduce cost. Minimize a natural number. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

abbrev XYZ := Fin 3 → ℤ

def parity (x : XYZ) : Fin 3 → ZMod 2 := fun j => x j

variable {I J : Type} [Fintype I] [Fintype J]

def Pulls (y : I → XYZ) (w : I → ℝ) (v : J → XYZ) (b : J → ℝ) :=
  ∀ t : J → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ b j) → 0 < ∑ j, t j →
    ∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ s i < w i) ∧ 0 < ∑ i, s i ∧ (∑ i, s i) ≤ ∑ j, t j ∧
      ∀ k, ∑ i, s i * y i k = ∑ j, t j * v j k

def energy (x : XYZ) := ∑ j, (x j)^2

theorem midpoint (x y : XYZ) (h : parity x = parity y) :
    ∃ z : XYZ, (∀ j, 2*z j = x j + y j) ∧ (x ≠ y → energy z + energy z < energy x + energy y) := by
  have he (j) : ∃ a : ℤ, 2*a = x j+y j := by
    obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub (x j) (y j) 2).mp (congrFun h j)
    exact ⟨x j+k,by omega⟩
  choose z hz using he
  refine ⟨z,hz,fun hne => ?_⟩
  unfold energy
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_lt_sum
  · intro j _
    have := congrArg (· ^ 2) (hz j)
    nlinarith [sq_nonneg (x j-y j)]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hne
  refine ⟨j,mem_univ _,?_⟩
  have := congrArg (· ^ 2) (hz j)
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hj)]

variable {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {b : ℝ}

theorem replace_two [DecidableEq J] {A : Type} [AddCommGroup A] {i j : J} (h : i ≠ j)
    (f g : J → A) (he : ∀ k, k ≠ i → k ≠ j → g k = f k) :
    (∑ k, g k) + (f i+f j) = (∑ k, f k) + (g i+g j) := by
  let S := (univ.erase i).erase j
  have split (u : J → A) : (∑ k, u k) = ∑ k ∈ S, u k + (u i+u j) := by
    unfold S
    rw [add_comm (u i),← add_assoc,sum_erase_add _ _ (by simp [Ne.symm h]),sum_erase_add _ _ (mem_univ _)]
  have hs : ∑ k ∈ S, g k = ∑ k ∈ S, f k :=
    sum_congr rfl fun k hk => he k (mem_erase.mp (mem_of_mem_erase hk)).1 (mem_erase.mp hk).1
  rw [split g,split f,hs,add_right_comm]

theorem minimize_parity (h : Pulls y w v (fun _ => b)) :
    ∃ x : J → XYZ, Pulls y w x (fun _ => b) ∧
      (∀ i j, parity (x i) = parity (x j) → x i = x j) ∧
      ∀ i, parity (x i) = 0 → x i = 0 := by
  classical
  let E (x : J → XYZ) := ∑ i, energy (x i)
  have ex : ∃ n : ℕ, ∃ x : J → XYZ, Pulls y w x (fun _ => b) ∧ (E x).toNat = n :=
    ⟨_,v,h,rfl⟩
  obtain ⟨x,hx,hval⟩ := Nat.find_spec ex
  have low (u : J → XYZ) (hu : Pulls y w u (fun _ => b)) : E x ≤ E u := by
    have := Nat.find_min' ex (m := (E u).toNat) ⟨u,hu,rfl⟩
    have hp : 0 ≤ E u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    omega
  refine ⟨x,hx,?_,?_⟩
  · intro i j he
    by_contra hne
    have hij : i ≠ j := fun h => hne (congrArg x h)
    obtain ⟨z,hz,hl⟩ := midpoint _ _ he
    let u k := if k = i ∨ k = j then z else x k
    have hp : Pulls y w u (fun _ => b) := by
      intro t ht hpos
      let r k := if k = i ∨ k = j then (t i+t j)/2 else t k
      have hr (k) : 0 ≤ r k ∧ r k ≤ b := by
        unfold r; split
        · constructor <;> linarith [(ht i).1,(ht i).2,(ht j).1,(ht j).2]
        exact ht k
      have eq : ∑ k, r k = ∑ k, t k := by
        have hh := replace_two hij t r (by intro k hi hj; simp [r,hi,hj])
        simp only [r,or_true,true_or,ite_true] at hh
        unfold r; linarith
      obtain ⟨s,hs,hp,hc,hy⟩ := hx r hr (eq.symm ▸ hpos)
      refine ⟨s,hs,hp,hc.trans_eq eq,fun l => (hy l).trans ?_⟩
      have hh := replace_two hij (fun k => t k * u k l) (fun k => r k * x k l)
        (by intro k hi hj; simp [r,u,hi,hj])
      apply add_right_cancel (b := t i * u i l + t j * u j l)
      rw [hh]
      have hz' : 2*(z l:ℝ) = x i l + (x j l:ℝ) := by exact_mod_cast hz l
      simp only [u,r,or_true,true_or,ite_true]
      nlinarith [congrArg (fun a => (t i+t j)*a) hz']
    have hh := replace_two hij (energy ∘ x) (energy ∘ u) (by intro k hi hj; simp [u,hi,hj])
    change E u + (energy (x i)+energy (x j)) = E x + (energy (u i)+energy (u j)) at hh
    rw [show u i = z by simp [u],show u j = z by simp [u]] at hh
    have := low u hp
    have := hl hne
    omega
  intro i he
  by_contra hne
  obtain ⟨z,hz,hl⟩ := midpoint (x i) 0 (by rw [he]; ext; simp [parity])
  let u k := if k = i then z else x k
  have hp : Pulls y w u (fun _ => b) := by
    intro t ht hpos
    let r k := if k = i then t k/2 else t k
    have hr (k) : 0 ≤ r k ∧ r k ≤ t k ∧ t k ≤ 2*r k := by
      unfold r; split <;> refine ⟨?_,?_,?_⟩ <;> linarith [(ht k).1]
    have hr' : 0 < ∑ k, r k := by
      have hh := sum_le_sum (s := univ) fun k _ => (hr k).2.2
      rw [← mul_sum] at hh; linarith
    obtain ⟨s,hs,hp,hc,hy⟩ := hx r (fun k => ⟨(hr k).1,(hr k).2.1.trans (ht k).2⟩) hr'
    refine ⟨s,hs,hp,hc.trans (sum_le_sum fun k _ => (hr k).2.1),fun l =>
      (hy l).trans (sum_congr rfl fun k _ => ?_)⟩
    by_cases he : k = i
    · subst k
      have hz' : 2*(z l:ℝ) = x i l := by exact_mod_cast (show 2*z l = x i l by simpa using hz l)
      simp [u,r,← hz']; ring
    simp [u,r,he]
  have hlt : energy z < energy (x i) := by
    have := hl hne
    have hz0 : energy 0 = 0 := by simp [energy]
    have : 0 ≤ energy z := sum_nonneg fun _ _ => sq_nonneg _
    omega
  apply (low u hp).not_gt
  apply sum_lt_sum
  · intro k _; unfold u; split
    next h => subst k; exact hlt.le
    exact le_rfl
  exact ⟨i,mem_univ _,by simpa [u] using hlt⟩

end UniformCount.Columns
