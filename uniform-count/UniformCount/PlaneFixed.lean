module

public import UniformCount.PlaneBudget
public import UniformCount.Defs
import Mathlib.Tactic.Linarith

/-! Convert integer slack into a prescribed fractional contraction,
uniformly in the cyclic order and character. -/

public section
namespace UniformCount.Columns
open Finset Row

variable {I P G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G]
  {w L E n q B : ℕ} {y : I → XY} {tag : P → I} {S : Finset P}

theorem contracted (hL : 1 ≤ L) (a : P → G) (ι : ZMod q →+ G) (π : G →+ Cube n)
    (F : Cube n →+ ZMod n × ZMod n) (A : Finset (ZMod q))
    (hy : Function.Injective y) (hB : ∀ i j, (y i j).natAbs ≤ B)
    (ha : ∀ p ∈ S, F (π (a p)) = reduceXY n (y (tag p)))
    (K : AddSubgroup G) (c : I → G ⧸ K) (hk : K.map π ≤ F.ker)
    (hc : ∀ p ∈ S, c (tag p) = QuotientAddGroup.mk' K (a p))
    (rel : ∀ z, eval y z = 0 → eval c z = 0)
    (adm : Admits tag S c ((QuotientAddGroup.mk' K).comp ι) A w)
    (hr : ∀ (x : (eval y).range) (t : I → ℝ), (∀ j, ∑ i, t i * y i j = (x.val j : ℝ)) →
      ∃ u : I → ℤ, eval y u = x.val ∧ ∀ i, |(u i : ℝ) - t i| ≤ E)
    (hs : ∀ i, L*(w+E+1) ≤ (S.filter fun p => tag p = i).card) :
    PlanarData L B a ι π A S F := by
  refine ⟨I,inferInstance,inferInstance,tag,y,hy,hB,ha,K,c,hk,hc,rel,?_,?_⟩
  · intro i
    exact Nat.cast_pos.mpr (lt_of_lt_of_le (Nat.mul_pos hL (Nat.succ_pos _)) (hs i))
  intro z t ht he x hx
  obtain ⟨u,hu,hbound⟩ := hr ⟨_,z,rfl⟩ t (fun j => by change _ = (eval y z j : ℝ); rw [eval_apply]; exact he j)
  change eval y u = eval y z at hu
  have eq := rel (u-z) (by rw [map_sub,hu,sub_self])
  rw [map_sub,sub_eq_zero] at eq
  refine adm u (fun i => ?_) x (eq.trans hx)
  let N := (S.filter fun p => tag p = i).card
  have h : (L:ℝ)*(w+E+1:ℝ) ≤ N := by exact_mod_cast hs i
  have hL' : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have h₁ := le_of_mul_le_mul_left (h.trans (ht i).1) hL'
  have h₂ := le_of_mul_le_mul_left (h.trans (ht i).2) hL'
  have h₃ := abs_le.mp (hbound i)
  change (w:ℤ) < u i ∧ u i + w ≤ (N:ℤ)
  have hh : (w:ℝ) < u i ∧ (u i:ℝ) + w ≤ N := by constructor <;> linarith
  exact_mod_cast hh

omit [Fintype I] in
theorem left_fibre [DecidableEq P] {U : Finset P} (h : U ⊆ S) (tag : P → I) (i : I) :
    (S.filter fun p => tag p = i).card + U.card ≤
      (U.filter fun p => tag p = i).card + S.card := by
  have sub : (S.filter fun p => tag p = i) ⊆ (U.filter fun p => tag p = i) ∪ (S \ U) := by grind
  have he := (card_le_card sub).trans (card_union_le ..)
  rw [card_sdiff_of_subset h] at he
  have := card_le_card h
  omega

theorem fixed_split [Nonempty I] (y : I → XY) (hy : Function.Injective y)
    (hB : ∀ i j, (y i j).natAbs ≤ B)
    (m L H J X : ℕ) (hm : 1 ≤ m) (hL : 1 ≤ L) (hH : 1 ≤ H) (hJ : 1 ≤ J) :
    ∃ M N : ℕ, ∀ n ≥ N, ∀ [NeZero n] (P G : Type) [DecidableEq P] [AddCommGroup G] [Finite G]
      (q : ℕ) (a : P → G) (ι : ZMod q →+ G) (π : G →+ Cube n), π.ker = ι.range →
      ∀ A : Finset (ZMod q), A.card < m →
      (∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ (F : Cube n →+ ZMod n × ZMod n), Nat.card F.ker ≤ B*n →
      ∀ S : Finset P, S.card ≤ X*n → ∀ tag : P → I,
      (∀ p ∈ S, F (π (a p)) = reduceXY n (y (tag p))) →
      (∀ i, n/H ≤ (S.filter fun p => tag p = i).card) →
      (∀ U ⊆ S, S.card ≤ U.card+n/H →
        n^3 < J * Nat.card (AddSubgroup.closure (↑(U.image (π ∘ a)) : Set (Cube n)))) →
      ∃ U ⊆ S, S.card ≤ U.card+n/H ∧
        (Third F (π ∘ a) U M ∨ PlanarData L B a ι π A U F) := by
  obtain ⟨R,d,⟨f⟩⟩ := frame y
  obtain ⟨E,hr⟩ := round_fibre y
  obtain ⟨D,N,hN⟩ := scaled_budget (m-1).factorial B J R ((X+1)*charge (Fintype.card I) R)
    H L (needed m R) E (Nat.factorial_pos _) hJ hH
  refine ⟨Frame.height B D R d,N,?_⟩
  intro n hn _ P G _ _ _ q a ι π he A hA ha F hf S hx tag hv hs hd
  obtain ⟨t,ht,hb,hsize⟩ := hN n hn
  let C := totalCost J (m-1).factorial B (needed m R) t
  have keep (U) (hu : U ⊆ S) (hl : S.card ≤ U.card+C) (i) :
      R+L*(needed m R*t+E+1) ≤ (U.filter fun p => tag p = i).card := by
    have := left_fibre hu tag i
    have := hs i
    unfold C at hl
    omega
  obtain ⟨U,hu,hl,h⟩ := f.phases hm ht F hf a π he A hA ha hv hb hx (by
    intro U hu hl
    exact ⟨fun i => (Nat.le_add_right ..).trans (keep U hu hl i),hd U hu (by omega)⟩)
  refine ⟨U,hu,by omega,h.imp_right ?_⟩
  rintro ⟨K,hK,c,hc,rel,adm⟩
  exact contracted hL a ι π F A hy hB (fun p hp => hv p (hu hp)) K c hK hc rel adm hr
    (fun i => (Nat.le_add_left ..).trans (keep U hu hl i))

end UniformCount.Columns
