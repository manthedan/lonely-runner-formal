module

public import UniformCount.ConeMix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The remaining geometric selection problem. The compressed seven
columns must not be assumed to inherit support automatically. The map
back to the original list guarantees only real feasibility and cost. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

/-- The only alternatives above two allowed marks are a cheap point
on a proper face with no supported representation, or exactly three
allowed marks and the seven-parity configuration. -/
def Boundary (y : I → XYZ) (w : I → ℝ) (k : ℕ) : Prop :=
  k ≤ 2 ∨
  (∃ (t : I → ℝ) (x : XYZ), (∀ i, 0 ≤ t i ∧ t i < w i) ∧ 0 < ∑ i, t i ∧
    (∑ i, t i) ≤ 1 ∧ (∀ j, ∑ i, t i * y i j = (x j:ℝ)) ∧
    x ≠ 0 ∧ x ∈ (eval y).range ∧
    ¬∃ (u : I → ℝ) (z : I → ℤ), (∀ i, 0 ≤ u i ∧ (u i = 0 → z i = 0)) ∧
      (∀ j, ∑ i, u i * y i j = (x j:ℝ)) ∧ eval y z = x) ∨
  (k = 3 ∧ ∃ (E : Finset XYZ) (u : E → ℝ), E.card = 7 ∧
    (∀ x ∈ E, parity x ≠ 0) ∧ Set.InjOn parity E ∧
    (∀ i, 0 < u i ∧ u i < 1) ∧ 6 < ∑ i, u i ∧ Pulls y w (fun i : E => i.val) u)

theorem boundary {k : ℕ} (hw : ∀ i, 0 < w i) (hm : 3+(k:ℝ) < ∑ i, w i)
    (hgen : ∀ t : I → ℝ, ∀ x : XYZ, (∀ j, ∑ i, t i * y i j = (x j:ℝ)) → x ∈ (eval y).range)
    (hc : ∀ t z, Witness y w t z → (∑ i, w i) ≤ 2+(k:ℝ)+(∑ i, t i)) : Boundary y w k := by
  by_cases h : k ≤ 2
  · exact Or.inl h
  right
  by_cases he : ∀ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i < w i) → 0 < ∑ i, t i →
      ∀ x : XYZ, (∀ j, ∑ i, t i * y i j = (x j : ℝ)) → 1 < ∑ i, t i
  · have hl : 6 ≤ 3+(k:ℝ) := by
      have : (3:ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      linarith
    obtain ⟨hu,E,u,hE,hz,hi,hw',hs,hp⟩ := parity_compression hw hl hm he
    have : k < 4 := by exact_mod_cast (show (k:ℝ) < 4 by linarith)
    exact Or.inr ⟨by omega,E,u,hE,hz,hi,hw',hl.trans_lt hs,hp⟩
  push Not at he
  obtain ⟨t,ht,hp,x,hx,hs⟩ := he
  have hn : ¬∃ (u : I → ℝ) (z : I → ℤ), (∀ i, 0 ≤ u i ∧ (u i = 0 → z i = 0)) ∧
      (∀ j, ∑ i, u i * y i j = (x j:ℝ)) ∧ eval y z = x := by
    rintro ⟨u,z,hu,he,rfl⟩
    linarith [face_cost hc t ht hp u z hu hx he]
  refine Or.inl ⟨t,x,ht,hp,hs,hx,?_,hgen t x hx,hn⟩
  rintro rfl
  exact hn ⟨t,0,fun i => ⟨(ht i).1,fun _ => rfl⟩,hx,map_zero _⟩

/-- Exclusion on positive weights, numbered by the number of allowed
marks. There are no zero-mark or empty-set base cases left to check. -/
def Critical (k : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (y : I → XYZ) (w : I → ℝ), (∀ i, 0 < w i ∧ w i ≤ 1) →
    3+(k:ℝ) < ∑ i, w i → ∀ q : ℕ, 0 < q → ∀ c : I → ZMod q, ∀ A : Finset (ZMod q),
    A.card = k → 0 ∉ A → Trapped y w c A →
    (∀ x, (∀ a ∈ A, a+x ∈ A) → x = 0) →
    (∀ r : I → ℝ, (∀ i, 0 ≤ r i ∧ r i < w i) → (∑ i, r i) ≤ 1 →
      ∀ a ∈ A, ∃ t z, Witness y (w-r) t z ∧ eval c z = a) →
    (∀ t : I → ℝ, ∀ x : XYZ, (∀ j, ∑ i, t i * y i j = (x j:ℝ)) → x ∈ (eval y).range) →
    (∀ t z, Witness y w t z → (∑ i, w i) ≤ 2+(k:ℝ)+(∑ i, t i)) →
    Boundary y w k → False

theorem smaller_of_critical (m : ℕ) (h : ∀ k, 1 ≤ k → k < m → Critical k) : Smaller m := by
  classical
  induction m with
  | zero => intro I _ y w hw q hq c A hl; omega
  | succ m ih =>
    intro I _ y w hw q hq c A hl h0 hm ht
    have prev := ih (fun k hk hl => h k hk (by omega))
    by_cases hlt : A.card < m
    · exact prev I y w hw q hq c A hlt h0 hm ht
    have eq : A.card = m := by omega
    subst m
    obtain ⟨y,ht,hgen⟩ := normalize_trapped ht
    obtain ⟨t,z,hz,_⟩ := polynomial_witness y w 1 (by simp)
      (by simp; linarith [Nat.cast_nonneg (α := ℝ) A.card])
    have ne : A.Nonempty := ⟨_,ht t z hz⟩
    have cost := cost_gap hq hw h0 hm ht prev
    refine h _ (card_pos.mpr ne) (Nat.lt_succ_self _) I y w (fun i => ⟨hw i,?_⟩)
      hm q hq c A rfl h0 ht (selection_period hq hw ne h0 hm ht prev)
      (selection_survival hq h0 hm ht prev) hgen cost (boundary hw hm hgen cost)
    by_contra! hi
    let r (j) : ℝ := if i = j then 1 else 0
    let u (j) : ℤ := if i = j then 1 else 0
    have hh : Witness y w r u := by
      refine ⟨fun j => ?_,by simp [r],fun k => ?_⟩
      · by_cases he : i = j
        · subst j; simp [r,u,hi]
        simp [r,u,he]
      rw [eval_apply]; simp [r,u,ite_mul]
    simpa [r] using selection_cost hq hw h0 hm ht prev _ _ hh

theorem selection_of_critical {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ k, 1 ≤ k → k < m → Critical k) : Selection m := by
  classical
  intro I _ y w hw hw' q hq c A hA h0
  let S := univ.filter fun i => 0 < w i
  have hs : ∑ i : S, w i = ∑ i, w i := by
    rw [sum_coe_sort]
    apply sum_subset (subset_univ S)
    intro i _ hi
    exact le_antisymm (le_of_not_gt fun he => hi (mem_filter.mpr ⟨mem_univ _,he⟩)) (hw _)
  have hlt : (A.card:ℝ)+1 ≤ m := by exact_mod_cast hA
  by_contra hf
  apply smaller_of_critical m h S (fun i => y i) (fun i => w i)
    (fun i => (mem_filter.mp i.property).2) q (hm.trans hq) (fun i => c i) A hA h0 (by rw [hs]; linarith)
  intro t z hz
  obtain ⟨s,u,h',he⟩ := Witness.extend (y := y) (w := w) S hz c
  obtain ⟨U,hU,u',s',ht,hy,hc⟩ := h'.restrict c
  by_contra hn
  exact hf ⟨U,hU,u',s',ht,hy,by rwa [hc,he]⟩

end UniformCount.Columns
