module

public import UniformCount.GlobalMinimum
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The compressed list has an empty lattice hull with respect to
the source lattice. We retain pullback and the original face budgets. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

def Solid (y : I → XYZ) (v : J → XYZ) :=
  ∀ x ∈ (eval y).range, ∀ a, Realizes v a x → (∑ j, a j) ≤ 1 → ∀ j, 0 < a j → v j = x

structure Compressed (y : I → XYZ) (w : I → ℝ) (v : J → XYZ) (u : J → ℝ) : Prop where
  inj : Function.Injective v
  solid : Solid y v
  wt : ∀ j, 0 < u j ∧ u j < 1
  pull : Transfer y w v u
  charge : Charges y w v u
  lat : ∀ j, v j ∈ (eval y).range
  hull : ∀ j, InHull y (v j)

theorem hull_bound {B : ℕ} (hb : ∀ i j, (y i j).natAbs ≤ B) {x} (h : InHull y x) (l) :
    -(B:ℤ) ≤ x l ∧ x l ≤ B := by
  obtain ⟨a,⟨ha,he⟩,hs⟩ := h
  have bound i : -(B:ℝ) ≤ y i l ∧ (y i l:ℝ) ≤ B := by
    have := hb i l
    exact_mod_cast (show -(B:ℤ) ≤ y i l ∧ y i l ≤ B by omega)
  have le := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α := ℝ) B)
  have upper := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (bound j).2 (ha j)
  have lower := sum_le_sum (s := univ) fun j _ => mul_le_mul_of_nonneg_left (bound j).1 (ha j)
  rw [he,← sum_mul] at upper
  rw [he,← sum_mul,mul_neg] at lower
  exact_mod_cast (show -(B:ℝ) ≤ x l ∧ (x l:ℝ) ≤ B by constructor <;> linarith)

theorem Few.compress (H : Few y w c A) :
    ∃ (J : Type) (_ : Fintype J) (v : J → XYZ) (u : J → ℝ),
      Compressed y w v u ∧ 3+(A.card:ℝ) < ∑ j, u j := by
  classical
  let B := (univ.sup fun i => univ.sup fun j => (y i j).natAbs : ℕ)
  have hb (i j) : (y i j).natAbs ≤ B :=
    (le_sup (f := fun j => (y i j).natAbs) (mem_univ j)).trans
      (le_sup (f := fun i => univ.sup fun j => (y i j).natAbs) (mem_univ i))
  let V := (Fintype.piFinset fun _ : Fin 3 => Icc (-(B:ℤ)) B).filter
    (fun x => x ∈ (eval y).range ∧ InHull y x)
  have inside (x) (hx : x ∈ (eval y).range) (hy : InHull y x) : x ∈ V :=
    mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun l => mem_Icc.mpr (hull_bound hb hy l),hx,hy⟩
  have inV (i) : y i ∈ V := inside _ ⟨Pi.single i 1,by simp [eval,Pi.single_apply]⟩
    ⟨_,realizes_self y i,by simp⟩
  let v (j : V) := j.val
  have av (j : V) : v j ∈ (eval y).range := (mem_filter.mp j.property).2.1
  have hv (j : V) : InHull y (v j) := (mem_filter.mp j.property).2.2
  obtain ⟨b,hb,hb',ht,hc⟩ := charges_self (v := v) (fun i => (H.hw i).1)
    (fun i => ⟨_,inV i⟩) (fun _ => rfl)
  obtain ⟨u,hu,hl,hp,hg,hmin⟩ := H.best av hv ht hc hb
  let S := univ.filter fun j => 0 < u j
  let x (i : S) := v i
  have pos (i : S) : 0 < u i := (mem_filter.mp i.property).2
  have lift (t : S → ℝ) : ∃ s : V → ℝ, (∀ i : S, s i = t i) ∧
      (∀ j ∉ S, s j = 0) ∧ ∀ g : V → ℝ, ∑ i, s i*g i = ∑ j : S, t j*g j := by
    let s (j : V) := if h : j ∈ S then t ⟨j,h⟩ else 0
    have hs (i : S) : s i = t i := by simp [s]
    refine ⟨s,hs,fun j hj => by simp [s,hj],fun g => ?_⟩
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [s,hi]),← sum_coe_sort]
    simp only [hs]
  have mass : 3+(A.card:ℝ) < ∑ i : S, u i := by
    rw [sum_coe_sort,sum_subset (subset_univ S) (fun j _ hj =>
      le_antisymm (le_of_not_gt fun h => hj (mem_filter.mpr ⟨mem_univ _,h⟩)) (hu j).1)]
    exact H.weight.trans_eq (hb'.symm.trans hl)
  obtain ⟨r,hr,hm,_⟩ := rational_below pos mass
  refine ⟨S,inferInstance,x,r,⟨fun i j h => Subtype.ext (Subtype.ext h),?_,
    fun i => ⟨(hr i).1,(hr i).2.trans_le (hu i).2⟩,?_,?_,fun i => av i,fun i => hv i⟩,hm⟩
  · intro z hz a ha hs i hi
    obtain ⟨s,hs',ho,he'⟩ := lift a
    have mem := inside _ hz (InHull.combine ha hs (fun j => hv j.val))
    apply hmin ⟨z,mem⟩ s _ _ _ i ((hs' i).symm ▸ hi)
    · intro j
      by_cases hj : j ∈ S
      · let k : S := ⟨j,hj⟩
        exact ⟨(hs' k).symm ▸ ha.1 k,fun _ => pos k⟩
      simp [ho _ hj]
    · simpa using (show (∑ j, s j*1) ≤ 1 by rw [he' (fun _ => 1)]; simpa using hs)
    exact fun l => (he' (fun i => v i l)).trans (ha.2 l)
  · intro t ht ht'
    obtain ⟨s,hs,ho,he⟩ := lift t
    have sum : ∑ i, s i = ∑ i, t i := by simpa using he (fun _ => 1)
    have under : Under u s := by
      intro i
      by_cases h : i ∈ S
      · let j : S := ⟨i,h⟩
        rw [show s i = t j from hs j]
        exact ⟨(ht j).1,fun e => ((ht j).2 e).trans (hr j).2⟩
      simp [ho _ h]
    obtain ⟨a,hf,ha,hcost,hy⟩ := hp s under (ht'.trans_eq sum.symm)
    exact ⟨a,hf,ha,hcost.trans_eq sum,fun l => (hy l).trans (he (fun i => v i l))⟩
  intro U T hT
  refine (sum_le_sum (s := T) fun i _ => (hr i).2.le).trans ?_
  let f : S ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  refine (sum_map T f u).symm.le.trans ?_
  apply hg U (T.map f)
  intro j hj
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
  exact hT k hk

end UniformCount.Columns
