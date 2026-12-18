module

public import UniformCount.SelectionCutoff
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Track the lattice on the face of each column separately from
the real allocation. This permits a choice of mark only after all
replacements, even for particles merged across different marks. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]
    {y : I → XYZ} {v : J → XYZ} {w : I → ℝ} {b : J → ℝ} {q : ℕ}

def Available (y : I → XYZ) (x : XYZ) :=
  ∃ (d : I → ℤ) (u : I → ℝ), eval y d = x ∧
    (∀ i, 0 ≤ u i ∧ (u i = 0 → d i = 0)) ∧ ∀ l, ∑ i, u i * y i l = (x l:ℝ)

theorem available_self (y : I → XYZ) (i : I) : Available y (y i) := by
  classical
  refine ⟨Pi.single i 1,Pi.single i 1,by simp [eval,Pi.single_apply],fun k => ?_,?_⟩
  · by_cases h : k = i <;> simp [h]
  intro l; simp [Pi.single_apply,ite_mul]

theorem available_zero (y : I → XYZ) : Available y 0 :=
  ⟨0,0,map_zero _,by simp,by simp⟩

theorem available_lift (hv : ∀ j, Available y (v j)) :
    ∃ d : J → I → ℤ, ∀ (z : J → ℤ) (t : J → ℝ),
    (∀ j, 0 ≤ t j ∧ (t j = 0 → z j = 0)) →
    (∀ l, ∑ j, t j * v j l = (eval v z l:ℝ)) →
    eval y (eval d z) = eval v z ∧
    ∃ u : I → ℝ, (∀ i, 0 ≤ u i ∧ (u i = 0 → eval d z i = 0)) ∧
      ∀ l, ∑ i, u i * y i l = (eval v z l:ℝ) := by
  choose d a hd ha he using hv
  refine ⟨d,fun z t ht hx => ⟨?_,fun i => ∑ j, t j * a j i,fun i => ?_,fun l => ?_⟩⟩
  · change eval y (∑ j, z j • d j) = ∑ j, z j • v j
    simp only [map_sum,map_zsmul,hd]
  · have nn (j) (_ : j ∈ univ) := mul_nonneg (ht j).1 (ha j i).1
    refine ⟨sum_nonneg nn,fun h => ?_⟩
    change (∑ j, z j • d j) i = 0
    rw [Finset.sum_apply]
    refine sum_eq_zero fun j hj => ?_
    rcases mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp h j hj) with h|h
    · rw [(ht j).2 h,zero_smul]; rfl
    rw [Pi.smul_apply,(ha j i).2 h,smul_zero]
  simp_rw [sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,he]
  exact hx l

theorem Available.trans {x : XYZ} (hx : Available v x) (hv : ∀ j, Available y (v j)) :
    Available y x := by
  obtain ⟨z,t,rfl,ht,he⟩ := hx
  obtain ⟨d,hd⟩ := available_lift hv
  obtain ⟨e,u,hu,he'⟩ := hd z t ht he
  exact ⟨_,u,e,hu,he'⟩

theorem Trapped.pulls {c : I → ZMod q} {A : Finset (ZMod q)}
    (h : Trapped y w c A) (hb : ∀ j, 0 < b j)
    (hp : Pulls y w v b) (hv : ∀ j, Available y (v j)) :
    ∃ a : J → ZMod q, Trapped v b a A := by
  obtain ⟨d,hd⟩ := available_lift hv
  refine ⟨eval c ∘ d,?_⟩
  intro t z hz
  obtain ⟨e,u,hu,he⟩ := hd z t (fun j => ⟨(hz.1 j).1,(hz.1 j).2.2⟩) hz.2.2
  obtain ⟨s,hs,hs',_,hy⟩ := hp t (fun j => ⟨(hz.1 j).1,by
    by_cases hj : t j = 0
    · rw [hj]; exact (hb j).le
    exact ((hz.1 j).2.1 hj).le⟩) hz.2.1
  obtain ⟨r,hr,_,hm⟩ := mix_counts hs (fun i => (hu i).1) one_pos
  have hr' : 0 < ∑ i, r i := by
    by_contra! hh
    have h0 (i) : r i = 0 := le_antisymm
      ((single_le_sum (s := univ) (fun j _ => (hr j).1) (mem_univ i)).trans hh) (hr i).1
    rw [sum_eq_zero (fun i _ => ((hr i).2.2 (h0 i)).2)] at hs'
    exact lt_irrefl _ hs'
  have he' : eval (eval c ∘ d) z = eval c (eval d z) := by
    change (∑ j, z j • eval c (d j)) = eval c (∑ j, z j • d j)
    rw [map_sum]; simp only [map_zsmul]
  rw [he']
  apply h r _ ⟨fun i => ⟨(hr i).1,fun _ => (hr i).2.1,fun h => (hu i).2 ((hr i).2.2 h).1⟩,
    hr',fun l => ?_⟩
  have eq := (hy l).trans (hz.2.2 l)
  rw [e]; exact (hm _ (eq.trans (he l).symm)).trans eq

end UniformCount.Columns
