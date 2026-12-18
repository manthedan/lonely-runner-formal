module

public import UniformCount.ConeMix
public import UniformCount.MovingLattice
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! In two dimensions parity compression alone gives a cheap site at
mass above three. The third coordinate stays zero under every pullback.
Below this threshold we will also use the degree-zero supported moment. -/

@[expose] public section
namespace UniformCount.Planar
open Finset Columns Width

abbrev Point := ℤ × ℤ
variable {I : Type} [Fintype I]

def Fits (w t : I → ℝ) := ∀ i, 0 ≤ t i ∧ t i < w i

def Site (x y : I → ℤ) (t : I → ℝ) (z : Point) :=
  dot t x = z.1 ∧ dot t y = z.2

def Open (w : I → ℝ) (x y : I → ℤ) (z : Point) :=
  ∃ t, (∀ i, 0 < t i ∧ t i < w i) ∧ Site x y t z

def Cheap (w : I → ℝ) (x y : I → ℤ) (t : I → ℝ) (z : Point) :=
  Fits w t ∧ (∑ i, t i) ≤ 1 ∧ Site x y t z

theorem planar_cheap (w : I → ℝ) (x y : I → ℤ) (hw : ∀ i, 0 < w i)
    (hm : 3 < ∑ i, w i) :
    ∃ t z, 0 < ∑ i, t i ∧ Cheap w x y t z := by
  classical
  let v (i : I) : XYZ := fun j => if j = 0 then x i else if j = 1 then y i else 0
  obtain ⟨J,inst,r,b,hb,hlen,hp⟩ := particles v w hw hm
  obtain ⟨a,ha,hpar,hzero⟩ := minimize_parity hp
  obtain ⟨u,hu,he,hpull⟩ := merge_particles a hb ha
  let E := univ.image a
  by_contra h
  have test (i : E) (d : ℝ) (hd : 0 < d) (hd' : d ≤ u i) (hd1 : d ≤ 1)
      (p : Point) (hx : d * i.val 0 = (p.1:ℝ)) (hy : d * i.val 1 = (p.2:ℝ)) : False := by
    let t (k : E) := if k = i then d else 0
    have hs : ∑ k, t k = d := by simp [t]
    obtain ⟨s,hs',hp',hc,he'⟩ := hpull t (by
      intro k; unfold t; split
      next h => subst k; exact ⟨hd.le,hd'⟩
      exact ⟨le_rfl,(hu _).le⟩) (hd.trans_eq hs.symm)
    exact h ⟨s,p,hp',hs',hc.trans (hs.le.trans hd1),
      (he' 0).trans (by simpa [t,ite_mul] using hx),
      (he' 1).trans (by simpa [t,ite_mul] using hy)⟩
  have cap (i : E) : u i < 1 := lt_of_not_ge fun hi =>
    test i 1 one_pos hi le_rfl (i.val 0,i.val 1) (one_mul _) (one_mul _)
  have flat (i : E) : i.val 2 = 0 := by
    let t (k : E) := if k = i then u k else 0
    obtain ⟨s,_,_,_,hs⟩ := hpull t (by
      intro k; unfold t; split <;> simp [(hu k).le]) (by simpa [t] using hu i)
    have hh := hs 2
    simp [v,t,ite_mul] at hh
    exact hh.resolve_left (hu i).ne'
  let f (i : E) := (parity i.val 0, parity i.val 1)
  have eq (i : E) : parity i.val 2 = 0 := by simp [parity,flat]
  have inj : Function.Injective f := by
    intro i j hij
    have hh : parity i.val = parity j.val := by
      funext k; fin_cases k
      · exact congrArg Prod.fst hij
      · exact congrArg Prod.snd hij
      · exact (eq i).trans (eq j).symm
    obtain ⟨l,_,hl⟩ := mem_image.mp i.property
    obtain ⟨k,_,hk⟩ := mem_image.mp j.property
    exact Subtype.ext (by rw [← hl,← hk]; exact hpar l k (by rw [hl,hk,hh]))
  have nz (i : E) : f i ≠ 0 := by
    intro hi
    obtain ⟨j,_,hj⟩ := mem_image.mp i.property
    have hz : parity (a j) = 0 := by
      rw [hj]; funext k; fin_cases k
      · exact congrArg Prod.fst hi
      · exact congrArg Prod.snd hi
      · exact eq i
    have hv := hj.symm.trans (hzero j hz)
    exact test i _ (hu i) le_rfl (cap i).le 0 (by simp [hv]) (by simp [hv])
  have hsub : univ.image f ⊆ (univ : Finset (ZMod 2 × ZMod 2)).erase 0 := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_erase.mpr ⟨nz i,mem_univ _⟩
  have hc := card_le_card hsub
  rw [card_image_of_injective _ inj,card_erase_of_mem (mem_univ _),card_univ,card_univ,
    Fintype.card_prod,ZMod.card] at hc
  have hle := sum_le_sum (s := univ) fun i _ => (cap i).le
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hle
  exact (hlen.trans_le (he.symm.le.trans hle)).not_ge
    (by exact_mod_cast (show Fintype.card E ≤ 3 from hc))

theorem planar_hit (w : I → ℝ) (x y : I → ℤ) (hw : ∀ i, 0 < w i)
    (hm : 2 < ∑ i, w i) :
    ∃ t z, 0 < ∑ i, t i ∧ Fits w t ∧ Site x y t z := by
  classical
  let v (i : I) : Fin 2 → ℤ := fun j => if j = 0 then x i else y i
  obtain ⟨S,hS,z,t,ht,he,_⟩ := supported_moment v w 1 (by simp) (by simpa using hm)
  let u i := if h : i ∈ S then t ⟨i,h⟩ else 0
  have hu (i : S) : u i = t i := by simp [u]
  have sum (g : I → ℝ) : ∑ i, u i * g i = ∑ i : S, t i * g i := by
    rw [← sum_subset (subset_univ S) (fun i _ hi => by simp [u,hi]),← sum_coe_sort]
    simp only [hu]
  let p j := ∑ i : S, z i * v i j
  refine ⟨u,(p 0,p 1),?_,fun i => ?_,(sum _).trans (he 0),(sum _).trans (he 1)⟩
  · simpa using (sum (fun _ => 1)).trans_gt (sum_pos (fun i _ => by simpa using (ht i).1)
      (univ_nonempty_iff.mpr hS.to_subtype))
  unfold u; split
  next h => exact ⟨(ht ⟨i,h⟩).1.le,(ht _).2⟩
  exact ⟨le_rfl,hw _⟩

end UniformCount.Planar
