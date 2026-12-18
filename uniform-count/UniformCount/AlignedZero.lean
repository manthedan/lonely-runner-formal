module

public import UniformCount.AlignedProjection
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A forbidden zero diagonal gives a trapped planar projection.
The resized face is light, all other heavy lines are nonzero, and
every open projected site lifts to an interior site. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {z : I → ℤ} {a b l : J}
  {i j k : I} {r s β ε : ℝ}

omit [Fintype I] [DecidableEq I] in
theorem centered_scale {u v : I → Point} {g : I → ℝ} (hg : ∀ i, 0 < g i)
    (he : ∀ i, Center.real (u i) = g i • Center.real (v i)) (i) (p) :
    Center.det p (u i) = 0 ↔ Center.det p (v i) = 0 := by
  have eq : (Center.det p (u i):ℝ) = g i*Center.det p (v i) := by
    have eq1 : ((u i).1:ℝ) = g i*(v i).1 := congrArg Prod.fst (he i)
    have eq2 : ((u i).2:ℝ) = g i*(v i).2 := congrArg Prod.snd (he i)
    unfold Center.det; push_cast; rw [eq1,eq2]; ring
  exact_mod_cast (show (Center.det p (u i):ℝ) = 0 ↔ (Center.det p (v i):ℝ) = 0 by
    rw [eq,mul_eq_zero,or_iff_right (hg i).ne'])

theorem Aligned.no_zero (L : Aligned y w c A v u i j k a b l z r s β ε)
    (hz : eval c z = 0) : False := by
  have D := L.X.D
  have H := D.base
  have E := L.X.E
  let : NeZero q := ⟨H.hq.ne'⟩
  obtain ⟨B,he⟩ := L.basis
  have h0 : eval c B.e = 0 := (H.desc _ _ he).trans hz
  obtain ⟨V,hV⟩ := L.resize (B := B)
  let g m := if m = j then ε*s else 1
  have pg m : 0 < g m := by unfold g; split; exact mul_pos L.pe E.ps; exact one_pos
  have nn m : V m ≠ 0 := by
    intro h
    have eq : g m • Center.real (B.v m) = 0 := by exact (hV m).symm.trans (by rw [h,map_zero])
    have h' := (smul_eq_zero.mp eq).resolve_left (pg m).ne'
    exact L.nonzero he m (Prod.ext (by simpa using congrArg Prod.fst h')
      (by simpa using congrArg Prod.snd h'))
  have line (p) : Center.line V p = B.plane p := by
    ext m; simp only [AxisBasis.plane,Center.line,mem_filter,centered_scale pg hV]
  obtain ⟨t,ht,conf,ti,te⟩ := L.reserve
  have ht' : Lift y w t B.e := ⟨ht.1,fun m => by rw [he,ht.2]⟩
  let d : I → ℝ := t-Pi.single j (t j)
  have di : d i = t i := by simp [d,E.ij]
  have dj : d j = 0 := by simp [d]
  have dk : d k = t k := by simp [d,E.jk.symm]
  have fit m : 0 ≤ d m ∧ d m < w m := by
    by_cases h : m = j
    · subst m; rw [dj]; exact ⟨le_rfl,(H.hw j).1⟩
    simpa [d,h] using ht.1 m
  have cost : ∑ m, d m = 1 := by
    have sum : ∑ m, t m = t i+t j+t k := by simpa using E.sum conf (fun _ => 1)
    simp [d,sum_sub_distrib,sum]; linarith
  let W := w-d
  have pos m : 0 < W m := sub_pos.mpr (fit m).2
  have le m : W m ≤ w m := sub_le_self _ (fit m).1
  have mass : (A.card:ℝ)+2 < ∑ m, W m := by
    simp only [W,Pi.sub_apply,sum_sub_distrib,cost]; linarith [H.weight]
  have transverse {p q} (h : Center.Frame p q) (hm : 1 < Center.mass V W p) :
      B.plane p ≠ {i,j,k} := by
    intro eq
    unfold Center.mass at hm
    rw [line,eq,sum_insert (by simp [E.ij,E.ik]),sum_pair E.jk] at hm
    simp only [W,Pi.sub_apply,di,dj,dk] at hm
    linarith [L.light]
  have bd (p) : Center.mass V W p ≤ ∑ m ∈ B.side p, w m := by
    unfold Center.mass
    rw [line]
    exact B.side_bound (fun i h => (L.nonzero he i h).elim) le p
  have cap : Center.Cap V W 2 := by
    intro p q h
    by_contra! hh
    have ne := transverse h (by linarith)
    obtain ⟨s,hs,hc⟩ := D.comp.hull l
    have hp : HullPoint y B.e s := ⟨hs.1,hc,fun m => by rw [hs.2,he,D.eq]⟩
    have hc' := B.few_side H.toTight hp h (fun hc => ne
      (L.same he h ⟨hp.1,fun l => by rw [hp.2.2,he]⟩ hc))
    exact hh.not_ge ((bd p).trans ((H.set_weight _).trans (by exact_mod_cast hc')))
  have active (p q) (h : Center.Frame p q) (hk : B.mark c p = 0) (hm : 1 < Center.mass V W p) :
      (∑ m, W m)-1 ≤ Center.breadth V W p := by
    exfalso
    exact hm.not_ge ((bd p).trans (B.kernel_side H.toTight ht' h0 h
      (fun hc => transverse h hm (L.same he h ⟨fun m => (ht.1 m).1,ht.2⟩ hc)) hk))
  apply Center.escape (fun m => (pos m).le) (fun m h => (nn m h).elim) cap
    mass le_rfl H.avoid H.few H.period active
  intro f hf x hx
  have fit' m := (hf m).resolve_left fun e => (pos m).ne' e.1
  let b m := f m*g m
  have eq : Center.mix B.v b = Center.real x := by
    rw [← hx]
    simp only [Center.mix,hV,b,g,mul_smul]
  obtain ⟨a,z,ha,hz,he⟩ := B.lift ht'.2 h0 eq Int.ceil
  have pa : 0 ≤ a := by rw [ha]; exact sub_nonneg.mpr (Int.le_ceil _)
  have la : a ≤ 1 := by rw [ha]; linarith [Int.ceil_lt_add_one (∑ m, b m*B.u m 0)]
  have under m : 0 < b m+a*t m ∧ b m+a*t m < w m := by
    have pb : 0 < b m := mul_pos (fit' m).1 (pg m)
    have lb : b m < w m-t m := by
      by_cases e : m = j
      · subst m
        have hh := (fit' j).2
        simp only [W,Pi.sub_apply,dj,sub_zero] at hh
        simp only [b,g,ite_true]
        linarith [mul_lt_mul_of_pos_right hh (mul_pos L.pe E.ps)]
      simpa [W,d,e,b,g] using (fit' m).2
    exact ⟨add_pos_of_pos_of_nonneg pb (mul_nonneg pa (ht.1 m).1),
      by linarith [mul_le_of_le_one_left (ht.1 m).1 la]⟩
  rw [← hz]
  exact H.open_mark ⟨_,under,fun _ => rfl⟩ he

theorem Conflict.no_zero {S : Finset I} (D : Conflict y w c A v u S a b l z)
    (hz : eval c z = 0) : False := by
  obtain ⟨i,j,k,r,hd,rfl⟩ := D.triangle
  obtain ⟨a,b,α,β,δ,ε,X⟩ := D.cross (D.base.axes hd)
  exact X.cases.elim (fun L => L.no_zero hz) (fun L => L.no_zero hz)

end UniformCount.Columns
