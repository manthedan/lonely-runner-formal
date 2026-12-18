module

public import UniformCount.AxisReserve
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Finish the exclusion of cheap global sites. At most one projected
line may need trimming. Any such trim is confined to the same plane
as the axis counts, and there is enough budget to perform it. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {t w d : I → ℝ} {z : I → ℤ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {p r : Point}

namespace AxisBasis.Reserve
variable {B : AxisBasis y} (R : B.Reserve w t d)
include R

theorem large (H : Tight y w c A) (ht : Cheap y w t B.e) (h : Center.Frame p r)
    (hm : 2 < Center.mass B.v (w-d) p) :
    Confined (B.plane p) t ∧ (∀ i ∈ B.plane p, B.v i ≠ 0) ∧
      ∀ q s, Center.Frame q s → Confined (B.plane q) t → B.plane q = B.plane p := by
  classical
  have le := B.side_bound R.zero R.le p
  have hs : 2 < (B.side p).card := by exact_mod_cast hm.trans_le (le.trans (H.set_weight _))
  have conf : Confined (B.plane p) t := by_contra fun e => hs.not_ge (B.few_side H ht.hull h e)
  have eq : B.side p = B.plane p := eq_of_subset_of_card_le (filter_subset _ _) (by
    have := H.flat_card (B.flat H.apart h.ne); omega)
  have nz i (hi : i ∈ B.plane p) : B.v i ≠ 0 := ((B.mem_side ..).mp (eq.symm ▸ hi)).2
  refine ⟨conf,nz,fun q s g hc => ?_⟩
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht.pos.ne'
  have hp := (ht.fit i).1.lt_of_ne (Ne.symm hi)
  have ne := nz i (conf.mem hp)
  exact (g.same ((B.mem_plane ..).mp (hc.mem hp)) ne (v := B.v)).symm.trans
    (h.same ((B.mem_plane ..).mp (conf.mem hp)) ne)

theorem trim (H : Tight y w c A) (ht : Cheap y w t B.e) :
    ∃ b, B.Reserve w t b ∧ Center.Cap B.v (w-b) 2 := by
  classical
  by_cases hc : Center.Cap B.v (w-d) 2
  · exact ⟨d,R,hc⟩
  unfold Center.Cap at hc; push Not at hc
  obtain ⟨p,r,h,hm⟩ := hc
  obtain ⟨conf,nz,uniq⟩ := R.large H ht h hm
  let S := B.plane p
  let L := Center.mass B.v (w-d) p
  have l2 : 2 < L := hm
  have pl : 0 < L := by linarith
  let f := 2/L
  have pf : 0 < f := by unfold f; positivity
  have lf : f ≤ 1 := (div_le_one pl).mpr l2.le
  let b i := if i ∈ S then w i - f*(w i-d i) else d i
  have le i : d i ≤ b i := by
    unfold b; split
    · linarith [mul_le_of_le_one_left (sub_nonneg.mpr (R.fit i).2) lf]
    exact le_rfl
  have off i (hi : B.v i ≠ 0) : b i < w i := by
    unfold b; split
    · exact sub_lt_self _ (mul_pos pf (sub_pos.mpr (R.off i hi)))
    exact R.off i hi
  have eq (i) (hi : i ∉ S) : b i = 0 := by
    unfold b; rw [ite_eq_right hi]; exact R.support p conf i hi
  have mass : ∑ i ∈ S, (w-b) i = 2 := by
    calc
      _ = ∑ i ∈ S, f*(w-d) i := sum_congr rfl fun i hi => by
        simp only [Pi.sub_apply,b,ite_eq_left hi]; ring
      _ = f*L := (mul_sum ..).symm
      _ = 2 := div_mul_cancel₀ _ pl.ne'
  have cost : ∑ i, b i ≤ 1 := by
    rw [← sum_subset (subset_univ S) (fun i _ hi => eq i hi)]
    have cap : (S.card:ℝ) ≤ 3 := by exact_mod_cast H.flat_card (B.flat H.apart h.ne)
    simp only [Pi.sub_apply,sum_sub_distrib] at mass
    linarith [H.set_weight S]
  obtain ⟨u,hu,he⟩ := R.step
  refine ⟨b,⟨fun i => ⟨(R.fit i).1.trans (le i),?_⟩,cost,fun i hi => ?_,off,
    ⟨u,fun i => ⟨(hu i).1,(hu i).2.trans (le i)⟩,he⟩,fun q hc i hi => ?_⟩,fun q s g => ?_⟩
  · by_cases hi : i ∈ S
    · exact (off i (nz i hi)).le
    rw [eq i hi]; exact (H.hw i).1.le
  · have hn : i ∉ S := fun e => nz i e hi
    simp only [b,ite_eq_right hn,R.axis i hi]
  · by_cases hq : q = 0
    · exact (hi (by simp [hq,Center.det])).elim
    obtain ⟨a,l,k,m,hmp,ee⟩ := Center.frame_of_ne hq
    have same : B.plane q = B.plane a := k.same (by rw [ee,Center.det_mul,Center.det_self,mul_zero]) hq
    rw [same] at hc hi
    exact eq i (fun e => hi ((uniq a l k hc).symm ▸ e))
  by_cases hq : 2 < Center.mass B.v (w-d) q
  · have same := uniq q s g (R.large H ht g hq).1
    change ∑ i ∈ B.plane q, (w-b) i ≤ 2
    rw [same]; exact mass.le
  exact (sum_le_sum fun i _ => sub_le_sub_left (le i) (w i)).trans (le_of_not_gt hq)

theorem wide (H : Tight y w c A) (ht : Cheap y w t B.e)
    (desc : ∀ z b, eval y z = eval y b → eval c z = eval c b)
    (h : Center.Frame p r) (hk : B.mark c p = 0)
    (hm : 1 < Center.mass B.v (w-d) p) :
    (∑ i, w i)-1-1 ≤ Center.breadth B.v (w-d) p := by
  have conf : Confined (B.plane p) t := by
    by_contra hn
    exact hm.not_ge ((B.side_bound R.zero R.le p).trans (B.kernel_side H ⟨ht.fit,ht.value⟩ (H.cheap_zero ht) h hn hk))
  have eq : Center.breadth B.v d p = 0 := by
    refine sum_eq_zero fun i _ => ?_
    by_cases e : i ∈ B.plane p
    · simp [(B.mem_plane ..).mp e]
    rw [R.support p conf i e,zero_mul]
  rw [Center.breadth_sub,eq,sub_zero]
  linarith [Center.side_bound (fun i => (H.hw i).1.le) B.v p,B.kernel_bound H ht desc h hk]

end AxisBasis.Reserve

structure Few (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q))
    : Prop extends Tight y w c A where
  few : A.card = 2 ∨ A.card = 3
  desc : ∀ z b, eval y z = eval y b → eval c z = eval c b

theorem Few.no_cheap (H : Few y w c A) (ht : Cheap y w t z) : False := by
  let : NeZero q := ⟨H.hq.ne'⟩
  have hn : eval y z ≠ 0 := fun e =>
    H.pointed (fun i => (ht.fit i).1) ht.pos (by simp [ht.value,e])
  obtain ⟨B,s,hs⟩ := AxisBasis.exists_basis (P := fun a => ∃ u, Cheap y w u a) ⟨_,ht⟩ hn H.rank
    (by rintro a ⟨u,hu⟩ x f hf hf' e; exact ⟨_,hu.scale hf hf'.le e⟩)
  obtain ⟨d,R⟩ := B.reserve H.toTight hs
  obtain ⟨b,R',hc⟩ := R.trim H.toTight hs
  exact Center.escape R'.left R'.zero hc (by linarith [H.weight]) R'.total
    H.avoid H.few H.period (fun _ _ h hk => R'.wide H.toTight hs H.desc h hk)
    (R'.mark H.toTight hs)

end UniformCount.Columns
