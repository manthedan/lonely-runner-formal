module

public import UniformCount.AxisLift
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A plane of mass above two carries its diagonal site, so the
character cannot vanish on such a plane. -/

@[expose] public section
namespace UniformCount.Columns
open Finset
open Planar (Point)

variable {I : Type} [Fintype I] {y : I → XYZ} {t w : I → ℝ}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {p r : Point}
  {S : Finset I} {i j k : I}

theorem Diagonal.site [DecidableEq I] {a : ℝ} (h : Diagonal y i j k a)
    (hw : ∀ l, 0 < w l ∧ w l < 1) (hi : a*(1-w k) < w i) (hj : 1 < w j+w k) :
    ∃ t, Witness y w t (Pi.single k 1) ∧ Confined {i,j,k} t := by
  have ha := h.2.2.2.1
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min (show 1-w k < w i/a by
    rw [lt_div_iff₀ ha,mul_comm]; exact hi) (show 1-w k < w j by linarith))
  have hp := (sub_pos.mpr (hw k).2).trans hx
  obtain ⟨xi,xj⟩ := lt_min_iff.mp hx'
  have xk := sub_pos.mpr (xj.trans (hw j).2)
  let t := tri i j k (x*a) x (1-x)
  have fit := h.under (fun l => (hw l).1) ((lt_div_iff₀ ha).mp xi) xj (by linarith : 1-x < w k)
  refine ⟨t,⟨fun l => ⟨tri_nonneg (mul_pos hp ha).le hp.le xk.le l,fun _ => fit l,fun he => ?_⟩,
    by unfold t; rw [tri_total]; positivity,fun l => ?_⟩,fun m hm => ?_⟩
  · by_cases e : l = k
    · subst l; unfold t at he; rw [h.at_tri.2.2] at he; exact (xk.ne' he).elim
    simp [e]
  · unfold t; rw [tri_sum,show eval y (Pi.single k 1) = y k by simp [eval,Pi.single_apply],
      h.2.2.2.2.2 l]; ring
  simp only [mem_insert,mem_singleton,not_or] at hm
  simp [t,tri,hm.1,hm.2.1,hm.2.2]

namespace Tight
variable (H : Tight y w c A)
include H

theorem set_weight (S : Finset I) : ∑ i ∈ S, w i ≤ (S.card:ℝ) :=
  (sum_le_sum (s := S) fun i _ => (H.hw i).2.le).trans (by simp)

theorem flat_card (hs : Flat y S) : S.card ≤ 3 := by
  by_cases h : 1 < S.card
  · obtain ⟨i,hi,j,hj,e⟩ := one_lt_card.mp h
    exact H.size hs hi hj e
  omega

theorem full_plane [DecidableEq I] (hs : Flat y S) (hm : 2 < ∑ i ∈ S, w i) :
    ∃ i j k a, Diagonal y i j k a ∧ S = {i,j,k} ∧ a*(1-w k) < w i ∧ 1 < w j+w k := by
  have cap := H.flat_card hs
  have size : 2 < S.card := by exact_mod_cast hm.trans_le (H.set_weight S)
  obtain ⟨i,hi,j,hj,k,hk,a,h⟩ := H.hv.triangle H.hi H.hn (show S.card = 3 by omega)
    (fun l hl m hm n hn => (hs _ hl _ hm _).mpr (.inl hn))
  have e := h.eq_set hi hj hk cap
  refine ⟨i,j,k,a,h,e,?_⟩
  rw [e,sum_insert (by simp [h.1,h.2.1]),sum_pair h.2.2.1] at hm
  exact ⟨(mul_le_of_le_one_left (sub_nonneg.mpr (H.hw k).2.le) h.2.2.2.2.1).trans_lt
    (by linarith [(H.hw j).2]),by linarith [(H.hw i).2]⟩

theorem kernel_plane (hs : Flat y S) (hc : ∀ i ∈ S, c i = 0) : ∑ i ∈ S, w i ≤ 2 := by
  classical
  by_contra! hm
  obtain ⟨i,j,k,a,h,e,h1,h2⟩ := H.full_plane hs hm
  obtain ⟨u,hu,_⟩ := h.site H.hw h1 h2
  exact H.avoid (by simpa [eval,Pi.single_apply,hc k (by simp [e])] using H.trap _ _ hu)

theorem crowded (ht : ∀ i, 0 ≤ t i ∧ t i < w i)
    (h : ∀ i j, t i = 0 → t j = 0 → i = j) : OpenCounts y w t := by
  classical
  by_contra hn
  obtain ⟨F,hf,he⟩ := separate_edge (fun i => (H.hw i).1) ht hn
  let S := univ.filter fun i => F i = 0
  have conf : Confined S t := hf.confined (fun i => (ht i).1) he
  have cap := H.flat_card (hf.flat H.apart)
  have le : Sᶜ.card ≤ 1 := card_le_one.mpr fun i hi j hj =>
    h i j (conf _ (mem_compl.mp hi)) (conf _ (mem_compl.mp hj))
  have a : (S.card:ℝ) ≤ 3 := by exact_mod_cast cap
  have b : (Sᶜ.card:ℝ) ≤ 1 := by exact_mod_cast le
  linarith [H.set_weight S,H.set_weight Sᶜ,sum_add_sum_compl S w,H.mass]

end Tight

namespace AxisBasis
variable (B : AxisBasis y)

theorem kernel_bound (H : Tight y w c A) (ht : Cheap y w t B.e)
    (desc : ∀ z b, eval y z = eval y b → eval c z = eval c b)
    (h : Center.Frame p r) (hk : B.mark c p = 0) : Center.mass B.v w p ≤ 2 := by
  apply H.kernel_plane (B.flat H.apart h.ne)
  intro i hi
  rw [← B.mark_col desc (H.cheap_zero ht),h.parallel ((B.mem_plane ..).mp hi),
    map_zsmul,hk,smul_zero]

theorem side_sum {u : I → ℝ} (hz : ∀ i, B.v i = 0 → u i = 0) (p) :
    Center.mass B.v u p = ∑ i ∈ B.side p, u i := by
  symm
  exact sum_subset (filter_subset _ (B.plane p)) fun i hi h =>
    hz i (by_contra fun e => h ((B.mem_side ..).mpr ⟨hi,e⟩))

theorem side_bound {u : I → ℝ}
    (hz : ∀ i, B.v i = 0 → u i = 0) (hu : ∀ i, u i ≤ w i) (p) :
    Center.mass B.v u p ≤ ∑ i ∈ B.side p, w i := by
  rw [B.side_sum hz]
  exact sum_le_sum fun i _ => hu i

end AxisBasis
end UniformCount.Columns
