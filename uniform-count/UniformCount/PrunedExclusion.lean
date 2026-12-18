module

public import UniformCount.PlanarPackets
public import UniformCount.PlanarResidual
public import UniformCount.PlanarGrid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the finite planar exclusion to a retained sublist of the
moving model. The line estimate is simultaneous over all charts.
Use its coarser consequence for spanning before opening up the box. -/

public section
namespace UniformCount.Columns.PlanarModel
open Finset Width Row Planar

variable {I J G : Type} [Fintype I] [DecidableEq I] [Fintype J] [AddCommGroup G] [Finite G]
  {p k n q r B D m L : ℕ} {a : Fin r → G} {ι : ZMod q →+ G} {π : G →+ Cube n}
  {F : Cube n →+ ZMod n × ZMod n} {A : Finset (ZMod q)} {S : Finset (Fin r)}
  {η δ : ℝ} (M : PlanarModel I L a ι π A S F)

omit [Finite G] in
theorem mass_nonneg (i) : 0 ≤ M.mass i := by unfold mass; positivity

omit [Finite G] [Fintype J] in
theorem retain (f : J → I) (hi : Function.Injective f) (T : Finset J) (U : Finset I)
    (hs : ∀ i ∈ T, f i ∈ U) :
    ∑ i ∈ T, M.mass (f i) ≤ ∑ i ∈ U, M.mass i := by
  rw [← sum_image hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hs) fun i _ _ => M.mass_nonneg i

set_option maxHeartbeats 800000 in
theorem exclude_pruned (hp : p.Prime) (hn : n = p^k) (hm : 2 ≤ m) (hq : m ≤ q)
    (hη : 0 < η) (hδη : η ≤ δ) (hD : (2*10^114+1:ℝ) ≤ η*D)
    (hb : D^3*B ≤ n) (hb' : D^2*B ≤ n)
    (he : π.ker = ι.range) (hf : Nat.card F.ker ≤ B*n)
    (hA : A.card < m) (h0 : 0 ∉ A) (hper : ∀ x, (∀ c ∈ A, c+x ∈ A) → x = 0)
    (ha : ∀ c, (∃ T : Finset (Fin r), T.Nonempty ∧ ∑ i ∈ T, a i = ι c) → c ∈ A)
    (ε : ℝ) (hsur : ∀ U : Finset (Fin r), (r:ℝ)-U.card ≤ (1+ε/2)*n →
      ∀ c ∈ A, ∃ T ⊆ U, T.Nonempty ∧ ∑ i ∈ T, a i = ι c)
    (hz : ∑ i ∈ univ.filter (fun i => M.v i = 0), M.mass i ≤ 1+η)
    (v : J → Point) (w : J → ℝ) (f : J → I) (hi : Function.Injective f)
    (hv : ∀ i, M.v (f i) = v i) (hw : ∀ i, 0 < w i ∧ w i+η ≤ M.mass (f i))
    (ht : (m:ℝ)+2+δ < ∑ i, w i)
    (hc : (Fintype.card J:ℝ)*Fintype.card J + 1 ≤ (δ-η)*n)
    (hcost : (r:ℝ)+n+Fintype.card J ≤ (1+ε/2)*n+n*∑ i, w i)
    (ho : (∀ e, ∃ i, Y v e i ≠ 0) →
      ∀ z, Open w (fun i => (v i).1) (fun i => (v i).2) z →
        ∃ t, (∀ i, M.mass i ≤ L*t i ∧ M.mass i ≤ L*(M.mass i-t i)) ∧
          Site (fun i => (M.v i).1) (fun i => (M.v i).2) t z) : False := by
  classical
  let : NeZero q := ⟨by omega⟩
  have hn' : 0 < n := by rw [hn]; exact pow_pos hp.pos _
  let : NeZero n := ⟨hn'.ne'⟩
  let Q := (QuotientAddGroup.mk' M.K).comp ι
  let E i := S.filter fun p => M.tag p = f i
  let g i := M.v (M.tag i)
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    exact disjoint_left.mpr fun p h h' => hij (hi ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2))
  have hsub : univ.biUnion E ⊆ S := biUnion_subset.mpr fun _ _ => filter_subset ..
  have hg (i) (p) (h : p ∈ E i) : g p = v i := by unfold g; rw [(mem_filter.mp h).2,hv]
  have hle (i) : w i ≤ M.mass (f i) := (le_add_of_nonneg_right hη.le).trans (hw i).2
  have hfit (i) : (n:ℝ)*w i ≤ (E i).card := by
    rw [mul_comm]; exact (le_div_iff₀ (Nat.cast_pos.mpr hn')).mp (hle _)
  have line (e : Chart) : (∑ i ∈ univ.filter (fun i => Y v e i = 0), w i) ≤
      ↑(min m (Nat.card Q.ker*addOrderOf (M.χ (e.symm (1,0)))))+1+δ := by
    let e' := e.trans AddEquiv.prodComm
    have hh := M.vertical_mass hp hn hη hD hb he hf (by omega : 1 ≤ m) (by omega)
      hA h0 (fun T _ h c he => ha _ ⟨T,h,he⟩) e'
    apply (sum_le_sum fun i _ => hle i).trans
    apply (M.retain f hi _ (univ.filter fun i => (e' (M.v i)).1 = 0) ?_).trans
    · exact hh.trans (add_le_add le_rfl hδη)
    intro i h
    rw [mem_filter,hv]; exact ⟨mem_univ _,(mem_filter.mp h).2⟩
  have span (e : Chart) : ∃ i, Y v e i ≠ 0 := by
    by_contra! h
    have h' := line e
    rw [filter_true_of_mem (fun i _ => h i)] at h'
    have le : (↑(min m (Nat.card Q.ker*addOrderOf (M.χ (e.symm (1,0))))):ℝ) ≤ m :=
      Nat.cast_le.mpr (min_le_left ..)
    linarith
  apply finite_exclusion (χ := M.χ) (Q := Q) (v := v) hm (hη.trans_le hδη)
    (fun i => (hw i).1) ht hA h0 hper M.image _ line
  · intro z h
    obtain ⟨t,hf,hx,hy⟩ := ho span z h
    exact M.box t hf z hx hy
  · exact residual hn' a ι Q A _ hsur E hd v g hg M.χ
      (fun T h => M.incidence T (h.trans hsub)) hfit hcost
  · intro e hk
    have hinj : ∀ u ∈ M.K, π u = 0 → u = 0 := by
      intro u hu hu'
      obtain ⟨c,rfl⟩ := (show u ∈ ι.range by rw [← he]; exact hu')
      have hc : c ∈ Q.ker := (QuotientAddGroup.eq_zero_iff _).mpr hu
      have heq := (Nat.card_eq_one_iff_unique.mp hk).1.elim (⟨c,hc⟩ : Q.ker) 0
      have : c = 0 := congrArg Subtype.val heq
      rw [this,map_zero]
    apply packet_bound hp hn hη hD hb' a π M.K ((AddSubgroup.card_le_of_le M.small).trans hf)
      hinj (fun T ht h => h0 (ha 0 ⟨T,ht,by rwa [map_zero]⟩)) E hd w (fun i => (hw i).1)
      hfit _ _ (e ∘ g) _ _ hc
    · intro i p h; rw [Function.comp_apply,hg i p h]; rfl
    intro T h hs
    apply M.cancel T (h.trans hsub)
    apply e.injective
    rw [map_sum,map_zero]; exact hs
  let T := univ.filter fun i => v i = 0
  rcases T.eq_empty_or_nonempty with hh|hh
  · change ∑ i ∈ T, w i ≤ 1
    simp [hh]
  have hsum := (sum_le_sum (s := T) fun i _ => (hw i).2).trans
    ((M.retain f hi T _ (fun i h => mem_filter.mpr ⟨mem_univ _,(hv i).trans (mem_filter.mp h).2⟩)).trans hz)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hsum
  have hcard : (1:ℝ) ≤ T.card := by exact_mod_cast card_pos.mpr hh
  change ∑ i ∈ T, w i ≤ 1
  linarith [le_mul_of_one_le_left hη.le hcard]

end UniformCount.Columns.PlanarModel
