module

public import UniformCount.PrunedExclusion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Close the planar branch of Limits §§7–8. Fix the truncation radius,
mesh, and denominator before the height bound. Only subgroup density
and the finite floor errors impose a subsequent cutoff on n. -/

public section
namespace UniformCount
open Finset Columns Planar Width

theorem moment_bounds {I : Type} [Fintype I] (v : I → Point) (w : I → ℝ)
    {C η : ℝ} (hC : 0 < C) (hη : 0 < η) (hw : ∀ i, 0 ≤ w i)
    (hz : ∑ i ∈ univ.filter (fun i => v i = 0), w i ≤ 1+η)
    (h : (∑ i, w i * (|((v i).1 : ℝ)| + |((v i).2 : ℝ)|)) ≤ C) :
    (∀ i, 0 ≤ w i ∧ w i ≤ C+1+η) ∧
    |dot w (fun i => (v i).1)| ≤ C+1+η ∧ |dot w (fun i => (v i).2)| ≤ C+1+η := by
  let d i := |((v i).1:ℝ)|+|((v i).2:ℝ)|
  have hle : C ≤ C+1+η := by linarith
  have hd (i) : 0 ≤ d i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hdot (x : I → ℤ) (hx : ∀ i, |(x i:ℝ)| ≤ d i) : |dot w x| ≤ C+1+η :=
    (dot_bound (w := w) (fun i => (abs_of_nonneg (hw i)).le) x).trans
      ((sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)).trans (h.trans hle))
  refine ⟨fun i => ⟨hw _,?_⟩,hdot _ (fun _ => le_add_of_nonneg_right (abs_nonneg _)),
    hdot _ (fun _ => le_add_of_nonneg_left (abs_nonneg _))⟩
  by_cases hi : v i = 0
  · exact ((single_le_sum (fun j _ => hw j) (mem_filter.mpr ⟨mem_univ _,hi⟩)).trans hz).trans
      (by linarith)
  have h1 : 1 ≤ d i := by
    have : 1 ≤ |(v i).1|+|(v i).2| := by
      by_contra! h
      have := abs_nonneg (v i).1; have := abs_nonneg (v i).2
      have := le_abs_self (v i).1; have := le_abs_self (v i).2
      have := neg_le_abs (v i).1; have := neg_le_abs (v i).2
      apply hi; ext <;> simp <;> omega
    unfold d; exact_mod_cast this
  exact (le_mul_of_one_le_right (hw i) h1).trans
    ((single_le_sum (fun j _ => mul_nonneg (hw j) (hd j)) (mem_univ i)).trans (h.trans hle))

set_option maxHeartbeats 1000000 in
theorem normalized_case {m : ℕ} (hm : 2 ≤ m) : NormalizedCase m := by
  classical
  intro ε hε C hC R
  let δ := ε/16
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨b,hb⟩ := exists_nat_gt (C/δ)
  let η := δ/(2*((diamondBox b).card+1:ℝ))
  have hη : 0 < η := by unfold η; positivity
  have hmesh : ((diamondBox b).card:ℝ)*(2*η)+2*η = δ := by
    have h : η * (2*((diamondBox b).card+1:ℝ)) = δ := div_mul_cancel₀ _ (by positivity)
    linarith
  have hη' : 2*η ≤ δ := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (diamondBox b).card) hη.le]
  let C' := C+1+η
  obtain ⟨D,hD⟩ := subgroup_scale η hη
  obtain ⟨N,hN⟩ := grid_slack b C' η
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (2/δ)
  let L := R+N+L₀
  have hL : 2 ≤ δ*L := by
    rw [mul_comm]
    exact (div_le_iff₀ hδ).mp (hL₀.le.trans (Nat.cast_le.mpr (by unfold L; omega)))
  let M := (grid b C' η).card
  obtain ⟨T,hT⟩ := exists_nat_gt (((M:ℝ)*M+M+2)/η)
  refine ⟨L,by unfold L; omega,fun B _ => ⟨T+D^3*B+D^2*B,?_⟩⟩
  intro p k hp hn n q hq _ G _ _ ι π _ _ he r a hr hfree A hA h0 hper ha hs S hS F hf _ I _ _ P hw
  change T+D^3*B+D^2*B ≤ n at hn
  have hn' : 0 < n := pow_pos hp.pos k
  have hnR : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  have hlarge : (M:ℝ)*M+M+2 < η*n := by
    rw [mul_comm η]; exact (div_lt_iff₀ hη).mp (hT.trans_le (Nat.cast_le.mpr (by omega)))
  have hsmall : (M:ℝ)+1 ≤ η*n := by linarith [sq_nonneg (M:ℝ)]
  have hδn : 2*(η*n) ≤ δ*n := by linarith [mul_le_mul_of_nonneg_right hη' hnR.le]
  have hz : ∑ i ∈ univ.filter (fun i => P.v i = 0), P.mass i ≤ 1+η := by
    rw [P.mass_sum,div_le_iff₀ hnR]
    apply plane_zero hp (show n = p^k from rfl) hη hD (by omega) (π ∘ a) _ hf _
      (fun i h => P.zero i (mem_filter.mp h).1 (mem_filter.mp h).2)
    intro U _ hu hv
    have hh := hfree U hu hv
    unfold δ at hδn
    linarith [Nat.cast_nonneg (α := ℝ) M]
  obtain ⟨hmass,hx,hy⟩ := moment_bounds P.v P.mass hC hη P.mass_nonneg hz hw
  obtain ⟨E,hE,f,hi,hv,hw',hgrid⟩ := prune P.v P.mass P.inj hmass hη b
  have hcard : (Fintype.card E:ℝ) ≤ M := by
    rw [Fintype.card_coe]; exact Nat.cast_le.mpr (card_le_card hE)
  have loss : (r:ℝ) - S.card ≤ δ*n := by
    have hh : (S.card:ℝ) ≤ r := by exact_mod_cast (show S.card ≤ r by simpa using S.card_le_univ)
    have ht := Nat.cast_le (α := ℝ) |>.mpr hS
    rw [Nat.cast_mul,Nat.cast_sub (by simpa using S.card_le_univ),Nat.cast_mul,Nat.cast_ofNat] at ht
    have h1 := mul_le_mul_of_nonneg_right hL (sub_nonneg.mpr hh)
    linarith [mul_le_mul_of_nonneg_left ht hδ.le]
  have htail : (∑ i ∈ univ.filter (fun i => b < (P.v i).1.natAbs + (P.v i).2.natAbs),
      P.mass i) ≤ δ := by
    have hbp : 0 < (b:ℝ) := (div_pos hC hδ).trans hb
    apply le_of_mul_le_mul_left _ hbp
    exact (P.tail hw b).trans ((div_lt_iff₀ hδ).mp hb).le
  have ht : (S.card:ℝ)/n ≤ (∑ i, weight η E i)+2*δ := by
    have hsum := P.mass_sum (fun _ => True)
    simp only [filter_true] at hsum
    have hpart := sum_filter_add_sum_filter_not univ
      (fun i => b < (P.v i).1.natAbs + (P.v i).2.natAbs) P.mass
    simp only [not_lt] at hpart
    linarith
  have hbig : (r:ℝ) ≤ n*(∑ i, weight η E i)+3*δ*n := by linarith [(div_le_iff₀ hnR).mp ht]
  apply P.exclude_pruned hp (show n = p^k from rfl) hm hq hη (show η ≤ δ by linarith)
    hD (by omega) (by omega) he hf (by omega) h0 hper ha ε hs hz (vector E) _ f hi hv hw'
  · apply lt_of_mul_lt_mul_right _ hnR.le
    unfold δ at hbig ⊢; linarith [mul_pos hε hnR]
  · have h2 := mul_self_le_mul_self (Nat.cast_nonneg _) hcard
    linarith [Nat.cast_nonneg (α := ℝ) M]
  · unfold δ at hδn hbig; linarith [mul_pos hε hnR]
  intro span
  exact hN L (by unfold L; omega) E hE span I P.v P.mass f hi hv
    (fun i => (le_add_of_nonneg_right hη.le).trans (hw' i).2) hmass hx hy

theorem planar_case {m : ℕ} (hm : 2 ≤ m) : PlanarCase m :=
  planar_of_normalized hm (normalized_case hm)

end UniformCount
