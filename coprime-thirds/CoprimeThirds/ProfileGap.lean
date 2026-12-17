module

public import CoprimeThirds.FlatProfile

/-! Uniform control of all fibers up to a fixed finite cutoff. -/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset

def Good {m : ℕ} (f : ZMod m → ℝ) : Prop :=
  ∃ a b : ℝ, 0.15 ≤ a ∧ 0.15 ≤ b ∧ 1.32 ≤ a + 2*b ∧
    ∀ i : ZMod m, (if 3 ∣ i.val then a else b) < f i

variable {m : ℕ} [NeZero m]

lemma good_open (m : ℕ) [NeZero m] : IsOpen {f : ZMod m → ℝ | Good f} := by
  apply isOpen_iff_mem_nhds.mpr
  intro f hf
  obtain ⟨a,b,ha,hb,hs,hf⟩ := hf
  have ev : ∀ᶠ g in nhds f, ∀ i : ZMod m, (if 3 ∣ i.val then a else b) < g i :=
    Filter.eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (eventually_gt_nhds (hf i))
  exact ev.mono fun g hg => ⟨a,b,ha,hb,hs,hg⟩

lemma gap_at (hr : RigidAt m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : ZMod m → ℝ, UnitRow f → Constraints 6 f →
      4/9*m ≤ (∑ i, f i) + δ*m → Good f := by
  let K : Set (ZMod m → ℝ) :=
    (Set.Icc 0 1 ∩ {f | Constraints 6 f}) ∩ {f | Good f}ᶜ
  have hK : IsCompact K :=
    (isCompact_Icc.inter_right (closed_constraints m 6)).inter_right (good_open m).isClosed_compl
  have inside (f : ZMod m → ℝ) (hu : UnitRow f) (hv : Constraints 6 f) (hx : ¬ Good f) :
      f ∈ K := ⟨⟨⟨fun i => (hu i).1,fun i => (hu i).2⟩,hv⟩,hx⟩
  rcases K.eq_empty_or_nonempty with h|h
  · refine ⟨1,one_pos,fun f hu hv _ => Classical.byContradiction fun hx => ?_⟩
    have := inside f hu hv hx
    rw [h] at this
    exact this
  obtain ⟨g,hg,hmax⟩ := hK.exists_isMaxOn (f := fun f => ∑ i, f i) h
    (Continuous.continuousOn (by fun_prop))
  have hlt : ∑ i, g i < 4/9*m := by
    by_contra! hle
    obtain ⟨_,a,b,ha,hb,hs,hh⟩ := hr g (fun i => ⟨hg.1.1.1 i,hg.1.1.2 i⟩) hg.1.2 hle
    apply hg.2
    refine ⟨a-1/300,b-1/300,by linarith,by linarith,by linarith,?_⟩
    intro i
    rw [hh]
    split <;> linarith
  have hm : 0 < (m:ℝ) := by exact_mod_cast NeZero.pos m
  refine ⟨(4/9*m - ∑ i, g i)/2/m,by have := sub_pos.mpr hlt; positivity,?_⟩
  intro f hu hv hle
  by_contra hx
  have hfg : ∑ i, f i ≤ ∑ i, g i := hmax (inside f hu hv hx)
  rw [div_mul_cancel₀ _ hm.ne'] at hle
  linarith only [hle,hfg,hlt]

theorem bounded_gap (M : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) [NeZero m], m ≤ M → RigidAt m →
      ∀ f : ZMod m → ℝ, UnitRow f → Constraints 6 f →
      4/9*m ≤ (∑ i, f i) + δ*m → Good f := by
  induction M with
  | zero =>
    exact ⟨1,one_pos,fun m _ hm => False.elim ((NeZero.ne m) (by omega))⟩
  | succ M ih =>
    obtain ⟨δ,hδ,hu⟩ := ih
    by_cases h : RigidAt (M+1)
    · obtain ⟨d,hd,hv⟩ := gap_at h
      refine ⟨min δ d,lt_min hδ hd,?_⟩
      intro m inst hm hr f hf hh he
      rcases hm.eq_or_lt with rfl|hl
      · exact hv f hf hh (he.trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity)) _))
      · exact hu m (by omega) hr f hf hh (he.trans (add_le_add_right
          (mul_le_mul_of_nonneg_right (min_le_left ..) (by positivity)) _))
    refine ⟨δ,hδ,?_⟩
    intro m inst hm hr
    rcases hm.eq_or_lt with rfl|hl
    · contradiction
    exact hu m (by omega) hr

end CoprimeThirds.Rank.Nine
