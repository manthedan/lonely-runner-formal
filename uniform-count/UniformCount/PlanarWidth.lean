module

public import UniformCount.PlanarLines
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Limits (7) and (8) for the actual quotient produced by the two
exchange phases. All thresholds are independent of the cyclic order. -/

public section
namespace UniformCount.Columns
open Finset Row

variable {I P G : Type} [Fintype I] [DecidableEq I] [AddCommGroup G] [Finite G]
  {p k n q m L B D : ℕ} {a : P → G} {ι : ZMod q →+ G} {π : G →+ Cube n}
  {A : Finset (ZMod q)} {S : Finset P} {F : Cube n →+ ZMod n × ZMod n}
  {η σ : ℝ}

theorem level_count {h s c : ℕ} (hh : 0 < h) (hs : 0 < s) (hc : c*h < m) :
    ∃ t : ℕ, t ≤ m ∧ t + min m (h*s) = m+1 ∧ c < t*s := by
  let v := min m (h*s)
  let t := m+1-v
  have hv : 1 ≤ v := le_min (by omega) (Nat.mul_pos hh hs)
  have hvm : v ≤ m := min_le_left ..
  have ht : t + v = m+1 := by omega
  have hprod : m ≤ t*v := by nlinarith [show 1 ≤ t by omega]
  have hgt := hc.trans_le (hprod.trans (Nat.mul_le_mul_left _ (min_le_right ..)))
  rw [mul_comm h,← mul_assoc] at hgt
  exact ⟨t,by omega,ht,lt_of_mul_lt_mul_right hgt (Nat.zero_le h)⟩

theorem PlanarModel.width_bound (M : PlanarModel I L a ι π A S F)
    (hp : p.Prime) (hn : n = p^k) (hη : 0 < η)
    (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^3 * B ≤ n)
    (he : π.ker = ι.range) (hf : Nat.card F.ker ≤ B*n)
    (hm : 1 ≤ m) (hq : 0 < q) (hA : A.card < m) (h0 : 0 ∉ A)
    (ha : ∀ T ⊆ S, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A)
    (hl : (m+2+2*η)*n < (S.card:ℝ))
    (hσ : 0 < σ) (hs : σ < 1/2) (hσm : 2*σ*(m+η) ≤ η) (hL : 2 ≤ σ*L) :
    ∃ e : Width.Chart, σ * (∑ i, M.mass i *
      (|((e (M.v i)).1 : ℝ)| + |((e (M.v i)).2 : ℝ)|)) ≤ 8*m := by
  classical
  let : NeZero q := ⟨hq.ne'⟩
  have hn' : 0 < n := by rw [hn]; exact pow_pos hp.pos _
  have hpos : (0:ℝ) < n := Nat.cast_pos.mpr hn'
  let Q := (QuotientAddGroup.mk' M.K).comp ι
  obtain ⟨C,hC0,hC,hfull⟩ := full_colors Q A h0
  have hker : 0 < Nat.card Q.ker := Nat.card_pos
  have hw (i) : 0 < M.mass i := div_pos (Nat.cast_pos.mpr (M.positive i)) hpos
  have htot : (m:ℝ)+2+2*η < ∑ i, M.mass i := by
    have h := M.mass_sum (fun _ => True)
    simp only [filter_true] at h
    rw [h]
    exact (lt_div_iff₀ hpos).mpr hl
  have hm' : C.card < m := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hker) (hC.trans_lt hA)
  suffices ∃ e : Width.Chart, σ * (∑ i, M.mass i *
      (|((e (M.v i)).1 : ℝ)| + |((e (M.v i)).2 : ℝ)|)) ≤ 8*(C.card+1:ℝ) by
    obtain ⟨e,he⟩ := this
    exact ⟨e,he.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hm') (by norm_num))⟩
  apply Width.normalize M.v M.mass hw M.χ C hC0 σ hσ hs
  · intro e
    let s := addOrderOf (M.χ (e.symm (0,1)))
    obtain ⟨t,ht,ht',hts⟩ := level_count hker (show 0 < s from addOrderOf_pos _) (hC.trans_lt hA)
    refine ⟨t,hts,?_⟩
    have hv := M.vertical_mass hp hn hη hD hb he hf hm hq hA h0 ha e
    have hsum := sum_filter_add_sum_filter_not univ (fun i => (e (M.v i)).1 = 0) M.mass
    have heq : (t:ℝ) + ↑(min m (Nat.card Q.ker*s)) = m+1 := by exact_mod_cast ht'
    have off : (t:ℝ)+η < ∑ i ∈ univ.filter (fun i => (e (M.v i)).1 ≠ 0), M.mass i := by
      change (∑ i ∈ univ.filter (fun i => (e (M.v i)).1 = 0), M.mass i) ≤
        ↑(min m (Nat.card Q.ker*s)) + 1 + η at hv
      linarith
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left off (show 0 < 1-2*σ by linarith))
    nlinarith [Nat.cast_le (α := ℝ) |>.mpr ht]
  intro t ht x hx hy
  apply hfull _ (M.image x)
  apply M.box t _ x hx hy
  intro i
  have hh : M.mass i ≤ L*(σ/2*M.mass i) := by
    nlinarith [mul_le_mul_of_nonneg_right hL (hw i).le]
  exact ⟨hh.trans (mul_le_mul_of_nonneg_left (ht i).1 (Nat.cast_nonneg _)),
    hh.trans (mul_le_mul_of_nonneg_left (by change σ/2*M.mass i ≤ M.mass i - t i; linarith [(ht i).2]) (Nat.cast_nonneg _))⟩

theorem planar_width (hp : p.Prime) (hn : n = p^k) (hη : 0 < η)
    (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^3 * B ≤ n)
    (he : π.ker = ι.range) (hf : Nat.card F.ker ≤ B*n)
    (hm : 1 ≤ m) (hq : 0 < q) (hA : A.card < m) (h0 : 0 ∉ A)
    (ha : ∀ T ⊆ S, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A)
    (hl : (m+2+2*η)*n < (S.card:ℝ))
    (hσ : 0 < σ) (hs : σ < 1/2) (hσm : 2*σ*(m+η) ≤ η) (hL : 2 ≤ σ*L)
    (h : PlanarData L B a ι π A S F) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (M : PlanarModel J L a ι π A S F)
      (e : Width.Chart), σ * (∑ i, M.mass i *
        (|((e (M.v i)).1 : ℝ)| + |((e (M.v i)).2 : ℝ)|)) ≤ 8*m := by
  obtain ⟨J,inst,dec,⟨M⟩⟩ := planar_coordinates (by rw [hn]; exact pow_pos hp.pos _) he h
  obtain ⟨e,hw⟩ := M.width_bound hp hn hη hD hb he hf hm hq hA h0 ha hl hσ hs hσm hL
  exact ⟨J,inst,dec,M,e,hw⟩

end UniformCount.Columns
