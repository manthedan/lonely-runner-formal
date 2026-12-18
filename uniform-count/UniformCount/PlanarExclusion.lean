module

public import UniformCount.LevelSpread
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Exclude the finite planar model. Obtain a cheap site away from
zero columns, straighten it (or an active column at the origin), and
choose signs only after the boundary line is known. -/

@[expose] public section
namespace UniformCount.Planar
open Finset Width

variable {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
  {m h : ℕ} {δ : ℝ} {w : I → ℝ} {v : I → Point} {χ : Point →+ G} {C : Finset G}

def X (v : I → Point) (e : Chart) (i : I) := (e (v i)).1
def Y (v : I → Point) (e : Chart) (i : I) := (e (v i)).2

def Boards (m h : ℕ) (δ : ℝ) (w : I → ℝ) (v : I → Point) (χ : Point →+ G)
    (C : Finset G) :=
  ∀ e : Chart, Board m h δ w (X v e) (Y v e) (χ.comp e.symm.toAddMonoidHom) C

theorem chart_site (e : Chart) {p : Point} {t : I → ℝ}
    (he : Site (fun i => (v i).1) (fun i => (v i).2) t p) :
    Site (X v e) (Y v e) t (e p) := by
  have hx : dot t (fun i => (e.symm (e (v i))).1) = p.1 := by
    simp only [AddEquiv.symm_apply_apply]; exact he.1
  have hy : dot t (fun i => (e.symm (e (v i))).2) = p.2 := by
    simp only [AddEquiv.symm_apply_apply]; exact he.2
  exact ⟨change_coordinates e.symm (e ∘ v) t _ _ hx hy (AddMonoidHom.fst _ _),
    change_coordinates e.symm (e ∘ v) t _ _ hx hy (AddMonoidHom.snd _ _)⟩

theorem unchart_site (e : Chart) {p : Point} {t : I → ℝ}
    (he : Site (X v e) (Y v e) t p) :
    Site (fun i => (v i).1) (fun i => (v i).2) t (e.symm p) :=
  ⟨change_coordinates e v t _ _ he.1 he.2 (AddMonoidHom.fst _ _),
   change_coordinates e v t _ _ he.1 he.2 (AddMonoidHom.snd _ _)⟩

theorem Boards.axis (H : Boards m h δ w v χ C) (e : Chart)
    (hy : ∀ i, 0 ≤ Y v e i) {t : I → ℝ} {p : Point}
    (hf : Fits w t) (hs : Site (X v e) (Y v e) t p) (hz : p.2 = 0)
    (hp : 0 < p.1 ∨ p = 0 ∧ ∃ i, 0 < t i ∧ 0 < X v e i) : False := by
  let x := X v e
  let y := Y v e
  have b := H e
  have hz' : dot t y = 0 := by rw [hs.2,hz,Int.cast_zero]
  rcases hp with hp|⟨rfl,j,hj,hx⟩
  · have h1 : 1 ≤ dot t x := by rw [hs.1]; exact_mod_cast (show 1 ≤ p.1 from hp)
    have hu : 0 < U w x y := by
      by_contra! h
      have h' := (pos_mass b.hw x y).trans h
      have hn : dot t x ≤ 0 := by
        refine sum_nonpos fun i _ => ?_
        by_cases hi : t i = 0
        · simp [hi]
        apply mul_nonpos_of_nonneg_of_nonpos (hf i).1
        by_contra! hh
        have hin : i ∈ pos x y := mem_filter.mpr ⟨mem_univ _,
          height_zero (fun j => (hf j).1) hy hz' i hi,by exact_mod_cast hh⟩
        exact h'.not_gt (sum_pos (fun k _ => b.hw k) ⟨i,hin⟩)
      linarith
    exact b.long hy (h1.trans_lt (ray_limit hf hy hz' hu))
  have hj' := height_zero (fun i => (hf i).1) hy hz' j hj.ne'
  have hu : 0 < U w x y := (sum_pos (fun i _ => b.hw i)
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj',hx⟩⟩).trans_le (pos_mass b.hw x y)
  have hv : 0 < V w x y := by
    by_contra! h
    have hh := (neg_mass b.hw x y).trans h
    have hl : 0 < dot t x := by
      apply sum_pos'
      · intro i _
        by_cases hi : t i = 0
        · simp [hi]
        apply mul_nonneg (hf i).1
        by_contra! hi'
        have hin : i ∈ neg x y := mem_filter.mpr ⟨mem_univ _,
          height_zero (fun k => (hf k).1) hy hz' i hi,by exact_mod_cast hi'⟩
        exact hh.not_gt (sum_pos (fun k _ => b.hw k) ⟨i,hin⟩)
      exact ⟨j,mem_univ _,mul_pos hj (by exact_mod_cast hx)⟩
    rw [hs.1] at hl; simp at hl
  rcases le_total (V w x y) (U w x y) with hle|hle
  · exact b.short hy hv hle (le_of_not_gt (b.long hy))
  let f := e.trans (AddEquiv.prodCongr (AddEquiv.neg ℤ) (AddEquiv.refl ℤ))
  have eq1 : U w (X v f) (Y v f) = V w x y := by
    change U w (fun i => -x i) y = _
    simp [U,V,pos,neg]
  have eq2 : V w (X v f) (Y v f) = U w x y := by
    change V w (fun i => -x i) y = _
    simp [U,V,pos,neg]
  exact (H f).short hy (by rw [eq2]; exact hu) (by rw [eq1,eq2]; exact hle)
    (le_of_not_gt ((H f).long hy))

theorem Boards.exclude (H : Boards m h δ w v χ C) : False := by
  classical
  let b := H (AddEquiv.refl _)
  let x i := (v i).1
  let y i := (v i).2
  let S := univ.filter fun i => v i ≠ 0
  have hs : 3 < ∑ i : S, w i := by
    rw [sum_coe_sort]
    have eq : zeros x y = univ.filter (fun i => v i = 0) := by
      ext i; simp [zeros,x,y,Prod.ext_iff,and_comm]
    have h0 : ∑ i ∈ zeros x y, w i ≤ 1 := b.zero
    rw [eq] at h0
    have hh : (2:ℝ) ≤ m := by exact_mod_cast b.marks
    unfold S
    linarith [b.gap,b.total,sum_filter_add_sum_filter_not univ (fun i => v i = 0) w]
  obtain ⟨s,p,hp,hf,hc,he⟩ := planar_cheap (fun i : S => w i) (fun i => x i) (fun i => y i)
    (fun i => b.hw _) hs
  obtain ⟨t,ht,hl,⟨j,hj,hj'⟩,_,hv⟩ := lift_counts b.hw S (fun _ => 1) (fun _ => le_rfl)
    s (by simpa using hf) hp
  have hv' : Site x y t p := ⟨(hv x (fun i => x i) (by simp)).trans he.1,
    (hv y (fun i => y i) (by simp)).trans he.2⟩
  obtain ⟨e,he,hz⟩ := straighten (if p = 0 then v j else p) (by
    split
    · exact (mem_filter.mp hj).2
    next h => exact h)
  have he' := chart_site (v := v) e hv'
  have hh : (e p).2 = 0 ∧ (0 < (e p).1 ∨ e p = 0 ∧ 0 < X v e j ∧ Y v e j = 0) := by
    by_cases h : p = 0
    · subst p; simp only [ite_true] at he hz
      rw [map_zero]; exact ⟨rfl,.inr ⟨rfl,he,hz⟩⟩
    rw [ite_eq_right h] at he hz; exact ⟨hz,.inl he⟩
  have hpos : 0 < (e p).1 ∨ e p = 0 ∧ ∃ i, 0 < t i ∧ 0 < X v e i :=
    hh.2.imp_right fun h => ⟨h.1,j,hj',h.2.1⟩
  by_cases hy : ∀ i, 0 ≤ Y v e i
  · exact H.axis e hy ht he' hh.1 hpos
  push Not at hy
  by_cases hy' : ∃ i, 0 < Y v e i
  · apply (H e).cost t (e p) ⟨ht,hl.trans hc,he'⟩
    rcases hh.2 with h|⟨h,hx,hz⟩
    · exact opposite_open ht he' h hh.1 hy' hy
    rw [h] at he' ⊢
    exact zero_open ht he' hy' hy j hj' hx hz
  push Not at hy'
  let f := e.trans (AddEquiv.prodCongr (AddEquiv.refl ℤ) (AddEquiv.neg ℤ))
  apply H.axis f (fun i => neg_nonneg.mpr (hy' i)) ht (chart_site f hv')
  · exact neg_eq_zero.mpr hh.1
  exact hpos.imp_right fun h => ⟨by
    change (AddEquiv.prodCongr (AddEquiv.refl ℤ) (AddEquiv.neg ℤ)) (e p) = 0
    rw [h.1,map_zero],h.2⟩

end UniformCount.Planar
