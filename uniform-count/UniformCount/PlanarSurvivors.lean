module

public import UniformCount.PlanarExclusion
public import UniformCount.PlanarWidth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Transfer residual survival to the geometric conditions in every
chart. No character, group order or mark set is fixed across moduli. -/

public section
namespace UniformCount.Planar
open Finset Width Columns

variable {I G W : Type} [Fintype I] [AddCommGroup G] [Finite G]
  [AddCommGroup W] [Finite W] {m : ℕ} {δ : ℝ} {w : I → ℝ} {v : I → Point}
  {χ : Point →+ W} {Q : G →+ W} {A : Finset G}

theorem append_open {x y : I → ℤ} {p z : Point} {t b : I → ℝ} (ht : Fits w t)
    (hs : Site x y t p) (ho : Open w x y p) (hb : Fits (w-t) b)
    (hz : Site x y b z) : Open w x y (z+p) := by
  obtain ⟨u,hu,he⟩ := ho
  have add (a : I → ℝ) (ha : Site x y a p) : Site x y (b+a) (z+p) := by
    constructor <;> simp only [dot,Pi.add_apply,add_mul,sum_add_distrib,Prod.fst_add,
      Prod.snd_add,Int.cast_add]
    · exact congrArg₂ (· + ·) hz.1 ha.1
    exact congrArg₂ (· + ·) hz.2 ha.2
  exact mix_open (t := b+t) (fun i => ⟨add_nonneg (hb i).1 (ht i).1,
    lt_sub_iff_add_lt.mp (hb i).2⟩) (add t hs) (b+u)
    (fun i => add_pos_of_nonneg_of_pos (hb i).1 (hu i).1) (add u he)

theorem finite_exclusion (hm : 2 ≤ m) (hδ : 0 < δ) (hw : ∀ i, 0 < w i)
    (ht : (m:ℝ)+2+δ < ∑ i, w i) (hA : A.card < m) (h0 : 0 ∉ A)
    (hper : ∀ x, (∀ c ∈ A, c+x ∈ A) → x = 0)
    (hχ : ∀ z, χ z ∈ Q.range)
    (hz : ∑ i ∈ univ.filter (fun i => v i = 0), w i ≤ 1)
    (hl : ∀ e : Chart,
      (∑ i ∈ univ.filter (fun i => Y v e i = 0), w i) ≤
        ↑(min m (Nat.card Q.ker * addOrderOf (χ (e.symm (1,0))))) + 1 + δ)
    (ho : ∀ z, Open w (fun i => (v i).1) (fun i => (v i).2) z →
      ∀ b, χ z = Q b → b ∈ A)
    (hs : ∀ t, Fits w t → (∑ i, t i) ≤ 1 → ∀ a ∈ A, ∃ b z, Fits (w-t) b ∧
      Site (fun i => (v i).1) (fun i => (v i).2) b z ∧ χ z = Q a)
    (hp : ∀ e : Chart, Nat.card Q.ker = 1 → ∀ D : ℝ, 0 < D →
      U w (X v e) (Y v e) ≤ D → V w (X v e) (Y v e) ≤ D →
      (∑ i ∈ zeros (X v e) (Y v e), w i) +
      (∑ i ∈ pos (X v e) (Y v e), w i)*(∑ i ∈ neg (X v e) (Y v e), w i)/D ≤ 1+δ) :
    False := by
  classical
  obtain ⟨R,hR,hc,hfull⟩ := full_colors Q A h0
  let C := R.filter fun g => g ∈ A.image Q
  have hlt : C.card * Nat.card Q.ker < m :=
    (Nat.mul_le_mul_right _ (card_filter_le ..)).trans_lt (hc.trans_lt hA)
  apply Boards.exclude (m := m) (h := Nat.card Q.ker) (δ := δ) (w := w) (v := v) (χ := χ) (C := C)
  intro e
  let f := χ.comp e.symm.toAddMonoidHom
  have use_open (p) (h : Open w (X v e) (Y v e) p) (a) (he : f p = Q a) : a ∈ A := by
    obtain ⟨t,ht,hs⟩ := h
    exact ho _ ⟨t,ht,unchart_site e hs⟩ a he
  have color (p) (h : Open w (X v e) (Y v e) p) : f p ∈ C := by
    have hr : f p ∈ Q.range := hχ _
    obtain ⟨a,ha⟩ := hr
    exact mem_filter.mpr ⟨hfull _ (hχ _) (use_open p h),mem_image.mpr ⟨a,use_open p h _ ha.symm,ha⟩⟩
  have surv (t) (hf : Fits w t) (hc : (∑ i, t i) ≤ 1) (a) (ha : a ∈ A) :
      ∃ b z, Fits (w-t) b ∧ Site (X v e) (Y v e) b z ∧ f z = Q a := by
    obtain ⟨b,z,hb,hz,he⟩ := hs t hf hc a ha
    exact ⟨b,e z,hb,chart_site e hz,by simpa [f] using he⟩
  have miss : 0 ∉ C := fun h => hR (mem_filter.mp h).1
  refine ⟨hm,Nat.card_pos,hδ,hw,ht,?_,?_,hlt,miss,color,?_,?_,hp e⟩
  · have he : zeros (X v e) (Y v e) = univ.filter (fun i => v i = 0) := by
      ext i
      simp only [zeros,mem_filter,mem_univ,true_and,X,Y,and_comm]
      exact (Prod.ext_iff (x := e (v i)) (y := (0 : Point))).symm.trans
        (map_eq_zero_iff e e.injective)
    rwa [he]
  · let s := addOrderOf (χ (e.symm (1,0)))
    obtain ⟨t,_,he,hts⟩ := level_count Nat.card_pos (show 0 < s from addOrderOf_pos _) hlt
    have hh : (t:ℝ)+↑(min m (Nat.card Q.ker*s)) = m+1 := by exact_mod_cast he
    refine ⟨t,hts,?_⟩
    unfold above; unfold s at hh
    linarith [hl e,sum_filter_add_sum_filter_not univ (fun i => Y v e i = 0) w]
  · intro t p hu h
    obtain ⟨a,ha⟩ := (show f p ∈ Q.range from hχ _)
    have he : a = 0 := by
      apply hper
      intro c hc
      obtain ⟨b,z,hb,hz,he⟩ := surv t hu.1 hu.2.1 c hc
      exact use_open _ (append_open hu.1 hu.2.2 h hb hz) _ (by rw [map_add,he,← ha,map_add])
    exact h0 (he ▸ use_open p h a ha.symm)
  intro t hu g hg _
  obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hg).2
  exact surv t hu.1 hu.2.1 a ha

end UniformCount.Planar
