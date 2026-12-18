module

public import UniformCount.PrimitiveRays
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The hull of a three-column plane contains a rectangle. A repeated
parity on its first steps gives two missing parities when the diagonal
is primitive and all three steps have the same parity. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {a b c : I → ℤ} {s t r : ℝ} {g : (I → ℤ) → ParityVector 3}

theorem small_between (hg : ExactParity y g) (hne : ¬Parallel (y i) (y j))
    (ha : FirstStep y i a s) (hb : FirstStep y j b t) (he : g a = g b) :
    ∃ (z : I → ℤ) (u v : ℝ), 0 < u ∧ u < s ∧ 0 < v ∧ v < t ∧
      (∀ l, (eval y z l:ℝ) = u*y i l+v*y j l) ∧ g z ≠ 0 ∧ g z ≠ g a := by
  classical
  unfold Parallel at hne
  push Not at hne
  obtain ⟨k,l,hkl⟩ := hne
  let D (z) := y i k * eval y z l - y i l * eval y z k
  have ex : ∃ d : ℕ, ∃ (z : I → ℤ) (u v : ℝ), 0 < u ∧ u < s ∧ 0 < v ∧ v < t ∧
      (∀ m, (eval y z m:ℝ) = u*y i m+v*y j m) ∧ (D z).natAbs = d := by
    obtain ⟨z,hz⟩ := hg.1.2 _ _ he
    refine ⟨_,z,s/2,t/2,half_pos ha.1,half_lt_self ha.1,half_pos hb.1,half_lt_self hb.1,
      fun m => ?_,rfl⟩
    have eq : 2*(eval y z m:ℝ) = eval y a m + (eval y b m:ℝ) := by exact_mod_cast hz m
    rw [ha.2.1,hb.2.1] at eq; linarith
  obtain ⟨z,u,v,hu,hus,hv,hvt,hz,hd⟩ := Nat.find_spec ex
  have eq : (D z:ℝ) = v*(y i k*(y j l:ℝ)-y i l*(y j k:ℝ)) := by
    simp only [D,Int.cast_sub,Int.cast_mul,hz]; ring
  have ne : D z ≠ 0 := by
    have hh : y i k*(y j l:ℝ) ≠ y i l*(y j k:ℝ) := by exact_mod_cast hkl
    exact_mod_cast (show (D z:ℝ) ≠ 0 by rw [eq]; exact mul_ne_zero hv.ne' (sub_ne_zero.mpr hh))
  have step (c : I → ℤ) (w : ℝ) (hw : 0 ≤ w) (hl : w ≤ s)
      (hc : ∀ m, (eval y c m:ℝ) = w*y i m) (e : g z = g c) : False := by
    obtain ⟨x,hx⟩ := hg.1.2 _ _ e
    have hm (m) : 2*(eval y x m:ℝ) = eval y z m + (eval y c m:ℝ) := by exact_mod_cast hx m
    have hh (m) : (eval y x m:ℝ) = (u+w)/2*y i m + v/2*y j m := by
      have := hm m; rw [hc,hz] at this; linarith
    have h2 : 2*D x = D z := by
      have h3 : 2*(D x:ℝ) = D z := by simp only [D,Int.cast_sub,Int.cast_mul,hh,hz]; ring
      exact_mod_cast h3
    have := Nat.find_min' ex ⟨x,_,_,by linarith,by linarith,by linarith,by linarith,hh,rfl⟩
    omega
  exact ⟨z,u,v,hu,hus,hv,hvt,hz,fun h => step 0 0 le_rfl ha.1.le (by simp)
    (h.trans hg.1.1.symm),step a s ha.1.le le_rfl ha.2.1⟩

def Inside (y : I → XYZ) (S : Finset I) (z : I → ℤ) :=
  ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ Mixed y i j z

variable {S : Finset I}

theorem rectangle (h : Diagonal y i j k r) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (first : FirstStep y k c 1) {u v : ℝ} (hu : 0 < u) (hur : u ≤ r) (hv : 0 < v) (hv1 : v ≤ 1)
    (hne : u < r ∨ v < 1) (e : ∀ l, (eval y a l:ℝ) = u*y i l+v*y j l) :
    Inside y S a := by
  classical
  obtain ⟨hij,hik,hjk,hr,hr1,he⟩ := h
  let d := min (u/r) v
  have hd : 0 < d := lt_min (div_pos hu hr) hv
  have hd1 : d ≤ v := min_le_right ..
  have hd2 : d*r ≤ u := (le_div_iff₀ hr).mp (min_le_left ..)
  have hd3 : d < 1 := by
    rcases hne with hh|hh
    · exact (min_le_left ..).trans_lt ((div_lt_one hr).mpr hh)
    exact hd1.trans_lt hh
  have diff : u-d*r ≤ 1-v := by
    unfold d
    rcases le_total (u/r) v with hl|hl
    · rw [min_eq_left hl,div_mul_cancel₀ _ hr.ne']; linarith
    rw [min_eq_right hl]; nlinarith
  let t := tri i j k (u-d*r) (v-d) d
  have hp : HullPoint y a t := by
    refine ⟨tri_nonneg (sub_nonneg.mpr hd2) (sub_nonneg.mpr hd1) hd.le,
      by unfold t; rw [tri_total]; linarith,fun l => ?_⟩
    unfold t; rw [tri_sum,e,he l]; ring
  have pk : 0 < t k := by simpa [t,tri,hik.symm,hjk.symm] using hd
  rcases hd1.eq_or_lt with hl|hl
  · have hip : d*r < u := by
      by_contra! hh
      have hz : u = d*r := hh.antisymm hd2
      exact hd3.not_ge (first.2.2 a d hd (fun l => by rw [e,hz,← hl,he l]; ring))
    exact ⟨i,hi,k,hk,hik,t,hp,by simpa [t,tri,hij,hik] using sub_pos.mpr hip,pk⟩
  exact ⟨j,hj,k,hk,hjk,t,hp,by simpa [t,tri,hij.symm,hjk] using sub_pos.mpr hl,pk⟩

def Spectrum (y : I → XYZ) (g : (I → ℤ) → ParityVector 3) (z : I → I → ℤ)
    (S : Finset I) (p : ParityVector 3) :=
  (∃ i ∈ S, g (z i) = p) ∨ ∃ a, Inside y S a ∧ g a = p

theorem rectangle_three (h : Diagonal y i j k r) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
    (ha : Apart y) (hg : ExactParity y g) {z : I → I → ℤ} {f : I → ℝ}
    (hs : ∀ l, FirstStep y l (z l) (f l)) (hc : f k = 1)
    (T : Finset (ParityVector 3))
    (ht : ∀ p, p ≠ 0 → Spectrum y g z S p → p ∈ T) : 3 ≤ T.card := by
  classical
  have mem (l) (hl : l ∈ S) := ht _ ((hs l).odd hg) (.inl ⟨_,hl,rfl⟩)
  have card (a b : I → ℤ) (hm : g a ∈ T) (hn : g b ∈ T)
      (ha : g a ≠ 0) (hb : g b ≠ 0) (hne : g a ≠ g b)
      (he : Spectrum y g z S (g (a+b))) : 3 ≤ T.card := by
    obtain ⟨h₀,h₁,h₂⟩ := hg.sum_color ha hb hne
    have sub : ({g (a+b),g a,g b} : Finset _) ⊆ T :=
      by simp [insert_subset_iff,hm,hn,ht _ h₀ he]
    simpa [h₁,h₂,hne] using card_le_card sub
  have first : FirstStep y k (z k) 1 := hc ▸ hs k
  have left := hs i
  have right := hs j
  have hr := h.2.2.2.1
  have he := h.2.2.2.2.2
  have ⟨li,di,_⟩ := left.multiple (b := z k-Pi.single j 1) hr
    (by intro l; rw [map_sub,show eval y (Pi.single j 1) = y j by simp [eval,Pi.single_apply],
      Pi.sub_apply,Int.cast_sub,first.2.1,he l]; ring)
  have ⟨lj,dj,_⟩ := right.unit
  by_cases same : g (z i) = g (z j)
  · have short : 2*f i ≤ r ∨ 2*f j ≤ 1 := by
      by_contra! hn
      have ei := di.resolve_right hn.1.not_ge
      have ej := dj.resolve_right hn.2.not_ge
      apply first.odd hg
      obtain ⟨b,hb⟩ := hg.same _ _ same
      rw [← hg.1.1]
      apply hg.2 _ _ b
      rw [hb,map_zero,add_zero]
      funext l
      rw [Pi.add_apply]
      exact_mod_cast (show (eval y (z i) l:ℝ)+eval y (z j) l = eval y (z k) l by
        rw [left.2.1,right.2.1,first.2.1,he l,ei,ej]; ring)
    obtain ⟨a,u,v,hu,hui,hv,hvj,ea,h0,hne⟩ := small_between hg (ha i j h.1) left right same
    have e := rectangle h hi hj hk first hu (hui.le.trans li) hv (hvj.le.trans lj)
      (.inl (hui.trans_le li)) ea
    have ma := ht _ h0 (.inr ⟨a,e,rfl⟩)
    rcases short with sh|sh
    · apply card a (z i) ma (mem i hi) h0 (left.odd hg) hne
      refine .inr ⟨a+z i,rectangle h hi hj hk first (add_pos hu left.1) (by linarith) hv
        (hvj.le.trans lj) (.inr (hvj.trans_le lj)) (fun l => ?_),rfl⟩
      rw [map_add,Pi.add_apply,Int.cast_add,ea,left.2.1]; ring
    apply card a (z j) ma (mem j hj) h0 (right.odd hg) (by rwa [← same])
    refine .inr ⟨a+z j,rectangle h hi hj hk first hu (hui.le.trans li) (add_pos hv right.1)
      (by linarith) (.inl (hui.trans_le li)) (fun l => ?_),rfl⟩
    rw [map_add,Pi.add_apply,Int.cast_add,ea,right.2.1]; ring
  apply card _ _ (mem i hi) (mem j hj) (left.odd hg) (right.odd hg) same
  have eq (l) : (eval y (z i+z j) l:ℝ) = f i*y i l+f j*y j l := by
    rw [map_add,Pi.add_apply,Int.cast_add,left.2.1,right.2.1]
  by_cases e : f i < r ∨ f j < 1
  · exact .inr ⟨_,rectangle h hi hj hk first left.1 li right.1 lj e eq,rfl⟩
  push Not at e
  refine .inl ⟨k,hk,hg.2 _ _ (z k) ?_⟩
  congr 1
  funext l
  exact_mod_cast (show (eval y (z k) l:ℝ) = eval y (z i+z j) l by
    rw [first.2.1,he l,eq,li.antisymm e.1,lj.antisymm e.2]; ring)

end UniformCount.Columns
