module

public import UniformCount.FourMarks
public import UniformCount.SelectionPlane
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Supported sites on a three-column plane in a hypothetical
minimal failure. Two distinct sites force a step shorter than capacity. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {i j k : I}

variable {w t u : I → ℝ} {z b : I → ℤ} {q : ℕ} {c : I → ZMod q}
  {a : ZMod q} {S T : Finset I}

structure Tight (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q)) : Prop where
  hv : Vertex y
  hi : Function.Injective y
  hn : ∀ l, y l ≠ 0
  hw : ∀ l, 0 < w l ∧ w l < 1
  hq : 0 < q
  weight : 3+(A.card:ℝ) < ∑ l, w l
  avoid : 0 ∉ A
  trap : Trapped y w c A
  small : Smaller A.card

abbrev Single (y : I → XYZ) (w : I → ℝ) (c : I → ZMod q) (a : ZMod q) := Tight y w c {a}

theorem Single.ha (H : Single y w c a) : a ≠ 0 :=
  fun e => H.avoid (mem_singleton.mpr e.symm)

def Confined (S : Finset I) (t : I → ℝ) := ∀ l ∉ S, t l = 0

def Lift (y : I → XYZ) (w : I → ℝ) (t : I → ℝ) (z : I → ℤ) :=
  (∀ l, 0 ≤ t l ∧ t l < w l) ∧ ∀ l, ∑ m, t m*y m l = (eval y z l:ℝ)

theorem Witness.lift (h : Witness y w t z) (hw : ∀ i, 0 < w i) : Lift y w t z := by
  refine ⟨fun l => ⟨(h.1 l).1,?_⟩,h.2.2⟩
  by_cases e : t l = 0
  · rw [e]; exact hw _
  exact (h.1 l).2.1 e

theorem Confined.sum (h : Confined S t) (f : I → ℝ) :
    ∑ l, t l*f l = ∑ l ∈ S, t l*f l := by
  exact (sum_subset (subset_univ S) (fun m _ hm => by rw [h _ hm,zero_mul])).symm

theorem Confined.eval {G : Type} [AddCommGroup G] (h : Confined S t) (ht : Witness y w t z) (f : I → G) :
    Columns.eval f z = ∑ l ∈ S, z l • f l := by
  exact (sum_subset (subset_univ S) (f := fun m => z m • f m)
    (fun m _ hm => by rw [(ht.1 m).2.2 (h _ hm),zero_smul])).symm

theorem Confined.coord (h : Confined S t) (ht : Witness y w t z) (l) :
    (Columns.eval y z l:ℝ) = ∑ m ∈ S, (z m:ℝ)*y m l := by
  rw [h.eval ht,Finset.sum_apply,Int.cast_sum]
  exact sum_congr rfl fun m _ => by rw [Pi.smul_apply,zsmul_eq_mul,Int.cast_mul,Int.cast_id]

omit [Fintype I] in
theorem Diagonal.eq_set [DecidableEq I] {r} (h : Diagonal y i j k r)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hs : S.card ≤ 3) : S = {i,j,k} := by
  obtain ⟨e,f,g,_⟩ := h
  exact (eq_of_subset_of_card_le (by simp [insert_subset_iff,hi,hj,hk] : ({i,j,k} : Finset I) ⊆ S)
    (by simpa [e,f,g] using hs)).symm

namespace Tight
variable {A : Finset (ZMod q)} (H : Tight y w c A)
include H

theorem apart : Apart y := H.hv.apart H.hn H.hi

theorem nonempty : A.Nonempty := by
  obtain ⟨t,z,ht,_⟩ := polynomial_witness y w 1 (by simp)
    (by simp; linarith [H.weight,Nat.cast_nonneg (α := ℝ) A.card])
  exact ⟨_,H.trap t z ht⟩

theorem mass : 4 < ∑ l, w l := by
  have h : (1:ℝ) ≤ A.card := by exact_mod_cast card_pos.mpr H.nonempty
  linarith [H.weight]

theorem period : ∀ x, (∀ a ∈ A, a+x ∈ A) → x = 0 :=
  selection_period H.hq (fun l => (H.hw l).1) H.nonempty H.avoid H.weight H.trap H.small

theorem survival : Survives y w c A :=
  selection_survival H.hq H.avoid H.weight H.trap H.small

theorem missing (ht : Witness y w t z) (S : Finset I) (hs : S.card ≤ 2) : ¬Confined S t := by
  classical
  intro hc
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero ht.2.1.ne'
  have hm : i ∈ S := by_contra fun e => hi (hc _ e)
  obtain ⟨j,hj,hij⟩ : ∃ j, j ≠ i ∧ S ⊆ {i,j} := by
    by_cases e : ∃ j ∈ S, j ≠ i
    · obtain ⟨j,hj,h⟩ := e
      have eq := eq_of_subset_of_card_le (show ({i,j} : Finset I) ⊆ S by simp [insert_subset_iff,hm,hj])
        (by simpa [Ne.symm h] using hs)
      exact ⟨_,h,eq.ge⟩
    push Not at e
    obtain ⟨j,hj⟩ : ∃ j, j ≠ i := by
      by_contra! h
      have he : (univ : Finset I) = {i} := by ext; simp [h]
      have hh := H.mass
      rw [he,sum_singleton] at hh; linarith [(H.hw i).2]
    exact ⟨_,hj,fun k hk => by simp [e k hk]⟩
  have hc' : Confined {i,j} t := fun l hl => hc l (fun e => hl (hij e))
  have eq (l) : t i*y i l+t j*y j l = (z i:ℝ)*y i l+z j*y j l := by
    have h := ht.2.2 l
    rwa [hc'.sum,hc'.coord ht,sum_pair (Ne.symm hj),sum_pair (Ne.symm hj)] at h
  have he := (two_unique (H.apart i j (Ne.symm hj)) eq).1
  have h1 : 0 < z i ∧ z i < 1 := by
    exact_mod_cast (show (0:ℝ) < z i ∧ (z i:ℝ) < 1 by rw [← he]; exact
      ⟨(ht.1 i).1.lt_of_ne (Ne.symm hi),((ht.1 i).2.1 hi).trans (H.hw i).2⟩)
  omega

theorem size (h : Flat y S) (hi : i ∈ S) (hj : j ∈ S) (hne : i ≠ j) :
    S.card ≤ 3 :=
  H.hv.plane_set H.apart H.hn hne S fun k hk => (h i hi j hj k).mpr (.inl hk)

theorem three (ht : Witness y w t z) (hc : Confined S t) (hs : S.card ≤ 3) :
    S.card = 3 ∧ ∀ l ∈ S, 0 < t l := by
  classical
  have size : S.card = 3 := by
    by_contra e; exact H.missing ht S (by omega) hc
  refine ⟨size,fun l hl => (ht.1 l).1.lt_of_ne fun he => ?_⟩
  apply H.missing ht (S.erase l) (by rw [card_erase_of_mem hl,size])
  intro m hm
  by_cases e : m = l
  · exact e ▸ he.symm
  exact hc m (fun h => hm (mem_erase.mpr ⟨e,h⟩))

theorem axis [DecidableEq I] {r} (h : Diagonal y i j k r) (ht : Witness y w t z)
    (hc : Confined {i,j,k} t) :
    t j+t k = 1 ∧ (z j+z k = 1) ∧ t i+t k*r = (z i:ℝ)+z k*r ∧ 0 < t i ∧ 0 < t k := by
  obtain ⟨hij,hik,hjk,_,_,e⟩ := h
  have hp := (H.three ht hc (by simp [hij,hik,hjk])).2
  have eq (l) : (t i+t k*r)*y i l+(t j+t k)*y j l =
      ((z i:ℝ)+z k*r)*y i l+((z j:ℝ)+z k)*y j l := by
    have h := ht.2.2 l
    rw [hc.sum,hc.coord ht] at h
    simp only [sum_insert (show i ∉ ({j,k} : Finset I) by simp [hij,hik]),
      sum_insert (show j ∉ ({k} : Finset I) by simp [hjk]),sum_singleton,e l] at h
    linarith
  have ⟨e1,e2⟩ := two_unique (H.apart i j hij) eq
  have hl (l) : t l < 1 :=
    ((ht.lift (fun l => (H.hw l).1)).1 l).2.trans (H.hw l).2
  have hz : 0 < z j+z k ∧ z j+z k < 2 := by
    exact_mod_cast (show (0:ℝ) < z j+(z k:ℝ) ∧ (z j:ℝ)+z k < 2 by
      constructor <;> linarith [hl j,hl k,hp j (by simp),hp k (by simp)])
  have he : z j+z k = 1 := by omega
  exact ⟨e2.trans (by exact_mod_cast he),he,e1,hp i (by simp),hp k (by simp)⟩

variable {r : ℝ}

theorem min_axis [DecidableEq I] (h : Diagonal y i j k r) (m n : ℤ)
    (hp : 0 < (m:ℝ)+n*r) : r ≤ (m:ℝ)+n*r := by
  obtain ⟨hij,hik,hjk,hr,_,he⟩ := h
  by_contra! hl
  let d := ((m:ℝ)+n*r)/r
  have hd : 0 < d := div_pos hp hr
  have hd1 : d < 1 := (div_lt_one hr).mpr hl
  have e (l) : (eval y (tri i j k m (1-n) n) l:ℝ) = ((m:ℝ)+n*r)*y i l+1*y j l := by
    rw [tri_eval,he l]; push_cast; ring
  have av := he.available hr one_pos hp one_pos _ _ _ e
  have hv := H.hv _ av (tri i j k 0 (1-d) d)
    (tri_nonneg le_rfl (by linarith) hd.le) (by rw [tri_total]; linarith)
    (fun l => by rw [tri_sum,e,he l]; unfold d; field_simp; ring)
  apply hjk
  exact H.hi ((hv j (by simp [tri,hjk]; linarith)).trans (hv k (by simp [tri,hjk.symm,hd])).symm)

theorem long_axis [DecidableEq I] (h : Diagonal y i j k r)
    (ht : Witness y w t z) (hc : Confined {i,j,k} t) (hu : Witness y w u b)
    (hd : Confined {i,j,k} u) (hne : eval y z ≠ eval y b) :
    (∃ t' z', Witness y w t' z' ∧ Confined {i,j,k} t' ∧ 2*r ≤ t' i+t' k*r) := by
  obtain ⟨hij,hik,hjk,hr,_,e⟩ := id h
  obtain ⟨tj,_,te,ti,tk⟩ := H.axis h ht hc
  obtain ⟨uj,_,ue,ui,uk⟩ := H.axis h hu hd
  rcases lt_trichotomy (t i+t k*r) (u i+u k*r) with hl|hl|hl
  · have h1 := H.min_axis h (z i) (z k) (by rw [← te]; positivity)
    have h2 := H.min_axis h (b i-z i) (b k-z k) (by push_cast; linarith)
    push_cast at h2
    exact ⟨u,b,hu,hd,by linarith⟩
  · apply (hne _).elim
    funext l
    suffices hh : (eval y z l:ℝ) = eval y b l by exact_mod_cast hh
    rw [← ht.2.2,← hu.2.2,hc.sum,hd.sum]
    simp only [sum_insert (show i ∉ ({j,k} : Finset I) by simp [hij,hik]),
      sum_insert (show j ∉ ({k} : Finset I) by simp [hjk]),sum_singleton,e l]
    linear_combination (y i l:ℝ)*hl+(y j l:ℝ)*tj-(y j l:ℝ)*uj
  have h1 := H.min_axis h (b i) (b k) (by rw [← ue]; positivity)
  have h2 := H.min_axis h (z i-b i) (z k-b k) (by push_cast; linarith)
  push_cast at h2
  exact ⟨t,z,ht,hc,by linarith⟩

end Tight

theorem Single.mark (H : Single y w c a) (ht : Witness y w t z) : eval c z = a :=
  mem_singleton.mp (H.trap t z ht)

end UniformCount.Columns
