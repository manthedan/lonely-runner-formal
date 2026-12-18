module

public import UniformCount.CenterStep
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Removing a unit segment reduces the allowed set unless its step
is a period. In the kernel direction count levels instead. -/

@[expose] public section
noncomputable section
namespace UniformCount.Center
open Finset
open Planar (Point)

variable {I G : Type} [Fintype I] [AddCommGroup G]
  {v : I → Point} {w u : I → ℝ} {p q : Point} {a : Vec}
  {χ : Point →+ G} {A : Finset G}

def Cap (v : I → Point) (w : I → ℝ) (b : ℝ) :=
  ∀ p q, Frame p q → mass v w p ≤ b

def Rigid (A : Finset G) := ∀ z, (∀ x ∈ A, x+z ∈ A) → z = 0

theorem Cap.sub {b} (hc : Cap v w b) (hu : ∀ i, 0 ≤ u i) : Cap v (w-u) b :=
  fun p q h => (sum_le_sum fun i _ => sub_le_self (w i) (hu i)).trans (hc p q h)

theorem Step.left (hs : Step v w u p) : ∀ i, 0 ≤ (w-u) i := fun i => sub_nonneg.mpr (hs.1 i).2

theorem Step.total (hs : Step v w u p) : ∑ i, w i ≤ (∑ i, (w-u) i)+1 := by
  rw [Pi.sub_def,sum_sub_distrib]; linarith [hs.2.1]

theorem Step.shift (hs : Step v w u p) (ha : Holds v w a χ A) :
    ∃ b, ∀ x, Hit v (w-u) b x → χ x ∈ A ∧ χ x+χ p ∈ A := by
  refine ⟨a-(1/2:ℝ) • real p,fun x hx => ?_⟩
  unfold Hit at hx
  have h := hx.add hs.2.2
  have h' := hx.add hs.2.2.neg
  rw [sub_add_cancel] at h h'
  constructor
  · apply ha; unfold Hit
    convert h' using 1; module
  rw [← map_add]; apply ha; unfold Hit; rw [map_add]
  convert h using 1; module

theorem Step.reduce (hs : Step v w u p) (ha : Holds v w a χ A) (h0 : 0 ∉ A)
    (hex : ∃ x ∈ A, x+χ p ∉ A) :
    ∃ B : Finset G, 0 ∉ B ∧ B.card < A.card ∧ ∃ b, Holds v (w-u) b χ B := by
  classical
  obtain ⟨x,hx,he⟩ := hex
  obtain ⟨b,hb⟩ := hs.shift ha
  exact ⟨A.erase x,fun h => h0 (mem_erase.mp h).2,card_lt_card (erase_ssubset hx),b,
    fun y hy => mem_erase.mpr ⟨fun e => he (e ▸ (hb y hy).2),(hb y hy).1⟩⟩

theorem Step.lower (hs : Step v w u p) (ha : Holds v w a χ A) (h0 : 0 ∉ A)
    (hr : Rigid A) (hn : χ p ≠ 0) :
    ∃ B : Finset G, 0 ∉ B ∧ B.card < A.card ∧ ∃ b, Holds v (w-u) b χ B := by
  apply hs.reduce ha h0
  by_contra! he
  exact hn (hr _ he)

theorem Step.count [Finite G] (hs : Step v w u p) (h : Frame p q)
    (hm : mass v (w-u) p = 0) (hz : χ p = 0) (ha : Holds v w a χ A) (h0 : 0 ∉ A) :
    (∑ i, w i) ≤ (A.card:ℝ)+2 := by
  have hb := side_bound hs.left v p
  obtain ⟨s,t,rfl⟩ := h.solve a
  by_contra! he
  have hn : (A.card:ℝ)+1 < breadth v (w-u) p := by linarith [hs.total]
  let l := t-breadth v (w-u) p/2
  have hh := interval_cosets (⊥ : AddSubgroup G) (χ q) A h0 (a := l)
    (b := l+breadth v (w-u) p) (m := A.card+1) (by push_cast; linarith) (by
      intro j hj hj' x hx
      unfold l at hj hj'
      obtain ⟨r,hr⟩ := h.transverse hs.left (b := j-t) (by
        linarith [(abs_le.mpr ⟨by linarith,by linarith⟩ : |(j:ℝ)-t| ≤ breadth v (w-u) p/2)])
      obtain ⟨i,hi⟩ := round (s+r)
      have hseg := hs.2.2.scale (s := 2*((i:ℝ)-(s+r))) (by rw [abs_mul]; norm_num; exact hi)
      have fit := hr.add hseg
      rw [sub_add_cancel] at fit
      have mem := ha (i • p+j • q) (by
        unfold Hit; rw [map_add,real_mul,real_mul]; convert fit using 1; module)
      have : x = 0 := hx
      simpa only [map_add,map_zsmul,hz,this,zero_add,add_zero,smul_zero] using mem)
  exact (Nat.lt_succ_self _).not_ge ((Nat.le_mul_of_pos_right _ (show 0 < Nat.card
    (⊥ : AddSubgroup G) from Nat.card_pos)).trans hh)

theorem light_shift [Finite G] (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hc : Cap v w 1) (hm : 3 < ∑ i, w i) (ha : Holds v w a χ A) (h0 : 0 ∉ A)
    (hl : (A.card:ℝ)+2 < ∑ i, w i) :
    ∃ p u, Step v w u p ∧ χ p ≠ 0 := by
  obtain ⟨p,q,t,h,hs⟩ := step hw hn hm
  obtain ⟨d,hd,he⟩ := h.absorb hn (hc p q h) hs
  exact ⟨p,d,hd,fun hz => hl.not_ge (hd.count h he hz ha h0)⟩

theorem one [Finite G] (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0)
    (hc : Cap v w 1) (hm : 3 < ∑ i, w i) (ha : Holds v w a χ A)
    (h0 : 0 ∉ A) (hl : A.card ≤ 1) : False := by
  obtain ⟨p,u,hs,he⟩ := light_shift hw hn hc hm ha h0 (by
    have h : (A.card:ℝ) ≤ 1 := by exact_mod_cast hl
    linarith)
  obtain ⟨b,hb⟩ := hs.shift ha
  obtain ⟨x,hx⟩ := cover hs.left hn (by linarith [hs.total]) (hc.sub fun i => (hs.1 i).1) b
  have eq := card_le_one.mp hl _ (hb x hx).2 _ (hb x hx).1
  exact he (by simpa using eq)

theorem wide_cover (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0) (hm : 2 < ∑ i, w i)
    (ht : ∀ p q, Frame p q → 1 < mass v w p → 1 ≤ breadth v w p) (a : Vec) :
    ∃ x, Hit v w a x := by
  by_cases h : Cap v w 1
  · exact cover hw hn hm h a
  unfold Cap at h; push Not at h
  obtain ⟨p,q,h,hp⟩ := h
  exact h.hit hw hn hp.le (ht p q h hp) a

theorem cover_three (hw : ∀ i, 0 ≤ w i) (hn : ∀ i, v i ≠ 0) (hm : 3 < ∑ i, w i)
    (hc : Cap v w 2) (a : Vec) : ∃ x, Hit v w a x :=
  wide_cover hw hn (by linarith) (fun p q h _ => by linarith [hc p q h,side_bound hw v p]) a

end UniformCount.Center
