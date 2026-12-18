module

public import UniformCount.HullPlanes
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! In a plane with a repeated nonzero parity, at most two columns
are odd. The sum of the pair occupies a fourth type of slot besides
the individual odd columns and zero, in the plane's own lattice. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ}

def ExactParity (y : I → XYZ) (g : (I → ℤ) → ParityVector 3) :=
  Halves y g ∧ ∀ a b c, eval y c + eval y c = eval y a + eval y b → g a = g b

variable {g : (I → ℤ) → ParityVector 3}

theorem ExactParity.even (h : ExactParity y g) (z) (hz : g z = 0) :
    ∃ b, eval y b + eval y b = eval y z := by
  obtain ⟨b,hb⟩ := h.1.2 z 0 (hz.trans h.1.1.symm)
  exact ⟨b,by funext j; simpa [two_mul] using hb j⟩

theorem ExactParity.same (h : ExactParity y g) (a b) (e : g a = g b) :
    ∃ c, eval y c + eval y c = eval y a + eval y b := by
  obtain ⟨c,hc⟩ := h.1.2 _ _ e
  exact ⟨c,by funext j; simpa [two_mul] using hc j⟩

theorem ExactParity.odd_plane (hg : ExactParity y g) (h : Vertex y) (ha : Apart y)
    {z : I → I → ℤ} (hz : ∀ i, eval y (z i) = y i) {i j} (hne : i ≠ j)
    (he : g (z i) = g (z j)) (S : Finset I) (hi : i ∈ S) (hj : j ∈ S)
    (hn : ∀ k ∈ S, g (z k) ≠ 0) (hp : ∀ k ∈ S, triple (y i) (y j) (y k) = 0) :
    S.card ≤ 2 := by
  classical
  let v (k : S) := y k
  let a := normal (y i) (y j)
  have ne := normal_ne (ha i j hne)
  have plane (k : S) : ∑ l, a l*v k l = 0 := hp k k.property
  obtain ⟨f,hf⟩ := colors_plane a ne plane
  let d (k : S) : S → ℤ := Pi.single k 1
  have hd (k) : eval v (d k) = v k := by simp [d,eval,Pi.single_apply]
  have hr (k) : Ray v k (d k) := ⟨1,one_pos,le_rfl,by simp [hd]⟩
  have no (l m : S) (hl : l ≠ m) {b : S → ℤ}
      (hb : ∀ k, 2*eval v b k = v l k+v m k) : False := by
    have hex := plane_pair (ha.restrict S) a ne plane hl
    have hv := (h.restrict S) _ (hex.available hb)
    let t (k : S) : ℝ := (if k = l then 1/2 else 0)+(if k = m then 1/2 else 0)
    have eq (k) : ∑ r, t r*v r k = (eval v b k:ℝ) := by
      have hh : 2*(eval v b k:ℝ) = v l k+(v m k:ℝ) := by exact_mod_cast hb k
      simp only [t,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
      linarith
    have hh := hv t (by intro k; unfold t; split_ifs <;> norm_num)
      (by norm_num [t,sum_add_distrib]) eq
    apply ha.restrict S l m hl
    change ∀ j, 0 < t j → v j = eval v b at hh
    change Parallel (v l) (v m)
    rw [hh l (by simp [t,hl]),hh m (by simp [t,Ne.symm hl])]
    intro _ _; ring
  have inj : Function.Injective (f ∘ d) := by
    intro l m hm
    by_contra hl
    exact (h.restrict S).no_pair (ha.restrict S) hf hr hl hm
      (plane_pair (ha.restrict S) a ne plane hl)
  let L := eval (fun k : S => z k)
  have lift (b) : eval y (L b) = eval v b := by
    change eval y (∑ k : S, b k • z k) = ∑ k, b k • v k
    simp only [map_sum,map_zsmul,hz,v]
  let l : S := ⟨i,hi⟩
  let m : S := ⟨j,hj⟩
  let p := d l + d m
  obtain ⟨c,hc⟩ := hg.same _ _ he
  have odd (k : S) (b : S → ℤ) (r) (hb : eval v b = eval y r + eval y r)
      (e : f (d k) = f b) : False := by
    obtain ⟨u,hu⟩ := hf.2 _ _ e
    apply hn _ k.property
    rw [← hg.1.1]
    apply hg.2 _ _ (L u - r)
    rw [map_sub,lift,map_zero,hz,add_zero]
    have hh : eval v u + eval v u = v k + (eval y r + eval y r) := by
      rw [← hb,← hd k]; funext s; simpa [two_mul] using hu s
    change _ = v k
    rw [sub_add_sub_comm,hh,add_sub_cancel_right]
  have fp : f p ≠ 0 := by
    intro he
    obtain ⟨b,hb⟩ := hf.2 p 0 (he.trans hf.1.symm)
    exact no l m (fun e => hne (congrArg Subtype.val e)) (b := b)
      (by simpa [p,hd] using hb)
  have sub : univ.image (f ∘ d) ⊆ ((univ : Finset (ParityVector 2)).erase 0).erase (f p) := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := mem_image.mp hb
    refine mem_erase.mpr ⟨odd k p c ?_,mem_erase.mpr
      ⟨fun e => odd k 0 0 (by simp) (by rw [hf.1]; exact e),mem_univ _⟩⟩
    rw [hc,hz,hz,show eval v p = v l + v m by simp [p,hd]]
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_coe,
    card_erase_of_mem (mem_erase.mpr ⟨fp,mem_univ _⟩),card_erase_of_mem (mem_univ _),card_univ] at le
  simpa [ParityVector,ZMod.card] using le

end UniformCount.Columns
