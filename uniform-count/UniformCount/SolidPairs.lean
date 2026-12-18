module

public import UniformCount.Compressed
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every pair of compressed columns generates all the source lattice
points in its plane. Round both coefficients down, then use either the
remainder or its complement in the unit square. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J]
  {y : I → XYZ} {w : I → ℝ} {v : J → XYZ} {u : J → ℝ} {i j k : J}
  {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}

namespace Compressed
variable (C : Compressed y w v u)
include C

theorem lattice (z : J → ℤ) : eval v z ∈ (eval y).range :=
  AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.zsmul_mem _ (C.lat j) _)

theorem vertex : Vertex v := by
  rintro x ⟨z,_,rfl,_⟩ a ha hs he
  exact C.solid _ (C.lattice z) a ⟨ha,he⟩ hs

theorem ne (H : Few y w c A) (i) : v i ≠ 0 := by
  classical
  intro e
  let t : J → ℝ := Pi.single i (u i/2)
  have ht j : 0 ≤ t j ∧ t j < u j := by
    by_cases hj : j = i
    · subst j; simp [t,(half_pos (C.wt i).1).le,half_lt_self (C.wt i).1]
    simp [t,hj,(C.wt j).1]
  obtain ⟨s,hs,hp,_,he⟩ := C.pull t (fun j => ⟨(ht j).1,fun _ => (ht j).2⟩)
    (by simpa [t] using half_pos (C.wt i).1)
  exact H.pointed (fun j => (hs j).1) hp (fun l => by rw [he]; simp [t,e,Pi.single_apply,ite_mul])

theorem apart (H : Few y w c A) : Apart v := C.vertex.apart (C.ne H) C.inj

theorem no_fraction {x : XYZ} (hx : x ∈ (eval y).range) (hne : ¬Parallel (v i) (v j))
    {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hb : 0 ≤ b) (hb' : b < 1)
    (he : ∀ l, (x l:ℝ) = a*v i l+b*v j l) : a = 0 ∧ b = 0 := by
  classical
  have small {r s : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hs : 0 ≤ s) (hs' : s < 1)
      (hl : r+s ≤ 1) {p : XYZ} (hp : p ∈ (eval y).range)
      (eq : ∀ l, (p l:ℝ) = r*v i l+s*v j l) : r = 0 ∧ s = 0 := by
    have ne : i ≠ j := by rintro rfl; exact hne (fun _ _ => by ring)
    have test := C.solid p hp (tri i j i r s 0)
      ⟨tri_nonneg hr hs le_rfl,fun l => by rw [tri_sum,zero_mul,add_zero,eq]⟩
      (by rw [tri_total,add_zero]; exact hl)
    constructor
    · by_contra hn
      have ep := test i (by simp [tri,ne,hr.lt_of_ne (Ne.symm hn)])
      exact hr'.ne (two_unique hne (u := r) (v := s) (x := 1) (y := 0)
        (fun l => by rw [← eq,← ep]; ring)).1
    by_contra hn
    have ep := test j (by simp [tri,ne.symm,hs.lt_of_ne (Ne.symm hn)])
    exact hs'.ne (two_unique hne (u := r) (v := s) (x := 0) (y := 1)
      (fun l => by rw [← eq,← ep]; ring)).2
  by_cases h : a+b ≤ 1
  · exact small ha ha' hb hb' h hx he
  have hp := (eval y).range.sub_mem ((eval y).range.add_mem (C.lat i) (C.lat j)) hx
  have hz := small (r := 1-a) (s := 1-b) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) hp (fun l => by
      simp only [Pi.sub_apply,Pi.add_apply,
        Int.cast_sub,Int.cast_add,he]; ring)
  exfalso; linarith [hz.1]

theorem integral {x : XYZ} (hx : x ∈ (eval y).range) (hne : ¬Parallel (v i) (v j))
    {a b : ℝ} (he : ∀ l, (x l:ℝ) = a*v i l+b*v j l) :
    ∃ m n : ℤ, a = m ∧ b = n ∧ x = m • v i+n • v j := by
  let p := x-(⌊a⌋ • v i+⌊b⌋ • v j)
  have hp : p ∈ (eval y).range := (eval y).range.sub_mem hx
    ((eval y).range.add_mem ((eval y).range.zsmul_mem (C.lat i) _)
      ((eval y).range.zsmul_mem (C.lat j) _))
  have eq l : (p l:ℝ) = (a-⌊a⌋)*v i l+(b-⌊b⌋)*v j l := by
    simp only [p,Pi.sub_apply,Pi.add_apply,Pi.smul_apply]
    simp only [zsmul_eq_mul,Int.cast_id,Int.cast_sub,Int.cast_add,Int.cast_mul,he]
    ring
  obtain ⟨h1,h2⟩ := C.no_fraction hp hne (sub_nonneg.mpr (Int.floor_le a))
    (by linarith [Int.lt_floor_add_one a]) (sub_nonneg.mpr (Int.floor_le b))
    (by linarith [Int.lt_floor_add_one b]) eq
  refine ⟨⌊a⌋,⌊b⌋,sub_eq_zero.mp h1,sub_eq_zero.mp h2,sub_eq_zero.mp ?_⟩
  change p = 0
  funext l
  exact_mod_cast (show (p l:ℝ) = 0 by rw [eq,h1,h2]; ring)

theorem unit (H : Few y w c A) {r : ℝ} (h : Diagonal v i j k r) : r = 1 := by
  obtain ⟨hij,_,_,hr,hr',he⟩ := h
  by_contra hn
  have hh := C.no_fraction ((eval y).range.sub_mem (C.lat k) (C.lat j)) (C.apart H i j hij)
    hr.le (hr'.lt_of_ne hn) (b := 0) le_rfl zero_lt_one
    (fun l => by simp [he l])
  exact hr.ne' hh.1

theorem seven (H : Few y w c A) : Fintype.card J ≤ 7 := by
  classical
  obtain ⟨g,hg,hg',_⟩ := colors y
  choose z hz using C.lat
  have ne i : g (z i) ≠ 0 := by
    intro e
    obtain ⟨x,hx⟩ := hg' _ _ (e.trans hg.symm)
    have eq l : (1/2:ℝ)*v i l = eval y x l := by
      have hh := hx l
      rw [hz,map_zero,Pi.zero_apply,add_zero] at hh
      linarith [show 2*(eval y x l:ℝ) = v i l by exact_mod_cast hh]
    have he := C.solid _ ⟨x,rfl⟩ (Pi.single i (1/2))
      ⟨fun j => by simp [Pi.single_apply]; split <;> norm_num,fun l => by simpa [Pi.single_apply,ite_mul] using eq l⟩
      (by simp; norm_num) i (by simp)
    apply C.ne H i
    funext l
    have h := eq l; rw [← he] at h
    exact_mod_cast (show (v i l:ℝ) = 0 by linarith)
  have inj : Function.Injective (g ∘ z) := by
    intro i j e
    by_contra hn
    obtain ⟨x,hx⟩ := hg' (z i) (z j) e
    have eq l : (eval y x l:ℝ) = 1/2*v i l+1/2*v j l := by
      have hh := hx l; rw [hz,hz] at hh
      linarith [show 2*(eval y x l:ℝ) = v i l+(v j l:ℝ) by exact_mod_cast hh]
    exact (by norm_num : (1/2:ℝ) ≠ 0)
      (C.no_fraction ⟨x,rfl⟩ (C.apart H i j hn) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) eq).1
  have sub : univ.image (g ∘ z) ⊆ (univ : Finset (ParityVector 3)).erase 0 := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_erase.mpr ⟨ne _,mem_univ _⟩
  have le := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,card_erase_of_mem (mem_univ _),card_univ] at le
  simpa [ParityVector,Fintype.card_fun,ZMod.card] using le

end Compressed
end UniformCount.Columns
