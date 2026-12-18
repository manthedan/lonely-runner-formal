module

public import UniformCount.RayParity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An interior point of a chord cannot have an integral representation
in the active lattice if its positive coefficients expose the full cone. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w : I → ℝ}
  {v : J → XYZ} {u : J → ℝ}

theorem Transfer.nonzero (h : Transfer y w v u) (he : Expensive y w) (hu : ∀ j, 0 < u j)
    (i) : v i ≠ 0 := by
  classical
  intro hz
  let a := min (u i / 2) 1
  have hp : 0 < a := lt_min (by linarith [hu i]) one_pos
  have hl : a < u i := (min_le_left ..).trans_lt (by linarith [hu i])
  let t j := if j = i then a else 0
  obtain ⟨s,hs,hs',hc,hy⟩ := h t
    (fun j => by by_cases e : j = i <;> simp [t,e,hp.le,hl]) (by simpa [t] using hp)
  apply (he s hs hs' 0 0 (by simp) (fun l => by rw [hy]; simp [t,ite_mul,hz]) (by simp)).not_ge
  exact hc.trans (by simpa [t] using (show a ≤ 1 from min_le_right ..))

theorem Vertex.restrict (h : Vertex y) (S : Finset I) : Vertex (fun i : S => y i) := by
  classical
  intro x hx a ha hs he i hi
  let t j := if hj : j ∈ S then a ⟨j,hj⟩ else 0
  have ht (j : S) : t j = a j := by simp [t]
  apply h x (hx.trans fun _ => available_self ..) t _ _ _ i ((ht i).symm ▸ hi)
  · intro j; unfold t; split; exact ha _; exact le_rfl
  · rw [← sum_subset (subset_univ S) (fun j _ hj => by simp [t,hj]),← sum_coe_sort]
    simp only [ht]; exact hs
  intro l
  rw [← sum_subset (subset_univ S) (fun j _ hj => by simp [t,hj]),← sum_coe_sort]
  simp only [ht]; exact he l

theorem Vertex.apart (h : Vertex y) (hn : ∀ i, y i ≠ 0) (hi : Function.Injective y) : Apart y := by
  classical
  have ho : NoOrigin y (fun _ => 1) := by
    intro t ht hp he
    let s j := t j/(∑ i, t i)
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    apply hn i
    apply h 0 (available_zero _) s (fun j => div_nonneg (ht j).1 hp.le)
    · simp [s,← sum_div,div_self hp.ne']
    · intro j; simp [s,div_mul_eq_mul_div,← sum_div,he]
    exact div_pos (lt_of_le_of_ne (ht i).1 (Ne.symm hi)) hp
  have short (i j) (hne : y i ≠ y j) (r : ℝ) (hr : 0 < r) (hl : r < 1)
      (he : ∀ l, (y j l:ℝ) = r*y i l) : False := by
    apply hne
    exact h _ (available_self y j) (fun k => if k = i then r else 0)
      (by intro k; split <;> simp [hr.le]) (by simpa using hl.le)
      (fun l => by simp [ite_mul,he]) i (by simp [hr])
  intro i j hne hpar
  rcases ray_order ho one_pos hpar (hi.ne hne) with ⟨r,hr,hl,he⟩|⟨r,hr,hl,he⟩
  · exact short i j (hi.ne hne) r hr hl he
  exact short j i (hi.ne hne).symm r hr hl he

def HullPoint (y : I → XYZ) (z : I → ℤ) (t : I → ℝ) :=
  (∀ i, 0 ≤ t i) ∧ (∑ i, t i) ≤ 1 ∧ ∀ l, ∑ i, t i*y i l = (eval y z l:ℝ)

theorem Ray.counts {i : I} {z} (h : Ray y i z) : ∃ t, HullPoint y z t ∧ 0 < t i := by
  classical
  obtain ⟨r,hr,hl,he⟩ := h
  exact ⟨fun j => if j = i then r else 0,⟨fun j => by dsimp only; split <;> simp [hr.le],
    by simpa using hl,fun l => by simp [ite_mul,he]⟩,by simp [hr]⟩

theorem BetweenRays.counts {i j : I} {z} (h : BetweenRays y i j z) :
    ∃ t, HullPoint y z t ∧ 0 < t i ∧ 0 < t j := by
  classical
  obtain ⟨r,s,hr,hs,hl,he⟩ := h
  refine ⟨fun k => (if k = i then r else 0)+(if k = j then s else 0),⟨?_,?_,?_⟩,?_,?_⟩
  · intro k; dsimp only; split_ifs <;> positivity
  · simpa [sum_add_distrib] using hl
  · intro l; simp [add_mul,ite_mul,sum_add_distrib,he]
  · dsimp only; split_ifs <;> first | positivity | contradiction
  dsimp only; split_ifs <;> first | positivity | contradiction

def InteriorCounts (y : I → XYZ) (t : I → ℝ) :=
  ∃ f : I → ℝ, (∀ i, t i = 0 → 0 < f i) ∧ ∀ l, ∑ i, f i*y i l = 0

variable {t s : I → ℝ} {z : I → ℤ}

theorem InteriorCounts.available (h : InteriorCounts y t) (hp : HullPoint y z t) :
    Available y (eval y z) := by
  obtain ⟨f,hf,he⟩ := h
  let N := 1+∑ i, |f i/t i|
  have hn : 0 < N := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  have pos (i) : 0 < t i + f i / N := by
    by_cases hz : t i = 0
    · rw [hz,zero_add]; exact div_pos (hf i hz) hn
    have hi := lt_of_le_of_ne (hp.1 i) (Ne.symm hz)
    have hl : -(f i/t i) < N := (neg_le_abs _).trans_lt
      ((single_le_sum (fun j _ => abs_nonneg (f j/t j)) (mem_univ i)).trans_lt
        (lt_add_of_pos_left _ one_pos))
    rw [← neg_div,div_lt_iff₀ hi] at hl
    rw [← neg_lt_iff_pos_add,← neg_div,div_lt_iff₀ hn]; linarith
  refine ⟨z,fun i => t i+f i/N,rfl,fun i => ⟨(pos i).le,fun e => ((pos i).ne' e).elim⟩,fun l => ?_⟩
  simp only [add_mul,div_mul_eq_mul_div,sum_add_distrib,← sum_div,he,hp.2.2,zero_div,add_zero]

theorem ExposedPair.interior {i j : I} (h : ExposedPair y i j)
    (hi : 0 < t i) (hj : 0 < t j) : InteriorCounts y t := by
  classical
  obtain ⟨u,hu,he⟩ := h
  refine ⟨fun k => u k - (if k = i then 1/2 else 0) - (if k = j then 1/2 else 0),?_,?_⟩
  · intro k hk
    have h1 : k ≠ i := by rintro rfl; linarith
    have h2 : k ≠ j := by rintro rfl; linarith
    simp [h1,h2,hu]
  intro l
  simp only [sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,he]
  ring

theorem interior_three {i j k : I} (hi : 0 < t i) (hj : 0 < t j) (hk : 0 < t k)
    (hd : triple (y i) (y j) (y k) ≠ 0) : InteriorCounts y t := by
  classical
  obtain ⟨a,b,c,h⟩ := resolve_three hd (-(∑ i, y i))
  refine ⟨fun l => 1+(if l = i then a else 0)+(if l = j then b else 0)+
    (if l = k then c else 0),?_,?_⟩
  · intro l hl
    have h1 : l ≠ i := by rintro rfl; linarith
    have h2 : l ≠ j := by rintro rfl; linarith
    have h3 : l ≠ k := by rintro rfl; linarith
    simp [h1,h2,h3]
  intro l
  have hh := h l
  simp only [Pi.neg_apply,Finset.sum_apply,Int.cast_neg,Int.cast_sum] at hh
  simp only [add_mul,ite_mul,zero_mul,one_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  linarith

theorem Vertex.block (h : Vertex y) (ha : Apart y) {n} {g : (I → ℤ) → ParityVector n} (hg : Halves y g)
    {a b} (he : g a = g b) (ht : HullPoint y a t) (hs : HullPoint y b s)
    {i j} (hne : i ≠ j) (hi : 0 < t i + s i) (hj : 0 < t j + s j) :
    ¬InteriorCounts y (t+s) := by
  intro he'
  obtain ⟨z,hz⟩ := hg.2 a b he
  let r k := (t k+s k)/2
  have hr : HullPoint y z r := by
    refine ⟨fun k => div_nonneg (add_nonneg (ht.1 k) (hs.1 k)) (by norm_num),?_,fun l => ?_⟩
    · unfold r; rw [← sum_div,sum_add_distrib]; linarith [ht.2.1,hs.2.1]
    have h' : 2*(eval y z l:ℝ) = eval y a l + (eval y b l:ℝ) := by exact_mod_cast hz l
    simp only [r,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,ht.2.2,hs.2.2]
    linarith
  obtain ⟨f,hf,hf'⟩ := he'
  have hin : InteriorCounts y r := ⟨f,fun k hk => hf k
    (show t k+s k = 0 by unfold r at hk; linarith),hf'⟩
  have eq := h _ (hin.available hr) r hr.1 hr.2.1 hr.2.2
  apply ha i j hne
  rw [eq i (by unfold r; linarith),eq j (by unfold r; linarith)]
  intro _ _; ring

end UniformCount.Columns
