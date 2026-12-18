module

public import UniformCount.OddPlane
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A mixed point remembers two positive coefficients. Repeatedly
halving towards zero or a specified point cannot preserve a nonzero
integral minor. This also handles pairs of even columns. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {g : (I → ℤ) → ParityVector 3}
  {i j : I} {a b c : I → ℤ} {s t : I → ℝ}

def Mixed (y : I → XYZ) (i j : I) (a : I → ℤ) :=
  ∃ t, HullPoint y a t ∧ 0 < t i ∧ 0 < t j

theorem origin_hull (y : I → XYZ) : HullPoint y 0 0 := by simp [HullPoint]

theorem Mixed.mid (h : Mixed y i j a) (ht : HullPoint y b t)
    (he : eval y c + eval y c = eval y a + eval y b) : Mixed y i j c := by
  obtain ⟨s,hs,hi,hj⟩ := h
  let r k := (s k+t k)/2
  refine ⟨r,⟨fun k => div_nonneg (add_nonneg (hs.1 k) (ht.1 k)) (by norm_num),?_,?_⟩,
    half_pos (add_pos_of_pos_of_nonneg hi (ht.1 _)),half_pos (add_pos_of_pos_of_nonneg hj (ht.1 _))⟩
  · unfold r; rw [← sum_div,sum_add_distrib]; linarith [hs.2.1,ht.2.1]
  intro l
  have hh : eval y c l + (eval y c l:ℝ) = eval y a l + (eval y b l:ℝ) := by
    exact_mod_cast (show eval y c l + eval y c l = eval y a l + eval y b l from congrFun he l)
  simp only [r,div_mul_eq_mul_div,← sum_div,add_mul,sum_add_distrib,ht.2.2,hs.2.2]
  linarith

theorem Mixed.odd (hg : ExactParity y g) (h : Mixed y i j a) (hne : eval y a ≠ 0) :
    ∃ z, Mixed y i j z ∧ g z ≠ 0 := by
  classical
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
  have ex : ∃ d : ℕ, ∃ b, Mixed y i j b ∧ eval y b l ≠ 0 ∧ (eval y b l).natAbs = d :=
    ⟨_,a,h,hl,rfl⟩
  obtain ⟨z,hz,hn,hd⟩ := Nat.find_spec ex
  refine ⟨z,hz,fun he => ?_⟩
  obtain ⟨c,hc⟩ := hg.even z he
  have hh : eval y c l + eval y c l = eval y z l := congrFun hc l
  have ht := hz.mid (origin_hull y) (c := c) (by simpa using hc)
  have := Nat.find_min' ex ⟨c,ht,by omega,rfl⟩
  omega

theorem Mixed.another (hg : ExactParity y g) (h : Mixed y i j a)
    (ht : HullPoint y b t) (hn : ¬Parallel (eval y b) (eval y a)) :
    ∃ z, Mixed y i j z ∧ g z ≠ 0 ∧ g z ≠ g b := by
  classical
  unfold Parallel at hn
  push Not at hn
  obtain ⟨k,l,hkl⟩ := hn
  let D (x : XYZ) := eval y b k*x l-eval y b l*x k
  have ex : ∃ d : ℕ, ∃ z, Mixed y i j z ∧ D (eval y z) ≠ 0 ∧ (D (eval y z)).natAbs = d :=
    ⟨_,a,h,sub_ne_zero.mpr hkl,rfl⟩
  obtain ⟨z,hz,hne,hd⟩ := Nat.find_spec ex
  have step (c) (s) (hs : HullPoint y c s) (hc : D (eval y c) = 0) (he : g z = g c) : False := by
    obtain ⟨x,hx⟩ := hg.same _ _ he
    have hD (v w : XYZ) : D (v+w) = D v + D w := by simp only [D,Pi.add_apply]; ring
    have hh := congrArg D hx
    rw [hD,hD,hc,add_zero] at hh
    have := Nat.find_min' ex ⟨x,hz.mid hs hx,by omega,rfl⟩
    omega
  exact ⟨z,hz,fun e => step 0 _ (origin_hull y) (by simp [D]) (e.trans hg.1.1.symm),
    step b _ ht (by unfold D; ring)⟩

theorem Mixed.confined (h : Mixed y i j a) (hv : Vertex y) (ha : Apart y)
    (hg : ExactParity y g) (hne : i ≠ j) (he : g a = g b)
    (hs : HullPoint y b s) {k} (hk : 0 < s k) : triple (y i) (y j) (y k) = 0 := by
  obtain ⟨t,ht,hi,hj⟩ := h
  have hi' := add_pos_of_pos_of_nonneg hi (hs.1 i)
  have hj' := add_pos_of_pos_of_nonneg hj (hs.1 j)
  by_contra hd
  exact hv.block ha hg.1 he ht hs hne hi' hj'
    (interior_three hi' hj' (add_pos_of_nonneg_of_pos (ht.1 k) hk) hd)

theorem mid_mixed (he : eval y c + eval y c = y i + y j) : Mixed y i j c := by
  apply BetweenRays.counts
  refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,fun l => ?_⟩
  have hh : eval y c l + (eval y c l:ℝ) = y i l + (y j l:ℝ) := by
    exact_mod_cast (show eval y c l + eval y c l = y i l+y j l from congrFun he l)
  linarith

theorem Vertex.no_scale (h : Vertex y) (hn : y i ≠ 0) {x} (hx : Available y x)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1) (he : ∀ l, (x l:ℝ) = r*y i l) : False := by
  classical
  have hh := h _ hx (fun k => if k = i then r else 0)
    (by intro k; split <;> simp [hr.le]) (by simpa using hr'.le)
    (by intro l; simp [ite_mul,he]) i (by simp [hr])
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  have eq := he l
  rw [← hh] at eq
  have hz : (y i l:ℝ) ≠ 0 := by exact_mod_cast (show y i l ≠ 0 from hl)
  exact hz ((mul_eq_zero.mp (show (1-r)*y i l = (0:ℝ) by linarith)).resolve_left (by linarith))

theorem Vertex.sum_ray (h : Vertex y) (hn : ∀ k, y k ≠ 0) (hi : Function.Injective y)
    (hne : i ≠ j) {k} (hz : y i + y j ≠ y k) (he : eval y c + eval y c = y i + y j) :
    ¬Parallel (y k) (eval y c) := by
  classical
  intro hpar
  obtain ⟨l,hl⟩ := Function.ne_iff.mp (hn k)
  have nk : (y k l:ℝ) ≠ 0 := by exact_mod_cast (show y k l ≠ 0 from hl)
  let r := (y i l+(y j l:ℝ))/y k l
  have eq (m) : (y i m:ℝ)+y j m = r*y k m := by
    have hh : (y i m+y j m)*y k l = (y i l+y j l)*y k m := by
      rw [← Pi.add_apply,← Pi.add_apply,← he,Pi.add_apply,Pi.add_apply]
      have := hpar l m
      simp only [add_mul]; nlinarith
    unfold r; field_simp; exact_mod_cast hh
  have pos : 0 < r := by
    by_contra! hl
    let d := 1/(2-r)
    have hd : 0 < d := div_pos one_pos (by linarith)
    let a m := (if m = i then d else 0)+(if m = j then d else 0)+(if m = k then -r*d else 0)
    apply hn i
    apply h 0 (available_zero _) a
    · intro m; unfold a; split_ifs <;> nlinarith
    · simp [a,sum_add_distrib]; linarith [show d*(2-r) = 1 from div_mul_cancel₀ _ (by linarith)]
    · intro m
      simp only [a,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,
        Pi.zero_apply,Int.cast_zero]
      linarith [congrArg (d * ·) (eq m)]
    unfold a; split_ifs <;> first | nlinarith | contradiction
  have less : r < 2 := by
    by_contra! hh
    let t m := (if m = i then 1/r else 0)+(if m = j then 1/r else 0)
    have hv := h _ (available_self y k) t (by intro m; unfold t; split_ifs <;> positivity)
      (by simp [t,sum_add_distrib]; field_simp; linarith) (fun m => by
        simp only [t,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
        field_simp; linarith [eq m])
    exact hne (hi ((hv i (by simp [t,hne,pos])).trans (hv j (by simp [t,Ne.symm hne,pos])).symm))
  have use (d : ℝ) (hd : 0 < d) (hl : d < 1) (x : XYZ) (z : I → ℤ)
      (hs : ∀ m, m ≠ i → m ≠ j → m ≠ k → z m = 0) (he' : eval y z = x) (hx : ∀ m, (x m:ℝ) = d*y k m) : False := by
    apply h.no_scale (hn k) _ hd hl hx
    let u m := (if m = i then d/r else 0)+(if m = j then d/r else 0)+(if m = k then d else 0)
    refine ⟨z,fun m => u m/2,he',?_,?_⟩
    · intro m
      refine ⟨by dsimp only [u]; split_ifs <;> positivity,fun h0 => ?_⟩
      dsimp only at h0
      apply hs m <;> intro e <;> apply (ne_of_gt (show 0 < u m/2 from ?_)) h0 <;>
        subst m <;> simp only [u,ite_true] <;> split_ifs <;> positivity
    intro m
    simp only [u,div_mul_eq_mul_div,← sum_div,add_mul,ite_mul,zero_mul,sum_add_distrib,
      sum_ite_eq',mem_univ,ite_true,hx]
    field_simp; linarith [eq m]
  rcases lt_trichotomy r 1 with hr|hr|hr
  · exact use r pos hr (y i + y j) (Pi.single i 1 + Pi.single j 1)
      (by intro m h1 h2 _; simp [h1,h2]) (by rw [map_add]; simp [eval,Pi.single_apply])
      (by intro m; simpa using eq m)
  · apply hz; funext m
    exact_mod_cast (show (y i m:ℝ)+y j m = y k m by rw [eq,hr,one_mul])
  exact use (r-1) (by linarith) (by linarith) (y i+y j-y k)
    (Pi.single i 1 + Pi.single j 1 - Pi.single k 1)
    (by intro m h1 h2 h3; simp [h1,h2,h3]) (by rw [map_sub,map_add]; simp [eval,Pi.single_apply])
    (by intro m; simp; linarith [eq m])

end UniformCount.Columns
