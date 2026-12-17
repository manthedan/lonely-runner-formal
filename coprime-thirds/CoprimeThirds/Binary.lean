module

public import CoprimeThirds.DescentEquality
public import CoprimeThirds.Profile

/-! Strict inequality at every child with an intermediate entry permits
a small increase of that entry, contradicting tightness of the parent. -/

@[expose] public section
namespace CoprimeThirds.Rank
open Finset Filter Topology
open scoped Pointwise

variable {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p] {Q : ℝ} {A : Finset (ZMod n)}

lemma binary (hp : p.Prime) (hQ : 2 ≤ Q) (hs : Sorted p Q) (f g h : ZMod p → ℝ)
    (hf : UnitRow f) (hg : UnitRow g) (hh : UnitRow h)
    (hv : ∀ x y, x ≠ 0 ∨ y ≠ 0 → L Q (f x) + L Q (g y) + L Q (h (x+y)) ≤ 1)
    (hst : ∀ x y, x ≠ 0 ∨ y ≠ 0 → 0 < f x → f x < 1 →
      L Q (f x) + L Q (g y) + L Q (h (x+y)) < 1)
    (ht : L Q (mean f) + L Q (mean g) + L Q (mean h) = 1)
    (a : ZMod p) : f a = 0 ∨ f a = 1 := by
  by_contra! hn
  have ha := (hf a).1.lt_of_ne hn.1.symm
  have hb := (hf a).2.lt_of_ne hn.2
  have ev : ∀ᶠ t : ℝ in 𝓝[>] (f a), ∀ y : ZMod p, a ≠ 0 ∨ y ≠ 0 →
      L Q t + L Q (g y) + L Q (h (a+y)) < 1 := by
    apply eventually_all.mpr
    intro y
    by_cases hy : a ≠ 0 ∨ y ≠ 0
    · have hc : Continuous (fun t : ℝ => L Q t + L Q (g y) + L Q (h (a+y))) := by
        unfold L
        fun_prop
      exact ((hc.continuousAt.continuousWithinAt).eventually
        (eventually_lt_nhds (hst a y hy ha hb))).mono fun _ he _ => he
    exact Eventually.of_forall fun _ h => (hy h).elim
  have eh : ∀ᶠ t : ℝ in 𝓝[>] (f a), f a < t := self_mem_nhdsWithin
  obtain ⟨t,hv',hat,ht1⟩ := (ev.and (eh.and
    ((eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds))).exists
  let F : ZMod p → ℝ := fun x => if x = a then t else f x
  have hu : UnitRow F := by
    intro x
    unfold F
    split
    · exact ⟨(ha.trans hat).le,ht1.le⟩
    · exact hf x
  have hj : ∀ x y, x ≠ 0 ∨ y ≠ 0 → L Q (F x) + L Q (g y) + L Q (h (x+y)) ≤ 1 := by
    intro x y hxy
    unfold F
    split
    next he => subst x; exact (hv' y hxy).le
    next => exact hv _ _ hxy
  have hh' := (unordered hp hQ hs F g h hu hg hh 0 0 hj).1
  have hlt : mean f < mean F := by
    refine div_lt_div_of_pos_right (sum_lt_sum ?_ ⟨a,mem_univ _,by simpa [F] using hat⟩)
      (by rw [ZMod.card]; exact_mod_cast hp.pos)
    intro x _
    by_cases hx : x = a
    · subst x; simpa [F] using hat.le
    · simp [F,hx]
  linarith only [hh',ht,strict hQ hlt]

lemma strict_child (hQ : 2 ≤ Q) (hd : m ∣ n)
    (hp : ∀ p ∈ n.primeFactors, p ∣ m)
    (hr : ∀ t : ℕ, 1 < t → t ∣ n/m → Q+1 ≤ 2*t)
    (hf : Free A) (i j : ZMod m) (hc : Nat.Coprime (i.val.gcd j.val) m)
    (hpos : 0 < density A hd i) (hlt : density A hd i < 1) :
    L Q (density A hd i) + L Q (density A hd j) + L Q (density A hd (i+j)) < 1 := by
  have hu (r : ZMod m) := (range_L hQ (density_unit A hd r)).2
  have hi' := (strict hQ hlt).trans_le ((range_L hQ (x := 1) ⟨zero_le_one,le_rfl⟩).2)
  have empty (r : ZMod m) (h : fiber A hd r = ∅) : L Q (density A hd r) ≤ -1 := by
    exact (min_le_left ..).trans (by simp [density,h])
  rcases (fiber A hd i).eq_empty_or_nonempty with hi|hi
  · simp [density,hi] at hpos
  rcases (fiber A hd j).eq_empty_or_nonempty with hj|hj
  · linarith only [hi',empty j hj,hu (i+j)]
  rcases (fiber A hd (i+j)).eq_empty_or_nonempty with hk|hk
  · linarith only [hi',hu j,empty _ hk]
  have hh := fiber_sum (Q := Q+1) (by linarith) hd i j hi hj hk
    (fiber_disjoint hd hp hf i j hc) hr
  refine lt_of_le_of_lt (add_le_add (add_le_add (min_le_right ..) (min_le_right ..))
    (min_le_right ..)) ?_
  rw [← add_div,← add_div,div_lt_iff₀ (by linarith : 0 < Q-1)]
  unfold density
  have hd' := divisor_pos hd
  field_simp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ Q+1 by linarith)
  linarith only [mul_le_mul_of_nonneg_left hh (show 0 ≤ Q by linarith),hd']

lemma binary_lifts (hd : m*p ∣ n) (hm : m ∣ n) (hc : Nat.Coprime m p)
    (hp : p.Prime) (hQ : 2 ≤ Q) (hs : Sorted p Q)
    (hall : ∀ r ∈ n.primeFactors, r ∣ m*p)
    (hr : ∀ t : ℕ, 1 < t → t ∣ n/(m*p) → Q+1 ≤ 2*t)
    (hf : Free A) (ht : Tight Q A hm) (i : ZMod m) (x : ZMod p) :
    liftRow A hd hc i x = 0 ∨ liftRow A hd hc i x = 1 := by
  obtain ⟨j,hij,he⟩ := ht i
  have hrow (a : ZMod m) : UnitRow (liftRow A hd hc a) :=
    fun _ => density_unit A hd _
  refine binary hp hQ hs _ _ _ (hrow i) (hrow j) (hrow (i+j)) ?_ ?_ ?_ x
  · intro a b hab
    have h := profile_valid hQ hd hall (fun t htt hd' => by linarith [hr t htt hd'])
      hf _ _ (lift_primitive hc hp hij hab)
    unfold liftRow
    rwa [← map_add] at h
  · intro a b hab hpos hlt
    have h := strict_child hQ hd hall hr hf _ _ (lift_primitive hc hp hij hab) hpos hlt
    unfold liftRow
    rwa [← map_add] at h
  · rwa [liftRow_mean A hd hc hm,liftRow_mean A hd hc hm,liftRow_mean A hd hc hm]

end CoprimeThirds.Rank
