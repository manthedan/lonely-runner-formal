module

public import Mathlib

/-! # The finite profile lemma, first part

We work with unnormalized sums to avoid division by the order. The primitive
pair test is the Bézout condition in the residue ring, also valid at order one.
-/

@[expose] public section

namespace EvenCubes

variable {g : ℕ} [NeZero g]

/-- Equation (1) is required on all occupied rows, even those with value zero. -/
structure Profile (S : Finset (ZMod g)) (f : ZMod g → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ f i
  le_one : ∀ i, f i ≤ 1
  symm : ∀ i, f (-i) = f i
  support : ∀ i, 0 < f i → i ∈ S
  triple : ∀ i ∈ S, ∀ j ∈ S, i + j ∈ S → IsCoprime i j → f i + f j + f (i + j) ≤ 1

/-- Excess of a pair of entries over one. -/
noncomputable def defect (f : ZMod g → ℝ) (u i : ZMod g) : ℝ :=
  max (f i + f (i + u) - 1) 0

/-- The set D from Lemma 1. -/
noncomputable def shifts (f : ZMod g → ℝ) (κ : ℝ) : Finset (ZMod g) := by
  classical
  exact Finset.univ.filter fun u => IsUnit u ∧ ∑ i, defect f u i ≤ κ * g

variable {S : Finset (ZMod g)} {f : ZMod g → ℝ} {κ : ℝ} {u a b : ZMod g}

@[simp]
theorem mem_shifts : u ∈ shifts f κ ↔ IsUnit u ∧ ∑ i, defect f u i ≤ κ * g := by
  classical
  simp [shifts]

theorem shifts_neg (hu : u ∈ shifts f κ) : -u ∈ shifts f κ := by
  obtain ⟨hunit, hsum⟩ := mem_shifts.mp hu
  refine mem_shifts.mpr ⟨hunit.neg, ?_⟩
  calc
    ∑ i, defect f (-u) i = ∑ i, defect f u (i + -u) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [defect, add_comm (f i)]
    _ = ∑ i, defect f u i := Equiv.sum_comp (Equiv.addRight (-u)) (defect f u)
    _ ≤ _ := hsum

omit [NeZero g] in
private theorem unit_pair (i : ZMod g) (hu : IsUnit u) : IsCoprime i u := by
  obtain ⟨v, hv⟩ := hu.exists_right_inv
  exact ⟨0, v, by simp [mul_comm v, hv]⟩

theorem Profile.mem_shifts (P : Profile S f) (hκ : 0 ≤ κ) (hu : u ∈ S) (h : IsUnit u) :
    u ∈ shifts f κ := by
  refine EvenCubes.mem_shifts.mpr ⟨h, le_trans ?_ (mul_nonneg hκ (Nat.cast_nonneg _))⟩
  apply Finset.sum_nonpos
  intro i _
  refine max_le ?_ le_rfl
  by_cases hi : 0 < f i
  · by_cases hiu : 0 < f (i + u)
    · linarith [P.triple i (P.support _ hi) u hu (P.support _ hiu) (unit_pair i h), P.nonneg u]
    · linarith [P.le_one i]
  · linarith [P.le_one (i + u)]

/-- The difference condition also applies to units for a subset of the primes. -/
def Admissible (S : Finset (ZMod g)) (f : ZMod g → ℝ) (u : ZMod g) : Prop :=
  ∀ i ∈ S, i + u ∈ S → i + (i + u) ∈ S →
    f i + f (i + u) + f (i + (i + u)) ≤ 1

omit [NeZero g] in
theorem Profile.admissible (P : Profile S f) (hu : IsUnit u) : Admissible S f u := by
  intro i hi hiu h
  apply P.triple i hi _ hiu h
  simpa [add_comm u i] using (unit_pair i hu).add_mul_left_right 1

omit [NeZero g] in
private theorem Profile.pair_bound (P : Profile S f) (i : ZMod g)
    (hi : i ∈ S) (hiu : i + u ∈ S) (hu : Admissible S f u) :
    f i + f (i + u) + f (i + (i + u)) ≤ 1 + defect f u i := by
  by_cases h : i + (i + u) ∈ S
  · exact (hu i hi hiu h).trans (le_add_of_nonneg_right (le_max_right _ _))
  · have hzero := le_of_not_gt (mt (P.support _) h)
    unfold defect
    linarith [le_max_left (f i + f (i + u) - 1) 0]

private def reflectAt (a b i : ZMod g) : ZMod g := -(2 * i + 2 * a + b)

private theorem reflectAt_bijective (hg : Odd g) (a b : ZMod g) :
    Function.Bijective (reflectAt a b) := by
  have hu : IsUnit (2 : ZMod g) := by
    simpa using (ZMod.isUnit_iff_coprime 2 g).mpr (Nat.coprime_two_left.mpr hg)
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  exact hu.mul_left_cancel (add_right_cancel (add_right_cancel (neg_injective hij)))

private noncomputable def excess (f : ZMod g → ℝ) (a b i : ZMod g) : ℝ :=
  f i + f (i + a) + f (i + (a + b)) - 1

private noncomputable def cost (f : ZMod g → ℝ) (a b i : ZMod g) : ℝ :=
  defect f a i + defect f b (i + a) + defect f (a + b) i

omit [NeZero g] in
private theorem Profile.reflected (P : Profile S f) (a b i : ZMod g) :
    excess f a b (reflectAt a b i) =
      f ((i + a) + (i + a + b)) + f (i + (i + (a + b))) + f (i + (i + a)) - 1 := by
  unfold excess
  rw [show reflectAt a b i + (a + b) = -(i + (i + a)) by unfold reflectAt; ring,
    show reflectAt a b i + a = -(i + (i + (a + b))) by unfold reflectAt; ring,
    show reflectAt a b i = -((i + a) + (i + a + b)) by unfold reflectAt; ring,
    P.symm, P.symm, P.symm]

omit [NeZero g] in
/-- In the positive case, add the three bounds from pairs of inputs. -/
private theorem Profile.all_positive (P : Profile S f) (ha : Admissible S f a) (hb : Admissible S f b)
    (hab : Admissible S f (a + b)) (i : ZMod g) (hi : 0 < f i) (hj : 0 < f (i + a))
    (hk : 0 < f (i + (a + b))) :
    2 * excess f a b i + excess f a b (reflectAt a b i) ≤ cost f a b i := by
  have si := P.support _ hi
  have sj := P.support _ hj
  have sk := P.support _ hk
  have sk' : i + a + b ∈ S := by rwa [add_assoc]
  have h₁ := P.pair_bound i si sj ha
  have h₂ := P.pair_bound i si sk hab
  have h₃ := P.pair_bound (i + a) sj sk' hb
  rw [P.reflected]
  unfold excess cost
  rw [add_assoc i a b] at h₃ ⊢
  linarith

omit [NeZero g] in
/-- The negative part of the excess can be moved to the reflected index.
Its coefficient can be enlarged to one because it is nonnegative. -/
private theorem Profile.local_bound (P : Profile S f) (ha : Admissible S f a) (hb : Admissible S f b)
    (hab : Admissible S f (a + b)) (i : ZMod g) :
    excess f a b i + max (-excess f a b i) 0 ≤
      cost f a b i + max (-excess f a b (reflectAt a b i)) 0 := by
  have h₁ : 0 ≤ defect f a i := le_max_right _ _
  have h₂ : 0 ≤ defect f b (i + a) := le_max_right _ _
  have h₃ : 0 ≤ defect f (a + b) i := le_max_right _ _
  have hcost : 0 ≤ cost f a b i := add_nonneg (add_nonneg h₁ h₂) h₃
  have hn := le_max_right (-excess f a b (reflectAt a b i)) 0
  rcases le_total (excess f a b i) 0 with h|h
  · rw [max_eq_left (neg_nonneg.mpr h), add_neg_cancel]
    exact add_nonneg hcost hn
  rw [max_eq_right (neg_nonpos.mpr h), add_zero]
  suffices excess f a b i ≤ cost f a b i ∨
      2 * excess f a b i + excess f a b (reflectAt a b i) ≤ cost f a b i by
    rcases this with e|e
    · exact e.trans (le_add_of_nonneg_right hn)
    · linarith [le_max_left (-excess f a b (reflectAt a b i)) 0]
  by_cases hi : 0 < f i
  · by_cases hj : 0 < f (i + a)
    · by_cases hk : 0 < f (i + (a + b))
      · exact Or.inr (P.all_positive ha hb hab i hi hj hk)
      · left
        have h₄ : f i + f (i + a) - 1 ≤ defect f a i := le_max_left _ _
        unfold cost excess
        linarith
    · left
      have h₄ : f i + f (i + (a + b)) - 1 ≤ defect f (a + b) i := le_max_left _ _
      unfold cost excess
      linarith
  · left
    have h₄ : f (i + a) + f (i + a + b) - 1 ≤ defect f b (i + a) := le_max_left _ _
    rw [add_assoc i a b] at h₄
    unfold cost excess
    linarith

private theorem Profile.sum_bound (P : Profile S f) (hg : Odd g)
    (ha : Admissible S f a) (hb : Admissible S f b) (hab : Admissible S f (a + b)) :
    ∑ i, excess f a b i ≤ ∑ i, cost f a b i := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => P.local_bound ha hb hab i
  have hp : (∑ i, max (-excess f a b (reflectAt a b i)) 0) =
      ∑ i, max (-excess f a b i) 0 :=
    Fintype.sum_bijective _ (reflectAt_bijective hg a b) _ _ fun _ => rfl
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hp] at h
  exact le_of_add_le_add_right h

theorem Profile.excludes (P : Profile S f) (hg : Odd g)
    (hmean : (1 / 3 + κ) * (g : ℝ) < ∑ i, f i)
    (ua : Admissible S f a) (ub : Admissible S f b) (uab : Admissible S f (a+b))
    (da : ∑ i, defect f a i ≤ κ * g) (db : ∑ i, defect f b i ≤ κ * g)
    (dab : ∑ i, defect f (a+b) i ≤ κ * g) : False := by
  have h := P.sum_bound hg ua ub uab
  have hs (F : ZMod g → ℝ) (c : ZMod g) : (∑ i, F (i + c)) = ∑ i, F i :=
    Equiv.sum_comp (Equiv.addRight c) F
  simp only [excess, cost, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs f a,
    hs f (a + b), hs (defect f b) a, Finset.sum_const, Finset.card_univ,
    ZMod.card, nsmul_eq_mul, mul_one] at h
  linarith

/-- Lemma 1, sum-freeness of D. No lower bound on the odd order is needed. -/
theorem Profile.shifts_sum_free (P : Profile S f) (hg : Odd g)
    (hmean : (1 / 3 + κ) * (g : ℝ) < ∑ i, f i)
    (ha : a ∈ shifts f κ) (hb : b ∈ shifts f κ) : a + b ∉ shifts f κ := by
  intro hab
  obtain ⟨ua, da⟩ := EvenCubes.mem_shifts.mp ha
  obtain ⟨ub, db⟩ := EvenCubes.mem_shifts.mp hb
  obtain ⟨uab, dab⟩ := EvenCubes.mem_shifts.mp hab
  exact P.excludes hg hmean (P.admissible ua) (P.admissible ub) (P.admissible uab) da db dab

end EvenCubes
