module

public import Paper1WeightedSigns.Decay
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp

/-!
# Pattern polynomials and the binomial tail bound (Lemma 3.6)

`patternPoly N h a` is the polynomial `Θ_{h,a}` of (3.9). The manuscript takes `N = 1024 h`. Here
`N = 1024 H` with any `H ≥ max(h, 1)`, and the error is `2^{-25H}`; this makes one lemma cover the
groups that the manuscript treats separately as "small".
-/

@[expose] public section
noncomputable section

namespace Paper1Signs

open Real MeasureTheory Filter Topology Polynomial
open scoped BigOperators Polynomial

/-! ### Definition and recursion -/

/-- `(N + x)_p (N - x)_q / (2N)_{p+q}` with falling factorials. -/
def fallPair (N p q : ℕ) : ℝ[X] :=
  C ((2 * N).descFactorial (p + q) : ℝ)⁻¹ *
    ((descPochhammer ℝ p).comp (C (N : ℝ) + X) * (descPochhammer ℝ q).comp (C (N : ℝ) - X))

/-- The pattern polynomial `Θ_{h,a}(x) = 2^h (N + x)_a (N - x)_{h-a} / (2N)_h` of (3.9). -/
def patternPoly (N h a : ℕ) : ℝ[X] := C (2 ^ h) * fallPair N a (h - a)

theorem eval_fallPair (N p q : ℕ) (x : ℝ) : (fallPair N p q).eval x =
    (∏ i ∈ Finset.range p, (N + x - i)) * (∏ i ∈ Finset.range q, (N - x - i)) /
      ((2 * N).descFactorial (p + q) : ℝ) := by
  rw [fallPair]
  simp only [eval_mul, eval_C, eval_comp, eval_add, eval_sub, eval_X,
    descPochhammer_eval_eq_prod_range]
  ring

/-- The definition of `Θ_{h,a}` written out. -/
theorem eval_patternPoly {N h a : ℕ} (ha : a ≤ h) (x : ℝ) : (patternPoly N h a).eval x =
    2 ^ h * (∏ i ∈ Finset.range a, (N + x - i)) * (∏ i ∈ Finset.range (h - a), (N - x - i)) /
      ((2 * N).descFactorial h : ℝ) := by
  rw [patternPoly, eval_mul, eval_C, eval_fallPair, Nat.add_sub_cancel' ha]
  ring

theorem natDegree_fallPair_le (N p q : ℕ) : (fallPair N p q).natDegree ≤ p + q := by
  refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (add_le_add ?_ ?_))
  · refine natDegree_comp_le.trans ?_
    rw [descPochhammer_natDegree, add_comm, natDegree_X_add_C, mul_one]
  · refine natDegree_comp_le.trans ?_
    rw [descPochhammer_natDegree]
    refine (Nat.mul_le_mul_left q (?_ : _ ≤ 1)).trans_eq (mul_one _)
    exact (natDegree_sub_le _ _).trans (by simp)

theorem natDegree_patternPoly_le {N h a : ℕ} (ha : a ≤ h) : (patternPoly N h a).natDegree ≤ h :=
  (natDegree_C_mul_le _ _).trans ((natDegree_fallPair_le _ _ _).trans_eq (Nat.add_sub_cancel' ha))

/-- Summing out one sign: conditioning on one more sign and averaging changes nothing. -/
theorem fallPair_add {N p q : ℕ} (h : p + q < 2 * N) :
    fallPair N p (q + 1) + fallPair N (p + 1) q = fallPair N p q := by
  refine Polynomial.funext fun x => ?_
  rw [eval_add, eval_fallPair, eval_fallPair, eval_fallPair, Finset.prod_range_succ,
    Finset.prod_range_succ, show p + (q + 1) = p + q + 1 by ring,
    show p + 1 + q = p + q + 1 by ring, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub h.le]
  have h1 : ((2 * N : ℕ) : ℝ) - (p + q : ℕ) ≠ 0 := by
    rw [sub_ne_zero]; exact_mod_cast h.ne'
  have h2 : ((2 * N).descFactorial (p + q) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr h.le).ne'
  push_cast at h1 ⊢
  rw [mul_comm (2 * (N : ℝ) - (p + q)) _]
  generalize ((2 * N).descFactorial (p + q) : ℝ) = d at h2
  generalize ∏ i ∈ Finset.range p, ((N : ℝ) + x - i) = A
  generalize ∏ i ∈ Finset.range q, ((N : ℝ) - x - i) = B
  rw [← add_div, div_eq_div_iff (mul_ne_zero h2 h1) h2]
  ring

/-! ### The degree of a character average -/

/-- For a character `χ_I` the average of `χ_I Θ` over the signs in `s ⊇ I` has degree at most `|I|`.
The sign configuration is encoded by the set `t` of the `+1` entries. -/
theorem natDegree_sum_char_le {ι : Type*} [DecidableEq ι] (N : ℕ) (s : Finset ι) :
    ∀ (I : Finset ι) (p q : ℕ), I ⊆ s → p + q + s.card ≤ 2 * N →
      (∑ t ∈ s.powerset, C (∏ i ∈ I, if i ∈ t then (1 : ℝ) else -1) *
        fallPair N (p + t.card) (q + (s \ t).card)).natDegree ≤ p + q + I.card := by
  induction s using Finset.induction_on with
  | empty =>
    intro I p q hI _
    obtain rfl := Finset.subset_empty.mp hI
    simpa using natDegree_fallPair_le N p q
  | insert a s ha ih =>
    intro I p q hI hN
    rw [Finset.card_insert_of_notMem ha] at hN
    have hc1 {t : Finset ι} (ht : t ∈ s.powerset) : (insert a s \ t).card = (s \ t).card + 1 := by
      have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
      rw [Finset.insert_sdiff_of_notMem _ hat, Finset.card_insert_of_notMem]
      exact fun h => ha (Finset.mem_sdiff.mp h).1
    have hc2 {t : Finset ι} (ht : t ∈ s.powerset) : (insert a t).card = t.card + 1 :=
      Finset.card_insert_of_notMem fun h => ha (Finset.mem_powerset.mp ht h)
    have hc3 {t : Finset ι} (_ : t ∈ s.powerset) : insert a s \ insert a t = s \ t := by
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
      constructor
      · rintro ⟨h1 | h1, h2, h3⟩
        · exact absurd h1 h2
        · exact ⟨h1, h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, fun h => ha (h ▸ h1), h2⟩
    rw [Finset.sum_powerset_insert ha]
    by_cases haI : a ∈ I
    · -- the sign `a` occurs in the character
      set J := I.erase a with hJ
      have hJs : J ⊆ s := fun i hi => by
        have h1 := Finset.mem_erase.mp hi
        exact (Finset.mem_insert.mp (hI h1.2)).resolve_left h1.1
      have hcard : I.card = J.card + 1 := (Finset.card_erase_add_one haI).symm
      have hx1 {t : Finset ι} (ht : t ∈ s.powerset) :
          (∏ i ∈ I, if i ∈ t then (1 : ℝ) else -1) = -∏ i ∈ J, if i ∈ t then (1 : ℝ) else -1 := by
        have hat : a ∉ t := fun h => ha (Finset.mem_powerset.mp ht h)
        rw [← Finset.mul_prod_erase _ _ haI, ite_eq_right hat, neg_one_mul]
      have hx2 {t : Finset ι} (_ : t ∈ s.powerset) :
          (∏ i ∈ I, if i ∈ insert a t then (1 : ℝ) else -1) =
            ∏ i ∈ J, if i ∈ t then (1 : ℝ) else -1 := by
        rw [← Finset.mul_prod_erase _ _ haI, ite_eq_left (Finset.mem_insert_self a t), one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have : i ≠ a := Finset.ne_of_mem_erase hi
        simp [this]
      have e1 := ih J p (q + 1) hJs (by omega)
      have e2 := ih J (p + 1) q hJs (by omega)
      have h1 : ∑ t ∈ s.powerset, C (∏ i ∈ I, if i ∈ t then (1 : ℝ) else -1) *
          fallPair N (p + t.card) (q + (insert a s \ t).card) =
          -∑ t ∈ s.powerset, C (∏ i ∈ J, if i ∈ t then (1 : ℝ) else -1) *
          fallPair N (p + t.card) (q + 1 + (s \ t).card) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hc1 ht, hx1 ht, C_neg, neg_mul, add_assoc q, add_comm 1]
      have h2 : ∑ t ∈ s.powerset, C (∏ i ∈ I, if i ∈ insert a t then (1 : ℝ) else -1) *
          fallPair N (p + (insert a t).card) (q + (insert a s \ insert a t).card) =
          ∑ t ∈ s.powerset, C (∏ i ∈ J, if i ∈ t then (1 : ℝ) else -1) *
          fallPair N (p + 1 + t.card) (q + (s \ t).card) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hc2 ht, hc3 ht, hx2 ht, add_assoc p, add_comm 1]
      rw [h1, h2]
      refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · rw [natDegree_neg]; omega
      · omega
    · -- the sign `a` is averaged out
      have hIs : I ⊆ s := fun i hi =>
        (Finset.mem_insert.mp (hI hi)).resolve_left fun h => haI (h ▸ hi)
      have e := ih I p q hIs (by omega)
      rw [← Finset.sum_add_distrib]
      refine le_of_eq_of_le (congrArg natDegree (Finset.sum_congr rfl fun t ht => ?_)) e
      have hx : (∏ i ∈ I, if i ∈ insert a t then (1 : ℝ) else -1) =
          ∏ i ∈ I, if i ∈ t then (1 : ℝ) else -1 := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have : i ≠ a := fun h => haI (h ▸ hi)
        simp [this]
      have hcard : t.card + (s \ t).card = s.card := by
        rw [add_comm]; exact Finset.card_sdiff_add_card_eq_card (Finset.mem_powerset.mp ht)
      rw [hc1 ht, hc2 ht, hc3 ht, hx, ← mul_add, ← add_assoc, ← add_assoc,
        fallPair_add (by omega)]

/-! ### Signs and sets of signs -/

/-- A sign vector corresponds to the set of its `+1` entries. -/
def signEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset ι ≃ (ι → ℤˣ) where
  toFun s i := if i ∈ s then 1 else -1
  invFun σ := Finset.univ.filter fun i => σ i = 1
  left_inv s := by ext i; by_cases h : i ∈ s <;> simp [h]
  right_inv σ := by
    ext i
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]

/-- The number of `+1` entries of a sign vector. -/
def plus {ι : Type*} [Fintype ι] (σ : ι → ℤˣ) : ℕ := (Finset.univ.filter fun i => σ i = 1).card

variable {ι : Type*} [Fintype ι]

theorem plus_le (σ : ι → ℤˣ) : plus σ ≤ Fintype.card ι := Finset.card_le_univ _

theorem sum_sgn_eq (σ : ι → ℤˣ) : ∑ i, sgn i σ = 2 * plus σ - Fintype.card ι := by
  have h (i : ι) : sgn i σ = 2 * (if σ i = 1 then (1 : ℝ) else 0) - 1 := by
    rw [sgn]
    rcases Int.units_eq_one_or (σ i) with h | h <;> simp [h]
    norm_num
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, plus,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

variable [DecidableEq ι]

theorem plus_signEquiv (s : Finset ι) : plus (signEquiv ι s) = s.card := by
  have : (Finset.univ.filter fun i => signEquiv ι s i = 1) = s := (signEquiv ι).left_inv s
  rw [plus, this]

theorem sgn_signEquiv (s : Finset ι) (i : ι) :
    sgn i (signEquiv ι s) = if i ∈ s then (1 : ℝ) else -1 := by
  change (((if i ∈ s then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) : ℝ) = _
  split_ifs <;> simp

/-- The conditional expectation of `χ_I`, as a polynomial in the half-sum, has degree at most
`|I|`. -/
theorem natDegree_charPattern_le (N : ℕ) (hN : Fintype.card ι ≤ 2 * N) (I : Finset ι) :
    (∑ σ : ι → ℤˣ, C (chi I σ) * patternPoly N (Fintype.card ι) (plus σ)).natDegree ≤ I.card := by
  have h := natDegree_sum_char_le N Finset.univ I 0 0 (Finset.subset_univ _) (by simpa using hN)
  simp only [zero_add, Finset.powerset_univ] at h
  rw [← Equiv.sum_comp (signEquiv ι)]
  simp only [plus_signEquiv, patternPoly, chi, sgn_signEquiv]
  simp only [mul_left_comm (C (∏ i ∈ I, _)) (C _)]
  rw [← Finset.mul_sum]
  refine (natDegree_C_mul_le _ _).trans ?_
  refine le_of_eq_of_le (congrArg natDegree (Finset.sum_congr rfl fun t _ => ?_)) h
  rw [← Finset.card_univ, ← Finset.card_sdiff_of_subset (Finset.subset_univ t)]


/-! ### Lemma 3.6 (i): sampling without replacement -/

theorem choose_mul_descFactorial (M p q m : ℕ) :
    (M + p + q).choose (m + p) * ((m + p).descFactorial p *
      (M + p + q - (m + p)).descFactorial q) = (M + p + q).descFactorial (p + q) * M.choose m := by
  rcases lt_or_ge M m with h | h
  · rw [Nat.choose_eq_zero_of_lt h, mul_zero]
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (show M + p + q - (m + p) < q by omega), mul_zero,
        mul_zero]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    have e1 := Nat.add_choose_mul_factorial_mul_factorial (m + p) (r + q)
    rw [← Nat.choose_symm_add] at e1
    have e2 := Nat.factorial_mul_descFactorial (Nat.le_add_left p m)
    have e3 := Nat.factorial_mul_descFactorial (Nat.le_add_left q r)
    have e4 := Nat.factorial_mul_descFactorial (show p + q ≤ m + r + p + q by omega)
    have e5 := Nat.add_choose_mul_factorial_mul_factorial m r
    rw [← Nat.choose_symm_add] at e5
    rw [Nat.add_sub_cancel] at e2 e3
    rw [show m + r + p + q - (p + q) = m + r by omega] at e4
    rw [show m + p + (r + q) = m + r + p + q by omega] at e1
    rw [show m + r + p + q - (m + p) = r + q by omega]
    have hpos : 0 < m.factorial * r.factorial :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    refine Nat.eq_of_mul_eq_mul_right hpos ?_
    calc _ = (m + r + p + q).choose (m + p) * (m.factorial * (m + p).descFactorial p) *
          (r.factorial * (r + q).descFactorial q) := by ring
      _ = (m + r).factorial * (m + r + p + q).descFactorial (p + q) := by rw [e2, e3, e1, e4]
      _ = _ := by rw [← e5]; ring

theorem eval_fallPair_nat (N p q k : ℕ) (hk : k ≤ 2 * N) :
    (fallPair N p q).eval ((k : ℝ) - N) =
      (k.descFactorial p * (2 * N - k).descFactorial q : ℕ) / ((2 * N).descFactorial (p + q) : ℝ) := by
  rw [eval_fallPair, ← descPochhammer_eval_eq_prod_range, ← descPochhammer_eval_eq_prod_range,
    show (N : ℝ) + (k - N) = k by ring,
    show (N : ℝ) - (k - N) = ((2 * N - k : ℕ) : ℝ) by rw [Nat.cast_sub hk]; push_cast; ring,
    descPochhammer_eval_eq_descFactorial, descPochhammer_eval_eq_descFactorial, Nat.cast_mul]

omit [Fintype ι] in
/-- The number of sets `T` of size `m` in `U` with prescribed trace `A` on `I`. -/
theorem card_trace (U I A : Finset ι) (hI : I ⊆ U) (hA : A ⊆ I) (m : ℕ) :
    ((U.powersetCard (m + A.card)).filter fun T => T ∩ I = A).card =
      (U.card - I.card).choose m := by
  rw [← Finset.card_sdiff_of_subset hI, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun T => T \ I) (fun W => A ∪ W) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hT
    obtain ⟨⟨h1, h2⟩, h3⟩ := hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.sdiff_subset_sdiff h1 le_rfl, ?_⟩
    have := Finset.card_sdiff_add_card_inter T I
    rw [h3] at this
    omega
  · intro W hW
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hW
    have hd : Disjoint A W := Finset.disjoint_left.mpr fun i hi hw =>
      (Finset.mem_sdiff.mp (hW.1 hw)).2 (hA hi)
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq]
    refine ⟨⟨Finset.union_subset (hA.trans hI) (hW.1.trans Finset.sdiff_subset), ?_⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, hW.2, add_comm]
    · ext i
      simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨h1, h2⟩ => h1.resolve_right fun h => (Finset.mem_sdiff.mp (hW.1 h)).2 h2,
        fun h => ⟨Or.inl h, hA h⟩⟩
  · intro T hT
    simp only [Finset.coe_filter, Finset.mem_powersetCard, Set.mem_ofPred_eq] at hT
    simp only
    rw [← hT.2, Finset.union_comm, Finset.sdiff_union_inter]
  · intro W hW
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hW
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left fun h => h2 (hA h),
      fun h => ⟨Or.inr h, (Finset.mem_sdiff.mp (hW.1 h)).2⟩⟩

/-- **Lemma 3.6 (i).** Let `σ` be uniform on the sign vectors indexed by a set `ι` of `2N` elements.
Given that the half-sum of `σ` is the integer `x`, the probability that `σ` agrees with a fixed
pattern `s` on a set `I` of `h` coordinates is `2^{-h} Θ_{h,a}(x)`, with `a` the number of `+1` in
the pattern. It is stated as an identity between numbers of sign vectors. -/
theorem pattern_conditional {N : ℕ} (hN : Fintype.card ι = 2 * N) (I : Finset ι) (s : ι → ℤˣ)
    {x : ℤ} (hx : |x| ≤ N) :
    ((Finset.univ.filter fun σ : ι → ℤˣ =>
        (∀ i ∈ I, σ i = s i) ∧ (∑ i, sgn i σ) / 2 = x).card : ℝ) =
      (1 / 2) ^ I.card * (patternPoly N I.card (I.filter fun i => s i = 1).card).eval (x : ℝ) *
        (Finset.univ.filter fun σ : ι → ℤˣ => (∑ i, sgn i σ) / 2 = x).card := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = x + N :=
    ⟨(x + N).toNat, Int.toNat_of_nonneg (by linarith [(abs_le.mp hx).1])⟩
  have hk2 : k ≤ 2 * N := by have := (abs_le.mp hx).2; omega
  have hxk : (x : ℝ) = (k : ℝ) - N := by
    have : (k : ℝ) = x + N := by exact_mod_cast congrArg (Int.cast (R := ℝ)) hk
    linarith
  set A := I.filter fun i => s i = 1 with hA
  have hAI : A ⊆ I := Finset.filter_subset _ _
  have hsum (T : Finset ι) : (∑ i, sgn i (signEquiv ι T)) / 2 = (x : ℝ) ↔ T.card = k := by
    rw [sum_sgn_eq, plus_signEquiv, hN, hxk]
    push_cast
    constructor
    · intro h
      have : (T.card : ℝ) = k := by linarith
      exact_mod_cast this
    · intro h; rw [h]; ring
  have hpat (T : Finset ι) : (∀ i ∈ I, signEquiv ι T i = s i) ↔ T ∩ I = A := by
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have hval (i : ι) : signEquiv ι T i = if i ∈ T then 1 else -1 := rfl
    constructor
    · intro h
      ext i
      simp only [Finset.mem_inter, hA, Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by rw [← h i h2, hval, ite_eq_left h1]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨by_contra fun h3 => ?_, h1⟩
        have := h i h1
        rw [hval, ite_eq_right h3, h2] at this
        exact hne this
    · intro h i hi
      have h1 : i ∈ T ↔ s i = 1 := by
        have : i ∈ T ∩ I ↔ i ∈ A := by rw [h]
        simpa [hA, hi] using this
      rw [hval]
      split_ifs with h2
      · exact (h1.mp h2).symm
      · exact ((Int.units_eq_one_or (s i)).resolve_left fun h3 => h2 (h1.mpr h3)).symm
  have hL : (Finset.univ.filter fun σ : ι → ℤˣ =>
        (∀ i ∈ I, σ i = s i) ∧ (∑ i, sgn i σ) / 2 = x).card =
      ((Finset.univ.powersetCard k).filter fun T => T ∩ I = A).card := by
    refine (Finset.card_equiv (signEquiv ι) fun T => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_univ, hsum, hpat]
    exact and_comm
  have hR : (Finset.univ.filter fun σ : ι → ℤˣ => (∑ i, sgn i σ) / 2 = x).card =
      (2 * N).choose k := by
    rw [← hN, ← Finset.card_univ, ← Finset.card_powersetCard]
    refine (Finset.card_equiv (signEquiv ι) fun T => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_univ, hsum]
  have hAc : A.card ≤ I.card := Finset.card_le_card hAI
  have hIc : I.card ≤ 2 * N := hN ▸ Finset.card_le_univ I
  rw [hL, hR, patternPoly, eval_mul, eval_C, hxk, eval_fallPair_nat _ _ _ _ hk2,
    Nat.add_sub_cancel' hAc]
  have h2 : ((1 : ℝ) / 2) ^ I.card * 2 ^ I.card = 1 := by rw [← mul_pow]; norm_num
  have hd : ((2 * N).descFactorial I.card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hIc).ne'
  rw [← mul_assoc, h2, one_mul, div_mul_eq_mul_div, eq_div_iff hd]
  norm_cast
  rcases lt_or_ge k A.card with h | h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h, zero_mul, zero_mul, Finset.card_eq_zero.mpr,
      zero_mul]
    refine Finset.filter_eq_empty_iff.mpr fun T hT hTI => ?_
    have h1 := (Finset.mem_powersetCard.mp hT).2
    have h2 := Finset.card_le_card (Finset.inter_subset_left (s₁ := T) (s₂ := I))
    rw [hTI] at h2
    omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    rw [card_trace _ _ _ (Finset.subset_univ I) hAI, Finset.card_univ, hN]
    have e := choose_mul_descFactorial (2 * N - I.card) A.card (I.card - A.card) m
    rw [show 2 * N - I.card + A.card + (I.card - A.card) = 2 * N by omega,
      Nat.add_sub_cancel' hAc] at e
    rw [mul_comm _ (Nat.choose _ _), e, mul_comm]

/-! ### Lemma 3.6 (ii): positivity -/

theorem fallPair_pos {N p q : ℕ} (hp : 2 * p ≤ N) (hq : 2 * q ≤ N) (hN : 0 < N) {x : ℝ}
    (hx : |x| ≤ N / 2) : 0 < (fallPair N p q).eval x := by
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  rw [eval_fallPair]
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hf {r i : ℕ} (hr : 2 * r ≤ N) (hi : i ∈ Finset.range r) : (i : ℝ) < N / 2 := by
    have : 2 * i < N := by have := Finset.mem_range.mp hi; omega
    have : (2 : ℝ) * i < N := by exact_mod_cast this
    linarith
  refine div_pos (mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_)) ?_
  · linarith [hf hp hi]
  · linarith [hf hq hi]
  · exact_mod_cast Nat.descFactorial_pos.mpr (by omega)

/-- **Lemma 3.6 (ii).** `Θ_{h,a} > 0` on `[-N/2, N/2]`. -/
theorem patternPoly_pos {H h a : ℕ} (hH : 1 ≤ H) (hh : h ≤ H) (ha : a ≤ h) {x : ℝ}
    (hx : |x| ≤ ((1024 * H : ℕ) : ℝ) / 2) : 0 < (patternPoly (1024 * H) h a).eval x := by
  rw [patternPoly, eval_mul, eval_C]
  exact mul_pos (by positivity) (fallPair_pos (by omega) (by omega) (by omega) hx)

/-! ### Lemma 3.6 (iii): the tail -/

theorem abs_patternPoly_le {H h a : ℕ} (hH : 1 ≤ H) (hh : h ≤ H) (ha : a ≤ h) {x : ℝ}
    (hx : 512 * (H : ℝ) ≤ |x|) :
    |(patternPoly (1024 * H) h a).eval x| ≤ (|x| / (256 * H)) ^ H := by
  have hH0 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set v : ℝ := |x| / (256 * H) with hv
  have hxv : |x| = 256 * H * v := by rw [hv]; field_simp
  have hv2 : 2 ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; linarith
  have hHv : (H : ℝ) * 2 ≤ H * v := mul_le_mul_of_nonneg_left hv2 (by linarith)
  have hfac {i r : ℕ} (hr : r ≤ h) (hi : i ∈ Finset.range r) {y : ℝ} (hy : |y| = |x|) :
      |((1024 * H : ℕ) : ℝ) + y - i| ≤ 769 * H * v := by
    have hi' : (i : ℝ) ≤ H := by
      exact_mod_cast (Finset.mem_range.mp hi).le.trans (hr.trans hh)
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    push_cast
    rw [abs_le]
    have := abs_le.mp (hy.trans hxv).le
    constructor <;> nlinarith [this.1, this.2]
  have hden : (2047 * (H : ℝ)) ^ h ≤ ((2 * (1024 * H)).descFactorial h : ℝ) := by
    have h1 := Nat.pow_sub_le_descFactorial (2 * (1024 * H)) h
    have h2 : (2047 * H) ^ h ≤ (2 * (1024 * H) + 1 - h) ^ h := Nat.pow_le_pow_left (by omega) h
    exact_mod_cast h2.trans h1
  have hden0 : 0 < (2047 * (H : ℝ)) ^ h := by positivity
  have hP1 : |∏ i ∈ Finset.range a, (((1024 * H : ℕ) : ℝ) + x - i)| ≤ (769 * H * v) ^ a := by
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _i ∈ Finset.range a, 769 * (H : ℝ) * v :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => hfac ha hi rfl
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have hP2 : |∏ i ∈ Finset.range (h - a), (((1024 * H : ℕ) : ℝ) - x - i)| ≤
      (769 * H * v) ^ (h - a) := by
    rw [Finset.abs_prod]
    calc _ ≤ ∏ _i ∈ Finset.range (h - a), 769 * (H : ℝ) * v :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => by
            rw [sub_eq_add_neg _ x]; exact hfac (Nat.sub_le h a) hi (abs_neg x)
      _ = _ := by rw [Finset.prod_const, Finset.card_range]
  have h0 : 0 ≤ 769 * (H : ℝ) * v := by positivity
  rw [eval_patternPoly ha, abs_div, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 ^ h),
    abs_of_nonneg (Nat.cast_nonneg ((2 * (1024 * H)).descFactorial h) : (0 : ℝ) ≤ _)]
  calc _ ≤ 2 ^ h * (769 * H * v) ^ a * (769 * H * v) ^ (h - a) / (2047 * (H : ℝ)) ^ h := by
        gcongr
    _ = (2 * (769 * H * v) / (2047 * H)) ^ h := by
        rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' ha, ← mul_pow, ← div_pow]
    _ ≤ v ^ h := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        nlinarith
    _ ≤ v ^ H := pow_le_pow_right₀ (by linarith) hh

/-- Pointwise form of the tail bound. -/
theorem abs_b_mul_patternPoly_le {H h a : ℕ} (hH : 1 ≤ H) (hh : h ≤ H) (ha : a ≤ h) {x : ℝ}
    (hx : 512 * (H : ℝ) ≤ |x|) :
    |b (1024 * H) x * (patternPoly (1024 * H) h a).eval x| * (1 + x ^ 2) ≤
      2 ^ 37 * (H : ℝ) ^ 4 / 2 ^ (63 * H) * (x ^ 2)⁻¹ := by
  have hH0 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hx0 : 0 < |x| := by linarith
  set v : ℝ := |x| / (256 * H) with hv
  have hxv : |x| = 256 * H * v := by rw [hv]; field_simp
  have hv2 : 2 ≤ v := by rw [hv, le_div_iff₀ (by positivity)]; linarith
  have hv0 : 0 < v := by linarith
  have hb : |b (1024 * H) x| ≤ 1 / v ^ (64 * H) := by
    have h1 := abs_b_le_moment (N := 1024 * H) (a := 32 * H) (by omega) (by omega)
      (abs_pos.mp hx0)
    refine (h1.1.trans h1.2).trans_eq ?_
    have h2 : √(((1024 * H : ℕ) : ℝ) * (2 * (32 * H) : ℕ)) = 256 * H := by
      rw [show ((1024 * H : ℕ) : ℝ) * (2 * (32 * H) : ℕ) = (256 * H) ^ 2 by push_cast; ring]
      exact Real.sqrt_sq (by positivity)
    rw [h2, show 2 * (32 * H) = 64 * H by ring, ← one_div_pow, hv, one_div_div]
  have hT := abs_patternPoly_le hH hh ha hx
  rw [← hv] at hT
  have hprod : |b (1024 * H) x * (patternPoly (1024 * H) h a).eval x| ≤
      2 ^ 4 / (v ^ 4 * 2 ^ (63 * H)) := by
    rw [abs_mul]
    calc _ ≤ 1 / v ^ (64 * H) * v ^ H := mul_le_mul hb hT (abs_nonneg _) (by positivity)
      _ = 1 / v ^ (63 * H) := by
          rw [show 64 * H = 63 * H + H by ring, pow_add]; field_simp
      _ ≤ _ := by
          obtain ⟨r, hr⟩ : ∃ r, 63 * H = 4 + r := Nat.exists_eq_add_of_le (by omega)
          rw [hr, pow_add, pow_add, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 : ℝ) ^ r ≤ v ^ r := by gcongr
          calc 1 * (v ^ 4 * (2 ^ 4 * 2 ^ r)) = 2 ^ 4 * v ^ 4 * 2 ^ r := by ring
            _ ≤ 2 ^ 4 * v ^ 4 * v ^ r := by gcongr
            _ = _ := by ring
  have hx1 : 1 + x ^ 2 ≤ 2 * |x| ^ 2 := by
    have : 1 ≤ |x| ^ 2 := one_le_pow₀ (by linarith)
    rw [← sq_abs x]; linarith
  calc _ ≤ 2 ^ 4 / (v ^ 4 * 2 ^ (63 * H)) * (2 * |x| ^ 2) := by gcongr
    _ = _ := by
        rw [← sq_abs x, hxv]
        field_simp
        norm_num

theorem integral_inv_sq_tail {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) {x | c < |x|} ∧
      ∫ x in {x : ℝ | c < |x|}, (x ^ 2)⁻¹ = 2 / c := by
  have hset : {x : ℝ | c < |x|} = Set.Iio (-c) ∪ Set.Ioi c := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have he : Set.EqOn (fun x : ℝ => x ^ (-2 : ℝ)) (fun x => (x ^ 2)⁻¹) (Set.Ioi c) := fun x hx => by
    have : 0 < x := hc.trans hx
    simp only
    rw [Real.rpow_neg this.le, Real.rpow_two]
  have h1 : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hc).congr_fun he measurableSet_Ioi
  have h2 : ∫ x in Set.Ioi c, (x ^ 2)⁻¹ = 1 / c := by
    rw [← setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt (by norm_num) hc,
      show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
    field_simp
  have h3 : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Iio (-c)) := by
    have h1' : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Set.Ioi (- -c)) := by rwa [neg_neg]
    simpa only [neg_sq] using h1'.comp_neg_Iio
  have h4 : ∫ x in Set.Iio (-c), (x ^ 2)⁻¹ = 1 / c := by
    have := integral_comp_neg_Ioi c fun x : ℝ => (x ^ 2)⁻¹
    simp only [neg_sq] at this
    rw [← integral_Iic_eq_integral_Iio, ← this, h2]
  have hd : Disjoint (Set.Iio (-c)) (Set.Ioi c) :=
    Set.disjoint_left.mpr fun x hx hx' => by
      have h1 : x < -c := hx
      have h2 : c < x := hx'
      linarith
  rw [hset]
  refine ⟨h3.union h1, ?_⟩
  rw [setIntegral_union hd measurableSet_Ioi h3 h1, h2, h4]
  ring

theorem integrable_b_mul_patternPoly {H h a : ℕ} (hH : 1 ≤ H) (hh : h ≤ H) (ha : a ≤ h) :
    Integrable (fun x : ℝ => b (1024 * H) x * (patternPoly (1024 * H) h a).eval x) ∧
      Integrable (fun x : ℝ => b (1024 * H) x * (patternPoly (1024 * H) h a).eval x * x ^ 2) := by
  have hd := natDegree_patternPoly_le (N := 1024 * H) ha
  refine ⟨(moment_matching (by omega)).1, ?_⟩
  have h2 : (patternPoly (1024 * H) h a * X ^ 2).natDegree < 2 * (1024 * H) := by
    have h1 := natDegree_mul_le (p := patternPoly (1024 * H) h a) (q := X ^ 2)
    rw [natDegree_X_pow] at h1
    omega
  refine (moment_matching h2).1.congr (Eventually.of_forall fun x => ?_)
  simp only [eval_mul, eval_pow, eval_X]
  ring

/-- **Lemma 3.6 (iii), the binomial tail bound.** For `N = 1024 H`, `H ≥ max(h, 1)`. -/
theorem patternPoly_tail {H h a : ℕ} (hH : 1 ≤ H) (hh : h ≤ H) (ha : a ≤ h) :
    IntegrableOn (fun x : ℝ => |b (1024 * H) x * (patternPoly (1024 * H) h a).eval x| * (1 + x ^ 2))
        {x | ((1024 * H : ℕ) : ℝ) / 2 < |x|} ∧
      ∫ x in {x : ℝ | ((1024 * H : ℕ) : ℝ) / 2 < |x|},
        |b (1024 * H) x * (patternPoly (1024 * H) h a).eval x| * (1 + x ^ 2) ≤
          (1 / 2) ^ (25 * H) := by
  have hH0 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hc : ((1024 * H : ℕ) : ℝ) / 2 = 512 * H := by push_cast; ring
  have hms : MeasurableSet {x : ℝ | ((1024 * H : ℕ) : ℝ) / 2 < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  obtain ⟨hi1, hi2⟩ := integrable_b_mul_patternPoly hH hh ha
  have hI : Integrable (fun x : ℝ => |b (1024 * H) x * (patternPoly (1024 * H) h a).eval x| *
      (1 + x ^ 2)) := by
    refine (hi1.abs.add hi2.abs).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]
    rw [abs_mul _ (x ^ 2), abs_of_nonneg (sq_nonneg x)]
    ring
  refine ⟨hI.integrableOn, ?_⟩
  obtain ⟨hs1, hs2⟩ := integral_inv_sq_tail (show 0 < ((1024 * H : ℕ) : ℝ) / 2 by
    rw [hc]; positivity)
  calc _ ≤ ∫ x in {x : ℝ | ((1024 * H : ℕ) : ℝ) / 2 < |x|},
        2 ^ 37 * (H : ℝ) ^ 4 / 2 ^ (63 * H) * (x ^ 2)⁻¹ := by
        refine setIntegral_mono_on hI.integrableOn (hs1.const_mul _) hms fun x hx => ?_
        refine abs_b_mul_patternPoly_le hH hh ha ?_
        have : ((1024 * H : ℕ) : ℝ) / 2 < |x| := hx
        rw [hc] at this
        exact this.le
    _ = 2 ^ 29 * (H : ℝ) ^ 3 / 2 ^ (63 * H) := by
        rw [MeasureTheory.integral_const_mul, hs2, hc]
        field_simp
        norm_num
    _ ≤ (1 / 2) ^ (25 * H) := by
        have h1 : 2 * (H : ℝ) ≤ 2 ^ H := by
          have h1 : 2 * H ≤ 2 ^ H := by
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hH
            rw [pow_add, pow_one]
            exact Nat.mul_le_mul_left 2 (by have := Nat.lt_two_pow_self (n := r); omega)
          exact_mod_cast h1
        have h2 : (2 * (H : ℝ)) ^ 3 ≤ (2 ^ H) ^ 3 := by gcongr
        have h3 : (2 : ℝ) ^ 26 * (2 ^ H) ^ 3 * 2 ^ (25 * H) ≤ 2 ^ (63 * H) := by
          rw [← pow_mul, ← pow_add, ← pow_add]
          exact pow_le_pow_right₀ one_le_two (by omega)
        rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h3
        nlinarith

/-! ### Lemma 3.6 (iv): the truncated moments -/

theorem sum_choose_mul_sq (M : ℕ) : ∀ t : ℝ,
    ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * (k + t) ^ 2 =
      2 ^ M * ((t + M / 2) ^ 2 + M / 4) := by
  induction M with
  | zero => intro t; simp
  | succ M ih =>
    intro t
    have h := Finset.sum_choose_succ_mul (fun k _ => ((k : ℝ) + t) ^ 2) M
    have h2 : ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * (((k + 1 : ℕ) : ℝ) + t) ^ 2 =
        ∑ k ∈ Finset.range (M + 1), (M.choose k : ℝ) * (k + (t + 1)) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [h, h2, ih, ih]
    push_cast
    ring

theorem binomialExpect_fallPair {N p q M : ℕ} (h : M + p + q = 2 * N) (g : ℝ → ℝ) :
    binomialExpect N (fun y => (fallPair N p q).eval y * g y) =
      1 / 4 ^ N * ∑ m ∈ Finset.range (M + 1), (M.choose m : ℝ) * g (m + (p - N)) := by
  have hd : ((2 * N).descFactorial (p + q) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr (show p + q ≤ 2 * N by omega)).ne'
  have hterm {k : ℕ} (hk : k ≤ 2 * N) :
      ((2 * N).choose k : ℝ) / 4 ^ N * ((fallPair N p q).eval ((k : ℝ) - N) * g (k - N)) =
        1 / 4 ^ N * (((2 * N).choose k * (k.descFactorial p * (2 * N - k).descFactorial q) : ℕ) /
          ((2 * N).descFactorial (p + q) : ℝ) * g (k - N)) := by
    rw [eval_fallPair_nat _ _ _ _ hk]
    push_cast
    ring
  rw [binomialExpect, Finset.sum_congr rfl fun k hk =>
    hterm (Nat.le_of_lt_succ (Finset.mem_range.mp hk)), ← Finset.mul_sum, Nat.succ_eq_add_one]
  congr 1
  rw [show 2 * N + 1 = p + (M + 1) + q by omega, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_eq_zero, Finset.sum_eq_zero (s := Finset.range q), zero_add, add_zero]
  · refine Finset.sum_congr rfl fun m _ => ?_
    have e := choose_mul_descFactorial M p q m
    rw [h, add_comm m p] at e
    rw [e, Nat.cast_mul, mul_div_cancel_left₀ _ hd]
    congr 2
    push_cast
    ring
  · intro k hk
    have := Finset.mem_range.mp hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr
      (show 2 * N - (p + (M + 1) + k) < q by omega)]
    simp
  · intro k hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hk)]
    simp

/-- The moments of `Θ_{h,a}`: total mass `1` and second moment `(S² + 2N - h) / 4`. -/
theorem binomialExpect_patternPoly {N h a : ℕ} (hN : h ≤ 2 * N) (ha : a ≤ h) :
    binomialExpect N (fun y => (patternPoly N h a).eval y) = 1 ∧
      binomialExpect N (fun y => (patternPoly N h a).eval y * y ^ 2) =
        ((2 * a - h : ℝ) ^ 2 + (2 * N - h)) / 4 := by
  obtain ⟨M, hM⟩ : ∃ M, M + a + (h - a) = 2 * N := ⟨2 * N - h, by omega⟩
  have hMh : M + h = 2 * N := by omega
  have hMR : (M : ℝ) = 2 * N - h := by
    have : (M : ℝ) + h = 2 * N := by exact_mod_cast hMh
    linarith
  have h4 : (4 : ℝ) ^ N = 2 ^ M * 2 ^ h := by
    rw [← pow_add, hMh, pow_mul]; norm_num
  have hgen (g : ℝ → ℝ) : binomialExpect N (fun y => (patternPoly N h a).eval y * g y) =
      1 / 2 ^ M * ∑ m ∈ Finset.range (M + 1), (M.choose m : ℝ) * g (m + (a - N)) := by
    have h1 := binomialExpect_fallPair hM fun y => 2 ^ h * g y
    have h2 : binomialExpect N (fun y => (patternPoly N h a).eval y * g y) =
        binomialExpect N (fun y => (fallPair N a (h - a)).eval y * (2 ^ h * g y)) := by
      congr 1
      ext y
      rw [patternPoly, eval_mul, eval_C]
      ring
    rw [h2, h1, h4]
    simp only [mul_left_comm _ ((2 : ℝ) ^ h)]
    rw [← Finset.mul_sum]
    field_simp
  constructor
  · have h1 := hgen fun _ => 1
    simp only [mul_one] at h1
    rw [h1]
    have h2 : ∑ m ∈ Finset.range (M + 1), (M.choose m : ℝ) = 2 ^ M := by
      exact_mod_cast Nat.sum_range_choose M
    rw [h2]
    field_simp
  · rw [hgen fun y => y ^ 2, sum_choose_mul_sq, hMR]
    field_simp
    ring

/-- **Lemma 3.6 (iv).** For `N = 1024 H`, `H ≥ max(h, 1)`, `S = 2a - h`. -/
theorem patternPoly_truncated {H h a : ℕ} (hH : 1 ≤ H) (hh : h ≤ H) (ha : a ≤ h) :
    |(∫ x in Set.Icc (-(((1024 * H : ℕ) : ℝ) / 2)) (((1024 * H : ℕ) : ℝ) / 2),
        b (1024 * H) x * (patternPoly (1024 * H) h a).eval x) - 1| ≤ (1 / 2) ^ (25 * H) ∧
      (2 * a - h : ℝ) ^ 2 / 4 ≤
        ∫ x in Set.Icc (-(((1024 * H : ℕ) : ℝ) / 2)) (((1024 * H : ℕ) : ℝ) / 2),
          x ^ 2 * (b (1024 * H) x * (patternPoly (1024 * H) h a).eval x) := by
  have hH0 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hhR : (h : ℝ) ≤ H := by exact_mod_cast hh
  obtain ⟨hi1, hi2⟩ := integrable_b_mul_patternPoly hH hh ha
  obtain ⟨ht1, ht2⟩ := patternPoly_tail hH hh ha
  obtain ⟨hm1, hm2⟩ := binomialExpect_patternPoly (N := 1024 * H) (by omega) ha
  have hd := natDegree_patternPoly_le (N := 1024 * H) ha
  set Θ := patternPoly (1024 * H) h a with hΘ
  set R : ℝ := ((1024 * H : ℕ) : ℝ) / 2 with hR
  have hcompl : (Set.Icc (-R) R)ᶜ = {x : ℝ | R < |x|} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_ofPred_eq, ← abs_le, not_le]
  rw [← hcompl] at ht1 ht2
  have hf1 : ∫ x, b (1024 * H) x * Θ.eval x = 1 := by
    rw [(moment_matching (by omega)).2, hm1]
  have hf2 : ∫ x, b (1024 * H) x * Θ.eval x * x ^ 2 =
      ((2 * a - h : ℝ) ^ 2 + (2 * (1024 * H : ℕ) - h)) / 4 := by
    have h2 : (Θ * X ^ 2).natDegree < 2 * (1024 * H) := by
      have h1 := natDegree_mul_le (p := Θ) (q := X ^ 2)
      rw [natDegree_X_pow] at h1
      omega
    have := (moment_matching h2).2
    simp only [eval_mul, eval_pow, eval_X] at this
    rw [← hm2, ← this]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have hs1 := integral_add_compl (measurableSet_Icc (a := -R) (b := R)) hi1
  have hs2 := integral_add_compl (measurableSet_Icc (a := -R) (b := R)) hi2
  have he1 : |∫ x in (Set.Icc (-R) R)ᶜ, b (1024 * H) x * Θ.eval x| ≤ (1 / 2) ^ (25 * H) := by
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ ht2)
    refine setIntegral_mono hi1.abs.integrableOn ht1 fun x => ?_
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [sq_nonneg x])
  have he2 : |∫ x in (Set.Icc (-R) R)ᶜ, b (1024 * H) x * Θ.eval x * x ^ 2| ≤
      (1 / 2) ^ (25 * H) := by
    refine (abs_integral_le_integral_abs).trans (le_trans ?_ ht2)
    refine setIntegral_mono hi2.abs.integrableOn ht1 fun x => ?_
    simp only
    rw [abs_mul _ (x ^ 2), abs_of_nonneg (sq_nonneg x)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  constructor
  · rw [hf1] at hs1
    rw [eq_sub_of_add_eq hs1, sub_sub_cancel_left, abs_neg]
    exact he1
  · rw [hf2] at hs2
    have hsmall : ((1 : ℝ) / 2) ^ (25 * H) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h1 : ∫ x in Set.Icc (-R) R, x ^ 2 * (b (1024 * H) x * Θ.eval x) =
        ∫ x in Set.Icc (-R) R, b (1024 * H) x * Θ.eval x * x ^ 2 :=
      integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    rw [h1]
    have h2 := (abs_le.mp he2).2
    push_cast at hs2
    nlinarith

end Paper1Signs
