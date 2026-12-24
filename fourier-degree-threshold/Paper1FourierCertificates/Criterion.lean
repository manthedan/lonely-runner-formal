module

public import Paper1FourierCertificates.Averaging
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Logic.Equiv.Fintype

/-! # A certificate on `𝕋^{m-1}` gives a test on `𝕋^m`

This is the implication "if `Λ_m(f) < 0` for some nonnegative `f` of degree `d < m`, then
`d*(m, 0) ≤ d`" of Proposition 2.2. The paper deduces it from convex separation. Here the test is
explicit. Let `f_i` be the sum of the coordinate permutations of `f`, read on the face `xᵢ = 0`.
Inclusion-exclusion gives `P = ∑_{S ≠ ∅} (-1)^|S| f_S`, where `f_S` is `f_i` (any `i ∈ S`) at the
point with the coordinates in `S` replaced by zero. Then `P = -f_i ≤ 0` on `xᵢ = 0`, the degree does
not increase, and the averaging identity computes the mean. -/

@[expose] public section
noncomputable section

namespace Paper1

open MeasureTheory UnitAddTorus Finset

variable {k : ℕ}

/-- The sum of `f(x_{π 0}, …, x_{π (k-1)})` over the permutations `π` with `π k = i`. -/
def symSum (f : UnitAddTorus (Fin k) → ℝ) (i : Fin (k + 1)) (x : UnitAddTorus (Fin (k + 1))) : ℝ :=
  ∑ π : Equiv.Perm (Fin (k + 1)) with π (Fin.last k) = i, f fun j => x (π j.castSucc)

/-- Replace the coordinates in `S` by zero. -/
def zeroOn (S : Finset (Fin (k + 1))) (x : UnitAddTorus (Fin (k + 1))) :
    UnitAddTorus (Fin (k + 1)) := fun i => if i ∈ S then 0 else x i

/-- An element of `S`, if there is one. -/
def pick (S : Finset (Fin (k + 1))) : Fin (k + 1) := Classical.epsilon (· ∈ S)

theorem pick_mem {S : Finset (Fin (k + 1))} (h : S.Nonempty) : pick S ∈ S :=
  Classical.epsilon_spec h

/-- The lifted test. -/
def lift (f : UnitAddTorus (Fin k) → ℝ) (x : UnitAddTorus (Fin (k + 1))) : ℝ :=
  ∑ S : Finset (Fin (k + 1)), if S = ∅ then 0 else (-1) ^ S.card * symSum f (pick S) (zeroOn S x)

theorem symSum_congr (f : UnitAddTorus (Fin k) → ℝ) {i j : Fin (k + 1)}
    {x : UnitAddTorus (Fin (k + 1))} (h : x i = x j) : symSum f i x = symSum f j x := by
  refine Finset.sum_bij' (fun π _ => Equiv.swap i j * π) (fun π _ => Equiv.swap i j * π) ?_ ?_ ?_ ?_ ?_
  · intro π hπ; simp_all
  · intro π hπ; simp_all
  · intro π _; ext; simp
  · intro π _; ext; simp
  · intro π _
    congr 1
    ext l
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    rcases Equiv.swap_apply_def i j (π l.castSucc) with e
    rw [e]
    split_ifs with h1 h2
    · rw [h1, h]
    · rw [h2, h]
    · rfl

/-- On the face `xᵢ = 0` the lift equals minus the symmetrization of `f`. -/
theorem lift_face (f : UnitAddTorus (Fin k) → ℝ) (i : Fin (k + 1)) (x : UnitAddTorus (Fin (k + 1)))
    (hx : x i = 0) : lift f x = -symSum f i x := by
  have hz (S : Finset (Fin (k + 1))) : zeroOn (insert i S) x = zeroOn S x := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [zeroOn, hx]
    · simp [zeroOn, hj]
  have h0 (S : Finset (Fin (k + 1))) : zeroOn S x i = 0 := by simp [zeroOn, hx]
  have hp {S : Finset (Fin (k + 1))} (h : S.Nonempty) :
      symSum f (pick S) (zeroOn S x) = symSum f i (zeroOn S x) :=
    symSum_congr f (by rw [h0]; simp [zeroOn, pick_mem h])
  rw [lift, ← Finset.powerset_univ, ← Finset.insert_erase (Finset.mem_univ i),
    Finset.sum_powerset_insert (Finset.notMem_erase i _), ← Finset.sum_add_distrib,
    Finset.sum_eq_single ∅]
  · have he : zeroOn (insert i ∅) x = x := by
      rw [hz]; ext j; simp [zeroOn]
    rw [hp (Finset.insert_nonempty _ _), he]
    simp
  · intro S hS hne
    have hi : i ∉ S := fun h => Finset.notMem_erase i _ (Finset.mem_powerset.mp hS h)
    rw [hp (Finset.insert_nonempty _ _), hz, hp (Finset.ne_empty_iff_nonempty.mp hne),
      ite_eq_right hne, ite_eq_right (Finset.insert_nonempty _ _).ne_empty, Finset.card_insert_of_notMem hi,
      pow_succ]
    ring
  · intro h; exact absurd (Finset.empty_mem_powerset _) h

theorem lift_trig {d : ℕ} {f : UnitAddTorus (Fin k) → ℝ} (hf : IsTrigPoly d f) :
    IsTrigPoly d (lift f) := by
  have hs (S : Finset (Fin (k + 1))) (i : Fin (k + 1)) :
      (fun x => ((symSum f i (zeroOn S x) : ℝ) : ℂ)) ∈ trigSpan (k + 1) d := by
    have : (fun x => ((symSum f i (zeroOn S x) : ℝ) : ℂ)) =
        ∑ π : Equiv.Perm (Fin (k + 1)) with π (Fin.last k) = i,
          fun x => ((f (subst (fun j : Fin k => if π j.castSucc ∈ S then none
            else some (π j.castSucc)) x) : ℝ) : ℂ) := by
      ext x
      rw [Finset.sum_apply, symSum]
      push_cast
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 2
      ext j
      by_cases h : π j.castSucc ∈ S <;> simp [zeroOn, Paper1.subst, h]
    rw [this]
    exact Submodule.sum_mem _ fun π _ => subst_mem _ hf
  have : (fun x => ((lift f x : ℝ) : ℂ)) = ∑ S : Finset (Fin (k + 1)),
      (if S = ∅ then (0 : ℂ) else (-1) ^ S.card) • fun x =>
        ((symSum f (pick S) (zeroOn S x) : ℝ) : ℂ) := by
    ext x
    rw [Finset.sum_apply, lift]
    push_cast
    refine Finset.sum_congr rfl fun S _ => ?_
    split_ifs <;> simp
  rw [IsTrigPoly, this]
  exact Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (hs _ _)

theorem suppCard_perm (σ : Equiv.Perm (Fin k)) (n : Fin k → ℤ) :
    suppCard (fun j => n (σ j)) = suppCard n := by
  simp only [suppCard, Finset.card_filter]
  exact Equiv.sum_comp σ fun j => if n j ≠ 0 then 1 else 0

/-- `Λ` is invariant under permutations of the coordinates. -/
theorem wsum_perm (σ : Equiv.Perm (Fin k)) (g : ℕ → ℂ) {F : UnitAddTorus (Fin k) → ℂ}
    (hF : F ∈ Trig k) :
    (fun y => F fun j => y (σ j)) ∈ Trig k ∧
      wsum (fun n => g (suppCard n)) (fun y => F fun j => y (σ j))
        = wsum (fun n => g (suppCard n)) F := by
  induction hF using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, rfl⟩ := h
    have : (fun y : UnitAddTorus (Fin k) => mFourier n fun j => y (σ j))
        = ⇑(mFourier fun j => n (σ.symm j)) := by
      ext y
      change ∏ j, AddCircle.fourier (n j) (y (σ j)) = ∏ j, AddCircle.fourier (n (σ.symm j)) (y j)
      rw [← Equiv.prod_comp σ fun j => AddCircle.fourier (n (σ.symm j)) (y j)]
      simp
    simp only [this]
    exact ⟨char_mem _, by rw [wsum_char, wsum_char, suppCard_perm]⟩
  | zero => exact ⟨Submodule.zero_mem _, rfl⟩
  | add F G hF hG h₁ h₂ =>
    refine ⟨Submodule.add_mem _ h₁.1 h₂.1, ?_⟩
    rw [wsum_add _ hF hG, ← h₁.2, ← h₂.2]
    exact wsum_add _ h₁.1 h₂.1
  | smul a F hF h =>
    refine ⟨Submodule.smul_mem _ a h.1, ?_⟩
    rw [wsum_smul, ← h.2]
    exact wsum_smul _ a _

theorem Lam_symSum {d : ℕ} {f : UnitAddTorus (Fin k) → ℝ} (hf : IsTrigPoly d f) (i : Fin (k + 1)) :
    wsum (fun n => (gamma (k + 1) (suppCard n) : ℂ)) (fun y => ((symSum f i (face i y) : ℝ) : ℂ))
      = (univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π (Fin.last k) = i).card * Lam f := by
  have hp (π : Equiv.Perm (Fin (k + 1))) (hπ : π (Fin.last k) = i) :
      ∃ σ : Equiv.Perm (Fin k), ∀ j, i.succAbove (σ j) = π j.castSucc := by
    have h (j : Fin k) : ∃ l, i.succAbove l = π j.castSucc :=
      Fin.exists_succAbove_eq fun h => (Fin.castSucc_lt_last j).ne (π.injective (h.trans hπ.symm))
    choose σ hσ using h
    have hinj : Function.Injective σ := fun a b hab =>
      Fin.castSucc_injective k (π.injective (by rw [← hσ, ← hσ, hab]))
    exact ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), hσ⟩
  have hw (π : Equiv.Perm (Fin (k + 1))) (hπ : π (Fin.last k) = i) :
      (fun y => ((f fun j => face i y (π j.castSucc) : ℝ) : ℂ)) ∈ Trig k ∧
      wsum (fun n => (gamma (k + 1) (suppCard n) : ℂ))
        (fun y => ((f fun j => face i y (π j.castSucc) : ℝ) : ℂ)) = Lam f := by
    obtain ⟨σ, hσ⟩ := hp π hπ
    have : (fun y => ((f fun j => face i y (π j.castSucc) : ℝ) : ℂ))
        = fun y => ((f fun j => y (σ j) : ℝ) : ℂ) := by
      ext y
      congr 2
      ext j
      rw [← hσ, face, Fin.insertNth_apply_succAbove]
    rw [this]
    exact wsum_perm σ (fun s => (gamma (k + 1) s : ℂ)) (trigSpan_le _ hf)
  have : (fun y => ((symSum f i (face i y) : ℝ) : ℂ)) =
      ∑ π : Equiv.Perm (Fin (k + 1)) with π (Fin.last k) = i,
        fun y => ((f fun j => face i y (π j.castSucc) : ℝ) : ℂ) := by
    ext y
    rw [Finset.sum_apply, symSum]
    push_cast
    rfl
  rw [this, wsum_sum _ _ _ fun π hπ => (hw π (Finset.mem_filter.mp hπ).2).1,
    Finset.sum_congr rfl fun π hπ => (hw π (Finset.mem_filter.mp hπ).2).2, Finset.sum_const,
    nsmul_eq_mul]

/-- The mean of the lift is a positive multiple of `-Λ_{k+1}(f)`. -/
theorem integral_lift {d : ℕ} (hd : d ≤ k) {f : UnitAddTorus (Fin k) → ℝ} (hf : IsTrigPoly d f) :
    ∃ c : ℝ, 0 < c ∧ ∫ x, lift f x ∂haar (k + 1) = -(c * (Lam f).re) := by
  have h := averaging (trigSpan_mono hd (lift_trig hf))
  have hi (i : Fin (k + 1)) : wsum (fun n => (gamma (k + 1) (suppCard n) : ℂ))
      (fun y => ((lift f (face i y) : ℝ) : ℂ))
      = -((univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π (Fin.last k) = i).card * Lam f) := by
    rw [← Lam_symSum hf i, ← neg_one_mul, ← wsum_smul]
    congr 1
    ext y
    rw [lift_face f i _ (by simp [face])]
    simp
  rw [Finset.sum_congr rfl fun i _ => hi i, integral_complex_ofReal, Finset.sum_neg_distrib,
    ← Finset.sum_mul] at h
  set N : ℕ := ∑ i : Fin (k + 1),
    (univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π (Fin.last k) = i).card with hN
  have hN0 : 0 < N := by
    refine lt_of_lt_of_le (Finset.card_pos.mpr ?_)
      (Finset.single_le_sum (f := fun i : Fin (k + 1) =>
        (univ.filter fun π : Equiv.Perm (Fin (k + 1)) => π (Fin.last k) = i).card)
        (fun i _ => Nat.zero_le _) (Finset.mem_univ (Fin.last k)))
    exact ⟨1, by simp⟩
  have h' := congrArg Complex.re h
  rw [← Nat.cast_sum, ← hN] at h'
  have e1 : (-((N : ℂ) * Lam f)).re = -(N * (Lam f).re) := by simp
  have e2 : (((k : ℂ) + 1) * ((∫ x, lift f x ∂haar (k + 1) : ℝ) : ℂ)).re
      = (k + 1) * ∫ x, lift f x ∂haar (k + 1) := by
    rw [Complex.re_mul_ofReal]; simp
  rw [e1, e2] at h'
  have hk : (0 : ℝ) < k + 1 := by positivity
  refine ⟨N / (k + 1), by positivity, ?_⟩
  field_simp
  linarith

/-- **Certificates bound `d*`** (Proposition 2.2, contrapositive of (c) ⇒ (a)). If `f ≥ 0` has
degree at most `d < m = k + 1` and `Λ_m(f) < 0`, then `d*(m, 0) ≤ d`. -/
theorem dStar_le_of_certificate {d : ℕ} (hd : d < k + 1) {f : UnitAddTorus (Fin k) → ℝ}
    (hf : IsTrigPoly d f) (h0 : ∀ y, 0 ≤ f y) (hL : (Lam f).re < 0) :
    dStar (k + 1) (fun _ => 0) ≤ d := by
  refine iInf₂_le d ⟨lift f, lift_trig hf, ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc, h⟩ := integral_lift (Nat.lt_succ_iff.mp hd) hf
    rw [h]
    nlinarith
  · rintro x ⟨i, hi⟩
    rw [lift_face f i x (norm_le_zero_iff.mp hi), neg_nonpos]
    exact Finset.sum_nonneg fun π _ => h0 _

end Paper1
