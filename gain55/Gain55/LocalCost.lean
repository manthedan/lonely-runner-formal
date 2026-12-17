module

public import Gain55.EulerProductLocal

@[expose] public section

/-! The endpoint prices and the pair inequality (31). -/
open Finset
noncomputable section
namespace LonelyRunner.Gain55.EulerProduct

variable {E : EulerParams} {a : ℕ → ℝ} {p j : ℕ}

/-- The zero increments up to the cutoff are paid for by T. -/
theorem full_le_large (hE : E.Valid a) (hp : p.Prime) (hj : 1 ≤ j) :
    E.full p j ≤ E.large p j := by
  have hT : E.T ≤ E.large p j :=
    (le_max_left _ _ : E.T ≤ E.full p 1).trans
      ((large_one p).ge.trans (large_mono hE p hj))
  refine max_le hT ?_
  have h := large_sub (E := E) p j hj
  have hg := gam_pos hE
  by_cases hl : Nat.log p E.Y ≤ 1
  · rw [EulerParams.level, max_eq_left hl, Nat.cast_sub hj, Nat.cast_one] at h
    have h1 : E.base + E.gam*((1:ℕ)*Real.log p) ≤ E.full p 1 := le_max_right _ _
    rw [Nat.cast_one] at h1
    linarith
  have hY := Y_pos hE
  have hy : E.Y ≠ 0 := by exact_mod_cast hY.ne'
  have hpow : (p:ℝ)^E.level p ≤ E.Y := by
    rw [EulerParams.level, max_eq_right (by omega)]
    exact_mod_cast Nat.pow_log_le_self p hy
  have hp0 := hp.pos
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hcast : (j:ℝ) ≤ (j - E.level p : ℕ) + (E.level p : ℝ) := by
    exact_mod_cast (show j ≤ j - E.level p + E.level p by omega)
  have h1 : E.T ≤ E.full p 1 := le_max_left _ _
  unfold EulerParams.base
  linarith [mul_le_mul_of_nonneg_left hlog hg.le,
    mul_le_mul_of_nonneg_right hcast (gam_log_nonneg hE p)]

theorem half_le_low1 (E : EulerParams) (p : ℕ) : E.T/2 ≤ E.low1 p :=
  le_trans (le_max_right _ _) (le_max_left _ _)

theorem low_le_price (hE : E.Valid a) (hp : p.Prime) (hj : 1 ≤ j) (x : ℝ) :
    E.low p j ≤ E.price p j x := by
  unfold EulerParams.price
  split
  · exact low_le_small hE hj x
  · exact (low_le_full hE p hj).trans (full_le_large hE hp hj)

theorem price_nonneg (hE : E.Valid a) (hp : p.Prime) (j : ℕ) (x : ℝ) :
    0 ≤ E.price p j x := by
  rcases j with _|j
  · simp [EulerParams.price, EulerParams.small, EulerParams.large]
  exact (low1_nonneg hE p).trans ((low1_le_low p _).trans (low_le_price hE hp (by omega) x))

/-- A power covering the gcd pays the entire edge at either endpoint. -/
private theorem covering (hE : E.Valid a) (hp : 0 < p) (hj : 1 ≤ j)
    {x y f : ℝ} (hx : 0 ≤ x) (hy : y ≤ x) (hf : f ≤ 1)
    (h4 : x ≤ 4*(p:ℝ)^j) (hm : 1.9*(p:ℝ)^j ≤ x → f ≤ 0.732) :
    f*(E.T + E.gam*E.L x) ≤ E.small p j y := by
  refine le_trans ?_ (small_antitone hE hp hj hy)
  have hg := gam_pos hE
  have h0 := x0_pos hE
  have ht : 0 ≤ E.T + E.gam*E.L x :=
    add_nonneg hE.T_pos.le (mul_nonneg hg.le Real.posLog_nonneg)
  have mono (z : ℝ) (hz : x ≤ z) : E.L x ≤ Real.posLog (z/E.x0) :=
    Real.posLog_le_posLog (neg_one_lt_zero.le.trans (by positivity))
      (div_le_div_of_nonneg_right hz h0.le)
  rw [small_of_pos hj]
  split_ifs with h
  · refine (mul_le_of_le_one_left ht hf).trans ?_
    have hY := Y_pos hE
    have he : 1.9*(p:ℝ)^j/E.x0 = (p:ℝ)^j/E.Y := by
      unfold EulerParams.x0
      field_simp
    have hl := mono _ h
    rw [he] at hl
    have ha := abs_of_pos (show 0 < (p:ℝ)^j/E.Y by positivity)
    rcases le_total ((p:ℝ)^j/E.Y) 1 with h'|h'
    · rw [(Real.posLog_eq_zero_iff _).2 (ha.le.trans h')] at hl
      exact le_max_of_le_left (by linarith [mul_nonpos_of_nonneg_of_nonpos hg.le hl])
    · rw [Real.posLog_eq_log (h'.trans ha.ge), Real.log_div (by positivity) hY.ne',
        Real.log_pow] at hl
      apply le_max_of_le_right
      unfold EulerParams.base
      linarith [mul_le_mul_of_nonneg_left hl hg.le]
  · refine (mul_le_mul_of_nonneg_right (hm (le_of_not_ge h)) ht).trans ?_
    apply le_max_of_le_right
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (mono _ h4) hg.le) _) (by norm_num)

/-- Price of the entire p-part of a vertex. -/
def endpoint (E : EulerParams) (N : ℝ) (p u : ℕ) : ℝ :=
  E.price p (u.factorization p) (u/N)

/-- Display (31), including the single-prime case. -/
theorem edge_price (hE : E.Valid a) {N : ℝ} (hN : 0 < N)
    {S P : Finset ℕ} {f : ℕ → ℕ → ℝ} (hf : EdgeBounds N f S)
    (hS : ∀ u ∈ S, 0 < u) (hP : ∀ p ∈ P, p.Prime)
    (hd : ∀ u ∈ S, ∀ p, p.Prime → p ∣ u → p ∈ P)
    {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) :
    f u v * (E.T + E.gam * max (E.L (u/N)) (E.L (v/N))) ≤
      ∑ p ∈ P, min (endpoint E N p u) (endpoint E N p v) := by
  let g := u.gcd v
  let x : ℝ := (max u v : ℕ)/N
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' (k : ℕ) (hk : k ≤ max u v) : (k:ℝ)/N ≤ x :=
    div_le_div_of_nonneg_right (by exact_mod_cast hk) hN.le
  have hu' := hx' u (le_max_left _ _)
  have hv' := hx' v (le_max_right _ _)
  have hL (k : ℕ) (hk : (k:ℝ)/N ≤ x) : E.L (k/N) ≤ E.L x :=
    Real.posLog_le_posLog (neg_one_lt_zero.le.trans (div_nonneg (by positivity) (x0_pos hE).le))
      (div_le_div_of_nonneg_right hk (x0_pos hE).le)
  have hn (p : ℕ) (hp : p ∈ P) :
      0 ≤ min (endpoint E N p u) (endpoint E N p v) :=
    le_min (price_nonneg hE (hP p hp) _ _) (price_nonneg hE (hP p hp) _ _)
  rcases (hf.nonneg u hu v hv).eq_or_lt with he|he
  · rw [← he, zero_mul]
    exact sum_nonneg hn
  have hg : 2 ≤ g := hf.gcd_two u hu v hv he
  have hg0 : g ≠ 0 := by omega
  have h4 : x ≤ 4*(g:ℝ) := (hf.near u hu v hv he).le
  have hmid : 1.9*(g:ℝ) ≤ x → f u v ≤ 0.732 := hf.middle u hu v hv
  have hcov (p j : ℕ) (hp : 0 < p) (hj : 1 ≤ j) (h : g ≤ p^j)
      (y : ℝ) (hy : y ≤ x) :
      f u v * (E.T + E.gam*E.L x) ≤ E.small p j y := by
    have h' : (g:ℝ) ≤ (p:ℝ)^j := by exact_mod_cast h
    exact covering hE hp hj hx hy (hf.le_one u hu v hv) (by linarith)
      (fun h => hmid (by linarith))
  have hsub : g.primeFactors ⊆ P := fun p hp =>
    hd u hu p (Nat.prime_of_mem_primeFactors hp)
      (dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.gcd_dvd_left u v))
  have hval (k : ℕ) (hk : k ∈ S) (hd : g ∣ k) (p : ℕ) :
      g.factorization p ≤ k.factorization p :=
    (Nat.factorization_le_iff_dvd hg0 (hS k hk).ne').2 hd p
  have hlow (p : ℕ) (hp : p ∈ g.primeFactors) (k : ℕ) (hk : k ∈ S) (hd : g ∣ k) :
      E.low p (g.factorization p) ≤ endpoint E N p k := by
    have h := hval k hk hd p
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact (low_mono hE p h).trans (low_le_price hE hpr
      ((hpr.factorization_pos_of_dvd hg0 (Nat.dvd_of_mem_primeFactors hp)).trans_le h) _)
  refine (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left
    (max_le (hL u hu') (hL v hv')) (gam_pos hE).le) E.T) he.le).trans ?_
  refine pair_cost g P _ E.T E.base E.gam _ hg hsub hE.base_nonneg hn ?_ ?_ ?_
  · have h := (hcov g 1 (by omega) le_rfl (by simp) x le_rfl).trans
      (small_le_full hE (by omega : 0 < g) le_rfl x)
    simpa only [EulerParams.full, Nat.cast_one, one_mul] using h
  · intro p hp
    have h := le_min (hlow p hp u hu (Nat.gcd_dvd_left u v))
      (hlow p hp v hv (Nat.gcd_dvd_right u v))
    refine ⟨((half_le_low1 E p).trans (low1_le_low p _)).trans h, ?_⟩
    rw [mul_assoc]
    exact (le_max_right _ _).trans h
  · intro p heq
    have hp := hP p (hsub (by rw [heq]; simp))
    have hpow := Nat.prod_primeFactors_pow_factorization hg0
    rw [heq, prod_singleton] at hpow
    have pay (k : ℕ) (hk : k ∈ S) (hd : g ∣ k) (hy : (k:ℝ)/N ≤ x) :
        f u v * (E.T + E.gam*E.L x) ≤ endpoint E N p k := by
      have h : g ≤ p^k.factorization p :=
        hpow.le.trans (Nat.pow_le_pow_right hp.pos (hval k hk hd p))
      have hj : 1 ≤ k.factorization p := by
        by_contra! h0
        rw [show k.factorization p = 0 by omega, pow_zero] at h
        omega
      refine (hcov p _ hp.pos hj h _ hy).trans ?_
      unfold endpoint EulerParams.price
      split
      · exact le_rfl
      · exact (small_le_full hE hp.pos hj _).trans (full_le_large hE hp hj)
    exact le_min (pay u hu (Nat.gcd_dvd_left u v) hu') (pay v hv (Nat.gcd_dvd_right u v) hv')

end LonelyRunner.Gain55.EulerProduct
