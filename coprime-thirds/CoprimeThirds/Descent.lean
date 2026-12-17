module

public import CoprimeThirds.DescentCRT

/-! # Descent from the radical to any retained squarefree divisor

Each prime coordinate is removed once, using the rank inequality for
that prime. At modulus three the four primitive constraints suffice.
-/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {n m : ℕ} [NeZero n] {Q : ℝ} {A : Finset (ZMod n)}

lemma descend [NeZero m] (hm : m ∣ n) (hQ : 2 ≤ Q) (d : ℕ)
    (hd : m*d ∣ n) (hsq : Squarefree (m*d))
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → Sorted p Q) (h : Valid Q A hd) :
    Valid Q A hm := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases he : d = 1
    · subst d
      simpa using h
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ((dvd_mul_left d m).trans hd) (NeZero.pos n)
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime he
    have hpd : p ∣ d := Nat.minFac_dvd _
    let : NeZero p := ⟨hp.ne_zero⟩
    let k := d/p
    have hk : k < d := Nat.div_lt_self hd0 hp.one_lt
    have hkd : k ∣ d := Nat.div_dvd_of_dvd hpd
    have heq : m*k*p = m*d := by rw [mul_assoc,Nat.div_mul_cancel hpd]
    have hprod : m*k*p ∣ n := heq.symm ▸ hd
    have hsq' : Squarefree (m*k*p) := heq.symm ▸ hsq
    have hvalid : Valid Q A hprod := by
      simpa only [heq] using h
    have hkm : m*k ∣ n := (dvd_mul_right _ _).trans hprod
    let : NeZero (m*k) := ⟨(Nat.pos_of_dvd_of_pos hkm (NeZero.pos n)).ne'⟩
    exact ih k hk hkm (hsq'.squarefree_of_dvd (dvd_mul_right _ _))
      (fun r hr hrd => hs _ hr (hrd.trans hkd))
      (prime_descent hprod (Nat.coprime_of_squarefree_mul hsq') hp hQ (hs p hp hpd) hvalid hkm)

theorem retain [NeZero m] (hm : m ∣ n) (hm' : Squarefree m) (hQ : 2 ≤ Q)
    (hs : ∀ p ∈ n.primeFactors, ¬p ∣ m → Sorted p Q)
    (h : Valid Q A n.prod_primeFactors_dvd) :
    Valid Q A hm := by
  have hdiv : m ∣ ∏ p ∈ n.primeFactors, p := by
    rw [← Nat.prod_primeFactors_of_squarefree hm']
    exact prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hm (NeZero.ne n))
  obtain ⟨k,hk⟩ := hdiv
  have hd : m*k ∣ n := hk ▸ Nat.prod_primeFactors_dvd n
  have hsq : Squarefree (m*k) := hk ▸ Nat.squarefree_prod_primeFactors n
  have hvalid : Valid Q A hd := by simpa only [hk] using h
  refine descend hm hQ k hd hsq ?_ hvalid
  intro p hp hpk
  have hpn := hpk.trans ((dvd_mul_left k m).trans hd)
  exact hs p (hp.mem_primeFactors hpn (NeZero.ne n)) (fun hpm =>
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpm hpk (Nat.coprime_of_squarefree_mul hsq))

lemma terminal (hd : 3 ∣ n) (hQ : 2 ≤ Q) (h : Valid Q A hd) :
    let f := density A hd
    f 0 + f 1 + f (-1) ≤ 1+2/Q ∧ (f 0 + f 1 + f (-1) = 1+2/Q →
      f 1 = f (-1) ∧ 1/Q ≤ f 0 ∧ 1/Q ≤ f 1 ∧
      L Q (f 0) + 2 * L Q (f 1) = 1 ∧ L Q (f 0) + 2 * L Q (f (-1)) = 1) := by
  have hf := density_unit A hd
  apply three hQ (hf 0).2 (hf 1).2 (hf (-1)).2
  · simpa only [zero_add,two_mul,add_assoc] using h 0 1 (by decide)
  · simpa only [zero_add,two_mul,add_assoc] using h 0 (-1) (by decide)
  · have h' := h 1 1 (by decide)
    rw [show (1 : ZMod 3)+1 = -1 by decide] at h'
    linarith
  · have h' := h (-1) (-1) (by decide)
    rw [show (-1 : ZMod 3) + (-1) = 1 by decide] at h'
    linarith

omit [NeZero n] in
lemma total (hd : 3 ∣ n) (A : Finset (ZMod n)) :
    density A hd 0 + density A hd 1 + density A hd (-1) = (#A : ℝ) / (↑(n/3 : ℕ) : ℝ) := by
  have h := sum_card_fiberwise_eq_card_filter A univ (ZMod.castHom hd (ZMod 3))
  rw [filter_true_of_mem (fun _ _ => mem_univ _),
    show (univ : Finset (ZMod 3)) = {0,1,-1} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_singleton, ← add_assoc] at h
  unfold density fiber
  rw [← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add,h]

theorem upper (hd : 3 ∣ n) (hQ : 2 ≤ Q)
    (hs : ∀ p ∈ n.primeFactors.erase 3, Sorted p Q) (h : Valid Q A n.prod_primeFactors_dvd) :
    3 * (A.card : ℝ) ≤ (1 + 2/Q)*n := by
  have hv := retain hd Nat.prime_three.squarefree hQ (A := A) (fun p hp hh =>
    hs p (mem_erase.mpr ⟨by rintro rfl; exact hh dvd_rfl,hp⟩)) h
  have ht := (terminal hd hQ hv).1
  rw [total] at ht
  have h₁ := (div_le_iff₀ (divisor_pos hd)).mp ht
  have h₂ : 3 * (↑(n/3 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
  linarith [congrArg ((1 + 2/Q) * ·) h₂]

end CoprimeThirds.Rank
