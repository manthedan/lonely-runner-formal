module

public import Gain55.Kernels
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Int

@[expose] public section

/-!
The displacement count behind the joint rows of §5. Let the prime p divide the primary speed v.
Among the g representations of a displacement j, if v has strictly larger p-valuation than the
partner w then p ∣ i exactly when p ∣ j. Otherwise g/p of them have p ∣ i.
-/

open MeasureTheory
open scoped ENNReal
noncomputable section
namespace LonelyRunner.Gain55

variable {N α r x y z : ℝ} {F q : ℝ → ℝ} {p v w : ℕ} {σ : ℤ}

/-! ### Counting the centers with p ∣ i -/

private theorem charge_residues {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) (g : ℕ) (j : ℤ) :
    ((Finset.range (a*g)).filter fun i : ℕ => (a:ℤ) ∣ j + i*b).card = g := by
  obtain ⟨s,t,hst⟩ := Nat.isCoprime_iff_coprime.mpr hab
  have ha' : (a:ℤ) ≠ 0 := by exact_mod_cast ha.ne'
  obtain ⟨c,hc⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg (-(j*t)) ha')
  have key (i : ℕ) : (a:ℤ) ∣ j + i*b ↔ i ≡ c [MOD a] := by
    have h₁ : (a:ℤ) ∣ (c:ℤ) + j*t := by
      refine ⟨-(-(j*t)/a), ?_⟩
      linarith [Int.emod_add_mul_ediv (-(j*t)) a]
    rw [Nat.ModEq.comm, Nat.modEq_iff_dvd]
    constructor <;> rintro ⟨k,hk⟩ <;> obtain ⟨l,hl⟩ := h₁
    · refine ⟨t*k + i*s - l, ?_⟩
      linear_combination t*hk - hl - (i:ℤ)*hst
    · refine ⟨b*k + b*l + j*s, ?_⟩
      linear_combination (b:ℤ)*hk + (b:ℤ)*hl - j*hst
  simp_rw [key]
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card _ ha]
  simp [Nat.mul_div_cancel_left _ ha]

private theorem charge_reduced {v : ℕ} (hv : 0 < v) (w : ℕ) :
    0 < v/v.gcd w ∧ (v/v.gcd w).Coprime (w/v.gcd w) ∧ v/v.gcd w * v.gcd w = v :=
  have hg := Nat.gcd_pos_of_pos_left w hv
  ⟨Nat.div_pos (Nat.le_of_dvd hv (Nat.gcd_dvd_left _ _)) hg,
    Nat.coprime_div_gcd_div_gcd hg, Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)⟩

/-- A strictly larger valuation of v survives in v/g and leaves none in w/g. -/
theorem charge_valuation_gt (hp : p.Prime) (hv : 0 < v) (hw : 0 < w)
    (h : w.factorization p < v.factorization p) : p ∣ v/v.gcd w ∧ ¬ p ∣ w/v.gcd w := by
  have hg : (v.gcd w).factorization p = w.factorization p := by
    rw [Nat.factorization_gcd hv.ne' hw.ne', Finsupp.inf_apply, min_eq_right h.le]
  constructor
  · refine Nat.dvd_of_factorization_pos (p := p) ?_
    rw [Nat.factorization_div (Nat.gcd_dvd_left v w), Finsupp.tsub_apply, hg]
    omega
  · intro hd
    have h₀ : w/v.gcd w ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hw (Nat.gcd_dvd_right v w)) (Nat.gcd_pos_of_pos_left w hv)).ne'
    have := hp.factorization_pos_of_dvd h₀ hd
    rw [Nat.factorization_div (Nat.gcd_dvd_right v w), Finsupp.tsub_apply, hg] at this
    omega

/-- Otherwise p divides g and not v/g. -/
theorem charge_valuation_le (hp : p.Prime) (hv : 0 < v) (hw : 0 < w) (hpv : p ∣ v)
    (h : v.factorization p ≤ w.factorization p) : p ∣ v.gcd w ∧ ¬ p ∣ v/v.gcd w := by
  have hg : (v.gcd w).factorization p = v.factorization p := by
    rw [Nat.factorization_gcd hv.ne' hw.ne', Finsupp.inf_apply, min_eq_left h]
  constructor
  · refine Nat.dvd_of_factorization_pos (p := p) ?_
    rw [hg]
    exact (hp.factorization_pos_of_dvd hv.ne' hpv).ne'
  · intro hd
    have := hp.factorization_pos_of_dvd (charge_reduced hv w).1.ne' hd
    rw [Nat.factorization_div (Nat.gcd_dvd_left v w), Finsupp.tsub_apply, hg] at this
    omega

/-- For larger p-valuation of v, all or none of the numerators i for j are divisible by p. -/
theorem charge_count_gt (hp : p.Prime) (hv : 0 < v) (hw : 0 < w)
    (h : w.factorization p < v.factorization p) (j : ℤ) :
    (((Finset.range v).filter (p ∣ ·)).filter
      fun i : ℕ => ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ)).card =
        if (p:ℤ) ∣ j then v.gcd w else 0 := by
  obtain ⟨ha,hab,hv'⟩ := charge_reduced hv w
  obtain ⟨h₁,h₂⟩ := charge_valuation_gt hp hv hw h
  have hp' : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have key (i : ℕ) (hi : ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ)) :
      p ∣ i ↔ (p:ℤ) ∣ j := by
    have hd := (Int.natCast_dvd_natCast.mpr h₁).trans hi
    rw [← Int.natCast_dvd_natCast]
    constructor
    · exact fun h => (dvd_add_left (h.mul_right _)).mp hd
    · exact fun h => (hp'.dvd_or_dvd ((dvd_add_right h).mp hd)).resolve_right
        fun h' => h₂ (Int.natCast_dvd_natCast.mp h')
  have hc := charge_residues ha hab (v.gcd w) j
  rw [hv'] at hc
  split_ifs with hj
  · refine Eq.trans ?_ hc
    rw [Finset.filter_filter]
    congr 1
    exact Finset.filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨(key i h).mpr hj,h⟩⟩
  · rw [Finset.filter_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun i _ h => hj ((key i h.2).mp h.1)

/-- Otherwise exactly g/p of the g numerators are divisible by p, for every displacement. -/
theorem charge_count_le (hp : p.Prime) (hv : 0 < v) (hw : 0 < w) (hpv : p ∣ v)
    (h : v.factorization p ≤ w.factorization p) (j : ℤ) :
    (((Finset.range v).filter (p ∣ ·)).filter
      fun i : ℕ => ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ)).card = v.gcd w/p := by
  obtain ⟨ha,hab,hv'⟩ := charge_reduced hv w
  obtain ⟨⟨k,hk⟩,h₂⟩ := charge_valuation_le hp hv hw hpv h
  have hc := charge_residues ha
    (Nat.Coprime.mul_right ((Nat.Prime.coprime_iff_not_dvd hp).mpr h₂).symm hab) k j
  refine Eq.trans (Eq.symm ?_) (hc.trans (by rw [hk, Nat.mul_div_cancel_left _ hp.pos]))
  refine Finset.card_bij (fun i _ => p*i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    refine ⟨⟨?_, dvd_mul_right p i⟩, ?_⟩
    · calc p*i < p*(v/v.gcd w*k) := Nat.mul_lt_mul_of_pos_left hi.1 hp.pos
        _ = v/v.gcd w * (p*k) := by ring
        _ = v := by rw [← hk, hv']
    · convert hi.2 using 1
      push_cast; ring
  · exact fun i _ i' _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨⟨hi,i',rfl⟩,hd⟩ := hi
    refine ⟨i', ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · refine Nat.lt_of_mul_lt_mul_left (a := p) (hi.trans_eq ?_)
      calc v = v/v.gcd w * (p*k) := by rw [← hk, hv']
        _ = p*(v/v.gcd w*k) := by ring
    · convert hd using 1
      push_cast; ring

/-! ### Sums over the selected centers -/

private theorem charge_tsum (hv : 0 < v) (w : ℕ) (I : Finset ℕ) (f : ℤ → ℝ≥0∞) :
    ∑ i ∈ I, ∑' m : ℤ, f (pairingIndex v w i m) = ∑' j : ℤ,
      ((I.filter fun i : ℕ => ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ)).card:ℝ≥0∞) *
        f j := by
  classical
  obtain ⟨ha,-,-⟩ := charge_reduced hv w
  have h (i : ℕ) : ∑' m : ℤ, f (pairingIndex v w i m) =
      ∑' j : ℤ, if ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ) then f j else 0 := by
    have hinj : Function.Injective (pairingIndex v w i) := fun m m' h => by
      simp only [pairingIndex, sub_left_inj] at h
      exact mul_right_cancel₀ (by exact_mod_cast ha.ne') h
    refine Eq.trans (tsum_congr fun m => ?_) (hinj.tsum_eq ?_)
    · exact (ite_eq_left ⟨m, by rw [pairingIndex]; ring⟩).symm
    · intro j hj
      obtain ⟨m,hm⟩ : ((v/v.gcd w : ℕ):ℤ) ∣ j + i*((w/v.gcd w : ℕ):ℤ) := by
        by_contra hn
        exact hj (ite_eq_right hn)
      exact ⟨m, by rw [pairingIndex]; linarith⟩
  simp_rw [h]
  rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  refine tsum_congr fun j => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

private theorem charge_zero_tail {h : ℝ → ℝ} {D : ℝ} (hD : ∀ z, D ≤ z → h z = 0)
    {M : ℕ} (hM : D ≤ 2*((M:ℝ)+1)) (k : ℕ) (hk : k ∉ Finset.range M) :
    h (2*((k:ℝ)+1)) = 0 := by
  have : (M:ℝ) ≤ k := by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp hk)
  exact hD _ (by linarith)

/-- A weighted sum over either side of the primary center, for weights c even in j. -/
private theorem charge_line {h : ℝ → ℝ} {D : ℝ} {c : ℤ → ℕ} (hσ : σ = 1 ∨ σ = -1)
    (hc : ∀ j, c (-j) = c j)
    (h0 : ∀ z, 0 ≤ h z) (hn : ∀ z ≤ 0, h z = 0) (hD : ∀ z, D ≤ z → h z = 0) :
    ∑' j : ℤ, (c j:ℝ≥0∞) * ENNReal.ofReal (h (2*((σ*j:ℤ):ℝ))) =
      ENNReal.ofReal (∑' k : ℕ, (c (k+1):ℝ) * h (2*((k:ℝ)+1))) := by
  obtain ⟨M,hM⟩ := exists_nat_ge D
  have hs : Summable fun k : ℕ => (c (k+1):ℝ) * h (2*((k:ℝ)+1)) :=
    summable_of_ne_finset_zero (s := Finset.range M) fun k hk => by
      rw [charge_zero_tail hD (by linarith [Nat.cast_nonneg (α := ℝ) M]) k hk, mul_zero]
  have h₁ : ∑' j : ℤ, (c j:ℝ≥0∞) * ENNReal.ofReal (h (2*((σ*j:ℤ):ℝ))) =
      ∑' j : ℤ, ENNReal.ofReal ((c j:ℝ) * h (2*(j:ℝ))) := by
    simp_rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rcases hσ with rfl|rfl
    · simp
    · rw [← (Equiv.neg ℤ).tsum_eq]
      simp [hc]
  rw [h₁, ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)) hs]
  have hinj : Function.Injective fun k : ℕ => (k:ℤ)+1 := fun k k' hk => by simpa using hk
  refine (Eq.trans (tsum_congr fun k => ?_) (hinj.tsum_eq ?_)).symm
  · simp
  · intro j hj
    have : 0 < j := by
      by_contra! hj'
      refine hj ?_
      have : (j:ℝ) ≤ 0 := by exact_mod_cast hj'
      simp only [hn _ (by linarith : 2*(j:ℝ) ≤ 0), mul_zero, ENNReal.ofReal_zero]
    exact ⟨(j-1).toNat, by simp only; omega⟩

/-! ### The multiples of p among the displacements -/

/-- Homogeneity of H in (3). -/
theorem pairingH_scale {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ) (α r x y z : ℝ) :
    pairingH F α r x y (c*z) = c * pairingH F α r (x/c) (y/c) z := by
  have e₁ : (z+y/c-x/c)/(x/c) = (c*z+y-x)/x := by field_simp
  have e₂ : (z-y/c-x/c)/(x/c) = (c*z-y-x)/x := by field_simp
  have e₃ : α*(x/c+y/c-z)/(r*(x/c)) = α*(x+y-c*z)/(r*x) := by field_simp
  rw [pairingH, pairingH, e₁, e₂, e₃]
  field_simp

/-- The sum of H over the positive displacements divisible by p. -/
theorem pairingH_multiples (hp : 0 < p) (hx : 0 < x) (hy : 0 < y) (F : ℝ → ℝ) (α r : ℝ) :
    ∑' k : ℕ, (if (p:ℤ) ∣ (k:ℤ)+1 then pairingH F α r x y (2*((k:ℝ)+1)) else 0) =
      x*y*(pairingR F α r (x/p) (y/p)/p) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have hinj : Function.Injective fun k : ℕ => p*(k+1)-1 := fun k k' h => by
    have h₁ : 0 < p*(k+1) := by positivity
    have h₂ : 0 < p*(k'+1) := by positivity
    have : p*(k+1) = p*(k'+1) := by simp only at h; omega
    exact Nat.succ_injective (Nat.eq_of_mul_eq_mul_left hp this)
  have hcast (k : ℕ) : ((p*(k+1)-1 : ℕ):ℝ) + 1 = p*((k:ℝ)+1) := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ p*(k+1))]; push_cast; ring
  have hcast' (k : ℕ) : ((p*(k+1)-1 : ℕ):ℤ) + 1 = p*((k:ℤ)+1) := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ p*(k+1))]; push_cast; ring
  rw [← hinj.tsum_eq]
  · have h (k : ℕ) : (if (p:ℤ) ∣ ((p*(k+1)-1 : ℕ):ℤ)+1 then
        pairingH F α r x y (2*(((p*(k+1)-1 : ℕ):ℝ)+1)) else 0) =
        p * pairingH F α r (x/p) (y/p) (2*((k:ℝ)+1)) := by
      rw [ite_eq_left (by rw [hcast']; exact dvd_mul_right _ _), hcast, ← pairingH_scale hp']
      congr 1; ring
    simp_rw [h]
    rw [tsum_mul_left, pairingR]
    field_simp
  · intro k hk
    have hd : (p:ℤ) ∣ (k:ℤ)+1 := by
      by_contra h
      exact hk (ite_eq_right h)
    obtain ⟨m,hm⟩ : p ∣ k+1 := by exact_mod_cast hd
    have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
    refine ⟨m-1, ?_⟩
    simp only [Nat.sub_add_cancel hm0, ← hm, Nat.add_sub_cancel]

/-! ### One partner -/

/-- The share of R belonging to the centers with p ∣ i. -/
def chargeShare (p : ℕ) (F : ℝ → ℝ) (α r N : ℝ) (v w : ℕ) : ℝ :=
  if w.factorization p < v.factorization p then
    pairingR F α r (pairingX N v w/p) (pairingY N v w/p)/p
  else pairingR F α r (pairingX N v w) (pairingY N v w)/p

private theorem charge_hit_side (hσ : σ = 1 ∨ σ = -1) (hN : 0 < N) (hv : 0 < v)
    (i m : ℤ) (s : ℝ) :
    PairingHit N w m (pairingPoint N v i (σ*s)) ↔
      pairingX N v w*s ∈ Set.Icc (2*((σ*pairingIndex v w i m:ℤ):ℝ) - pairingY N v w)
        (2*((σ*pairingIndex v w i m:ℤ):ℝ) + pairingY N v w) := by
  rw [pairing_hit_iff hN hv]
  rcases hσ with rfl|rfl
  · simp
  · push_cast
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

/-- Sum over the centers with p ∣ i and all lifts of one partner. -/
theorem charge_partner_selected (hp : p.Prime) (hpv : p ∣ v) (hσ : σ = 1 ∨ σ = -1)
    (hN : 0 < N) (hv : 0 < v) (hw : 0 < w) (hF : PairingProfile F α)
    (hq : PairingInverse F q α) (hr : 0 < r) (hr' : r ≤ 2) :
    ∑ i ∈ (Finset.range v).filter (p ∣ ·), ∑' m : ℤ, volume (pairingPartner N q r σ v w i m) =
      ENNReal.ofReal (v/(N*α) * chargeShare p F α r N v w) := by
  obtain ⟨hx,hy⟩ := pairing_xy_pos hN hv hw
  have hα := hF.pos
  have hg : (0:ℝ) < v.gcd w := by exact_mod_cast Nat.gcd_pos_of_pos_left w hv
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hpos : 0 < α*pairingX N v w := mul_pos hα hx
  have hyv : pairingY N v w = v/(N*v.gcd w) := rfl
  have hvol (i : ℕ) (m : ℤ) : volume (pairingPartner N q r σ v w i m) = ENNReal.ofReal
      (pairingH F α r (pairingX N v w) (pairingY N v w)
        (2*((σ*pairingIndex v w i m:ℤ):ℝ))/(α*pairingX N v w)) := by
    rw [← pairing_volume hF hq hx hr]
    congr 1
    ext b
    simp only [pairingPartner, pairingAllowed, pairingOutside, pairingInside, Set.mem_ofPred_eq,
      charge_hit_side hσ hN hv]
  simp_rw [hvol]
  rw [charge_tsum hv w _ fun j => ENNReal.ofReal (pairingH F α r (pairingX N v w)
    (pairingY N v w) (2*((σ*j:ℤ):ℝ))/(α*pairingX N v w))]
  have line (c : ℤ → ℕ) (hc : ∀ j, c (-j) = c j) := charge_line
    (h := fun z => pairingH F α r (pairingX N v w) (pairingY N v w) z/(α*pairingX N v w))
    (D := 3*pairingX N v w + pairingY N v w) hσ hc
    (fun z => div_nonneg (pairingH_nonneg hx) hpos.le)
    (fun z hz => by rw [pairingH_of_nonpos hF hx hy hr hr' hz, zero_div])
    (fun z hz => by rw [pairingH_of_large hF hx hz, zero_div])
  rcases lt_or_ge (w.factorization p) (v.factorization p) with h|h
  · simp_rw [charge_count_gt hp hv hw h]
    rw [line (fun j => if (p:ℤ) ∣ j then v.gcd w else 0) (fun j => by simp only [dvd_neg]),
      chargeShare, ite_eq_left h]
    congr 1
    have e (k : ℕ) : ((if (p:ℤ) ∣ (k:ℤ)+1 then v.gcd w else 0 : ℕ):ℝ) *
        (pairingH F α r (pairingX N v w) (pairingY N v w) (2*((k:ℝ)+1))/(α*pairingX N v w)) =
        v.gcd w/(α*pairingX N v w) * (if (p:ℤ) ∣ (k:ℤ)+1 then
          pairingH F α r (pairingX N v w) (pairingY N v w) (2*((k:ℝ)+1)) else 0) := by
      split_ifs
      · ring
      · simp
    simp_rw [e]
    rw [tsum_mul_left, pairingH_multiples hp.pos hx hy, hyv]
    field_simp
  · obtain ⟨⟨k,hk⟩,-⟩ := charge_valuation_le hp hv hw hpv h
    have hk' : ((v.gcd w/p : ℕ):ℝ) = v.gcd w/p := Nat.cast_div ⟨k,hk⟩ hp'.ne'
    simp_rw [charge_count_le hp hv hw hpv h]
    rw [line (fun _ => v.gcd w/p) (fun _ => rfl), chargeShare, ite_eq_right (not_lt.mpr h)]
    congr 1
    rw [tsum_mul_left, tsum_div_const, hk', pairingR]
    rw [hyv]
    field_simp

/-- Sum over the centers with p ∤ i and all lifts of one partner. -/
theorem charge_partner_unselected (hp : p.Prime) (hpv : p ∣ v) (hσ : σ = 1 ∨ σ = -1)
    (hN : 0 < N) (hv : 0 < v) (hw : 0 < w) (hF : PairingProfile F α)
    (hq : PairingInverse F q α) (hr : 0 < r) (hr' : r ≤ 2) :
    ∑ i ∈ (Finset.range v).filter (¬ p ∣ ·), ∑' m : ℤ,
        volume (pairingPartner N q r σ v w i m) =
      ENNReal.ofReal (v/(N*α) * (pairingR F α r (pairingX N v w) (pairingY N v w) -
        chargeShare p F α r N v w)) := by
  have h := pairing_partner_total hσ hN hv hw hF hq hr hr'
  have hs : 0 ≤ v/(N*α) * chargeShare p F α r N v w := by
    obtain ⟨hx,hy⟩ := pairing_xy_pos hN hv hw
    have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
    refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (mul_pos hN hF.pos).le) ?_
    unfold chargeShare
    split_ifs
    · exact div_nonneg (pairingR_nonneg (div_pos hx hp') (div_pos hy hp')) hp'.le
    · exact div_nonneg (pairingR_nonneg hx hy) hp'.le
  rw [← Finset.sum_filter_add_sum_filter_not _ (p ∣ ·),
    charge_partner_selected hp hpv hσ hN hv hw hF hq hr hr'] at h
  rw [mul_sub, ENNReal.ofReal_sub _ hs, ← h, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]

/-- The selected share is nonnegative and at most R. -/
theorem chargeShare_range (hp : p.Prime) (hpv : p ∣ v) (hN : 0 < N) (hv : 0 < v) (hw : 0 < w)
    (hF : PairingProfile F α) (hr : 0 < r) (hr' : r ≤ 2) :
    0 ≤ chargeShare p F α r N v w ∧
      chargeShare p F α r N v w ≤ pairingR F α r (pairingX N v w) (pairingY N v w) := by
  obtain ⟨hx,hy⟩ := pairing_xy_pos hN hv hw
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hv' : (0:ℝ) < v := by exact_mod_cast hv
  constructor
  · unfold chargeShare
    split_ifs
    · exact div_nonneg (pairingR_nonneg (div_pos hx hp') (div_pos hy hp')) hp'.le
    · exact div_nonneg (pairingR_nonneg hx hy) hp'.le
  · have h := pairing_partner_total (Or.inl rfl) hN hv hw hF hF.inverse hr hr'
    rw [← Finset.sum_filter_add_sum_filter_not _ (p ∣ ·),
      charge_partner_selected hp hpv (Or.inl rfl) hN hv hw hF hF.inverse hr hr'] at h
    have hc : 0 < v/(N*α) := div_pos hv' (mul_pos hN hF.pos)
    have := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hc.le (pairingR_nonneg hx hy))).mp (le_self_add.trans_eq h)
    exact le_of_mul_le_mul_left this hc

end LonelyRunner.Gain55
