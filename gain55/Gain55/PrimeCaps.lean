module

public import Gain55.PrimeShift
public import Gain55.WeightedDivisibility
public import Gain55.ProfileData

@[expose] public section

/-!
Section 5 for primes p ≥ 11: the upper bound on S_Q from a symmetric kernel with the two
bounds (18), and the cap (19) on the weighted mass of multiples of p^(k+1).
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {p : ℕ}

/-- The two kernel bounds (18) at a prime p, with multiplier κ. -/
structure ShiftCaps (K : ℝ → ℝ → ℝ) (p : ℕ) (κ u d : ℝ) : Prop where
  first : ∀ x y, 0 < x → 0 < y → K x y ≤ u
  second : ∀ x y, 0 < x → 0 < y → K x y + κ*shiftKernel p x y ≤ d

theorem pairing_pos (hn : 0 < n) {v w : ℕ} (hv : 0 < v) (hw : 0 < w) :
    0 < pairingX n v w ∧ 0 < pairingY n v w := by
  have : 0 < v.gcd w := Nat.gcd_pos_of_pos_left _ hv
  unfold pairingX pairingY
  constructor <;> positivity

/-- The regular shift sum from a symmetric test. Pairs outside W² cost at most u. -/
theorem Almost.regularShift_le (H : Almost n V) (k : ℕ) {K : ℝ → ℝ → ℝ} {κ u d : ℝ}
    (hK : ShiftCaps K p κ u d) :
    kernelSum n K V V + κ*regularShift n V p k ≤
      u*1.055^2 + (d-u)*(fracN n (exc (p^(k+1)) V))^2 + (u-d)*(fracN n (exc (p^k) V))^2 := by
  set W := exc (p^(k+1)) V
  have hW : W ⊆ V := filter_subset _ _
  have hn := H.nz
  let T (v w : ℕ) := K (pairingX n v w) (pairingY n v w)
  let R (v w : ℕ) := shiftKernel p (pairingX n v w) (pairingY n v w)
  have hT (v) (hv : v ∈ V) (w) (hw : w ∈ V) : T v w ≤ u :=
    hK.first _ _ (pairing_pos hn (H.pos v hv) (H.pos w hw)).1
      (pairing_pos hn (H.pos v hv) (H.pos w hw)).2
  -- enlarge W² to V²
  have h₁ : (∑ v ∈ V, ∑ w ∈ V, T v w) ≤
      (∑ v ∈ W, ∑ w ∈ W, T v w) + u*((V.card:ℝ)^2 - (W.card:ℝ)^2) := by
    have h := sum_le_sum_of_subset_of_nonneg (f := fun q : ℕ × ℕ => u - T q.1 q.2)
      (product_subset_product hW hW) (t := V ×ˢ V) fun q hq _ => sub_nonneg.mpr
        (hT _ (mem_product.mp hq).1 _ (mem_product.mp hq).2)
    simp only [sum_sub_distrib, sum_product, sum_const, card_product, nsmul_eq_mul] at h
    push_cast at h
    linarith
  -- pairs inside W
  have h₂ : (∑ v ∈ W, ∑ w ∈ W, T v w) ≤
      ∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then d - κ*R v w else u := by
    refine sum_le_sum fun v hv => sum_le_sum fun w hw => ?_
    have hq := pairing_pos hn (H.pos v (hW hv)) (H.pos w (hW hw))
    split_ifs
    · linarith [hK.second _ _ hq.1 hq.2]
    · exact hT v (hW hv) w (hW hw)
  rw [sum_exceptional] at h₂
  have h₃ : (∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then d - κ*R v w else 0) =
      d*(W.card:ℝ)^2 - d*((exc (p^k) V).card:ℝ)^2 -
        κ*∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then R v w else 0 := by
    have hd := sum_exceptional V p k (fun _ _ => d) d
    simp only [ite_self, sum_const, nsmul_eq_mul] at hd
    rw [show d*(W.card:ℝ)^2 = W.card*(W.card*d) by ring, hd, add_sub_cancel_right, mul_sum,
      ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun w _ => by split_ifs <;> ring
  have hm : (V.card:ℝ) = 1.055*n := by
    have := H.mass
    rwa [fracN, div_eq_iff hn.ne'] at this
  have hfin : (∑ v ∈ V, ∑ w ∈ V, T v w) +
      κ*(∑ v ∈ W, ∑ w ∈ W, if p^k ∣ v ∨ p^k ∣ w then R v w else 0) ≤
      u*(1.055*n)^2 + (d-u)*(W.card:ℝ)^2 + (u-d)*((exc (p^k) V).card:ℝ)^2 := by
    rw [← hm]; linarith
  have h := div_le_div_of_nonneg_right hfin (sq_nonneg n)
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · unfold kernelSum regularShift; ring
  · unfold fracN; field_simp

/-- The bound S_Q ≤ a² + ρ_p(q) for a kernel that satisfies (5) and (18). -/
theorem Almost.shift_capped (H : Almost n V) (hp : p.Prime) {k : ℕ} {K : ℝ → ℝ → ℝ}
    {κ u d : ℝ} (hκ : 0 < κ) (hK : ShiftCaps K p κ u d)
    (h5 : 1 - pairingAllowance ≤ kernelSum n K V V) (hk : fracN n (exc (p^k) V) ≤ 0.063) :
    S n V p (k+1) ≤ (fracN n (exc (p^(k+1)) V))^2 +
      ((u*1.055^2 - 1 + pairingAllowance + (d-u)*(fracN n (exc (p^(k+1)) V))^2 +
        max 0 (u-d)*0.063^2)/κ + 0.063^2/((p:ℝ)-1)) := by
  have hz : 0 ≤ fracN n (exc (p^k) V) := div_nonneg (Nat.cast_nonneg _) H.nz.le
  have hz' : (fracN n (exc (p^k) V))^2 ≤ 0.063^2 := pow_le_pow_left₀ hz hk 2
  have hp1 : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have h₁ := H.shift_regular hp k
  have h₂ := H.regularShift_le (p := p) k hK
  have h₃ := div_le_div_of_nonneg_right hz' hp1.le
  have h₄ : (u-d)*(fracN n (exc (p^k) V))^2 ≤ max 0 (u-d)*0.063^2 :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 _) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hz' (le_max_left _ _))
  have h₅ : regularShift n V p k ≤ (u*1.055^2 - 1 + pairingAllowance +
      (d-u)*(fracN n (exc (p^(k+1)) V))^2 + max 0 (u-d)*0.063^2)/κ := by
    rw [le_div_iff₀ hκ]; linarith
  linarith

/-- The scalar argument for (19), with ρ(q) = c₀ + c₁(μ-q)². -/
theorem weighted_cap_scalar {q C J J₁ δ c₀ c₁ t q₀ q₁ : ℝ}
    (hq : 0 ≤ q) (hqe : q ≤ q₁) (hJ : J ≤ J₁) (hδ : δ ≤ 0.00000000000001) (ht : 1/4 ≤ t)
    (hc : -1 ≤ c₁) (hc' : 2*1.055*c₁ ≤ 1/4 - 2*0.055)
    (h₁ : q - (q-0.055)^2 - (c₀ + c₁*(1.055-q)^2) ≤ 2*0.055 + 2*δ)
    (h₂ : q - (q-0.055)^2 - (c₀ + c₁*(1.055-q)^2) ≤ min (2*C+2*J) (C+2*J+t*q) + 4*δ)
    (hg₀ : 2*0.055 + 0.000001 < q₀ - (q₀-0.055)^2 - (c₀ + c₁*(1.055-q₀)^2))
    (hg₁ : 2*0.055 + 0.000001 < q₁ - (q₁-0.055)^2 - (c₀ + c₁*(1.055-q₁)^2)) :
    q - C ≤ min (q₀ - 0.055 + J₁) (q₀ - 2*0.055 + 2*J₁ + t*q₀) := by
  have hq₀ : q ≤ q₀ := by
    by_contra! h
    -- concavity on [q₀,q₁]
    have hs : 0 < q₁ - q₀ := by linarith
    have h : (q₁-q)*(q₀ - (q₀-0.055)^2 - (c₀ + c₁*(1.055-q₀)^2)) +
        (q-q₀)*(q₁ - (q₁-0.055)^2 - (c₀ + c₁*(1.055-q₁)^2)) ≤
        (q₁-q₀)*(q - (q-0.055)^2 - (c₀ + c₁*(1.055-q)^2)) := by
      have : 0 ≤ (1+c₁)*((q₁-q)*(q-q₀)*(q₁-q₀)) := by
        have := sub_nonneg.mpr hqe
        have := sub_pos.mpr h
        have : 0 ≤ 1+c₁ := by linarith
        positivity
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hg₀.le (sub_nonneg.mpr hqe),
      mul_lt_mul_of_pos_left hg₁ (sub_pos.mpr ‹q₀ < q›), mul_le_mul_of_nonneg_left h₁ hs.le]
  have hd := sub_nonneg.mpr hq₀
  refine le_min ?_ ?_
  · have h := h₂.trans (add_le_add_left (min_le_left _ _) _)
    have hm : 0 ≤ (q₀-q)*(1 + (q₀+q-2*0.055) - c₁*(2*1.055-q₀-q)) := by
      refine mul_nonneg hd ?_
      rcases le_total c₁ 0 with h0|h0
      · nlinarith
      · nlinarith
    nlinarith
  · have h := h₂.trans (add_le_add_left (min_le_right _ _) _)
    have hm : 0 ≤ (q₀-q)*(t + (q₀+q-2*0.055) - c₁*(2*1.055-q₀-q)) := by
      refine mul_nonneg hd ?_
      rcases le_total c₁ 0 with h0|h0
      · nlinarith
      · nlinarith
    nlinarith

/-! ### The caps α_p of (19) -/

/-- The lower end q₀ of the excluded interval for the mass of multiples of p^(k+1), in
millionths for p ≤ 47. -/
def largeEnd (p : ℕ) : ℝ :=
  match p with
  | 11 => 0.148848 | 13 => 0.143229 | 17 => 0.136018 | 19 => 0.135345
  | 23 => 0.130886 | 29 => 0.127483 | 31 => 0.126554 | 37 => 0.124475
  | 41 => 0.123307 | 43 => 0.122845 | 47 => 0.122044
  | p => 0.1136 + 1/p

/-- Display (19) on a strip J ≤ J₁. -/
def largeCap (p : ℕ) (J₁ : ℝ) : ℝ :=
  min (largeEnd p - 0.055 + J₁)
    (largeEnd p - 2*0.055 + 2*J₁ + p/(4*((p:ℝ)-1))*largeEnd p)

/-- The kernel K⁺ of a table and the two bounds (18), in millionths. -/
def LargeTable.Bounds (t : LargeTable) : Prop :=
  ShiftCaps (kernelKPlus (tableProfile t.F)) t.p (t.k/1000000) (t.u/1000000) (t.d/1000000)

private theorem quarter_le (hp : p.Prime) : 1/4 ≤ (p:ℝ)/(4*((p:ℝ)-1)) := by
  have hp1 : (0:ℝ) < (p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith

/-- The steps from an upper bound on S_Q to (19). -/
theorem Almost.cap_of_shift (H : Almost n V) (hp : p.Prime) (k : ℕ) {J₁ c₀ c₁ q₀ : ℝ}
    (hJ : J n V ≤ J₁) (hq : fracN n (mult (p^(k+1)) V) ≤ 0.118 + 1/p)
    (hS : S n V p (k+1) ≤ (fracN n (exc (p^(k+1)) V))^2 +
      (c₀ + c₁*(fracN n (exc (p^(k+1)) V))^2))
    (hc : -1 ≤ c₁) (hc' : 2*1.055*c₁ ≤ 1/4 - 2*0.055)
    (hg₀ : 2*0.055 + 0.000001 < q₀ - (q₀-0.055)^2 - (c₀ + c₁*(1.055-q₀)^2))
    (hg₁ : 2*0.055 + 0.000001 < (0.118+1/(p:ℝ)) - ((0.118+1/(p:ℝ))-0.055)^2 -
      (c₀ + c₁*(1.055-(0.118+1/(p:ℝ)))^2)) :
    fracN n (mult (p^(k+1)) V) - charge n V (mult (p^(k+1)) V) ≤
      min (q₀ - 0.055 + J₁) (q₀ - 2*0.055 + 2*J₁ + p/(4*((p:ℝ)-1))*q₀) := by
  have hm : fracN n (exc (p^(k+1)) V) = 1.055 - fracN n (mult (p^(k+1)) V) := by
    linarith [split_frac n (p^(k+1)) V, H.mass]
  have hlo := H.shift_lower hp k
  have hre := H.shift_retained hp k
  have hex := (le_max_left 0 _).trans (H.mult_excess (mult (p^(k+1)) V))
  simp only at hre
  rw [hm] at hlo hre hS
  set q := fracN n (mult (p^(k+1)) V)
  refine weighted_cap_scalar (div_nonneg (Nat.cast_nonneg _) H.nz.le) hq hJ H.loss
    (quarter_le hp) hc hc' ?_ ?_ hg₀ hg₁
  · linarith
  · rw [show (p:ℝ)/(4*((p:ℝ)-1))*q = p*q/(4*((p:ℝ)-1)) by ring]
    linarith

/-- Display (19) for p ≥ 53. Only (8) is used. -/
theorem Almost.cap_far (H : Almost n V) (hp : p.Prime) (h53 : 53 ≤ p) (k : ℕ) {J₁ : ℝ}
    (hJ : J n V ≤ J₁) (hq : fracN n (mult (p^(k+1)) V) ≤ 0.118 + 1/p) :
    fracN n (mult (p^(k+1)) V) - charge n V (mult (p^(k+1)) V) ≤ largeCap p J₁ := by
  have hp' : (53:ℝ) ≤ p := by exact_mod_cast h53
  have hp1 : (0:ℝ) < (p:ℝ)-1 := by linarith
  have he : largeEnd p = 0.1136 + 1/p := by
    unfold largeEnd
    split <;> first | rfl | omega
  have hinv : 1/((p:ℝ)-1) ≤ 1/52 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hi0 : 0 ≤ 1/((p:ℝ)-1) := by positivity
  have hgen (τ : ℝ) : (0.055+τ+1/(p:ℝ)) - ((0.055+τ+1/(p:ℝ))-0.055)^2 -
      (0 + 1/((p:ℝ)-1)*(1.055-(0.055+τ+1/(p:ℝ)))^2) = 0.055 + τ - τ^2*(1+1/((p:ℝ)-1)) := by
    field_simp
    ring
  rw [largeCap, he]
  refine H.cap_of_shift hp k (c₀ := 0) (c₁ := 1/((p:ℝ)-1)) hJ hq ?_ (by linarith)
    (by linarith) ?_ ?_
  · refine (H.shift_upper hp k).trans_eq ?_
    field_simp
    ring
  · rw [show 0.1136+1/(p:ℝ) = 0.055+0.0586+1/p by norm_num, hgen]
    nlinarith
  · rw [show 0.118+1/(p:ℝ) = 0.055+0.063+1/p by norm_num, hgen]
    nlinarith

private theorem largeTables_ok : ∀ t ∈ largeTables, t.p.Prime ∧ 0 < t.k := by decide +kernel

/-- Display (19) for 11 ≤ p ≤ 47, from (5) and the kernel bounds (18) for its table. -/
theorem Almost.cap_table (H : Almost n V) {t : LargeTable} (ht : t ∈ largeTables)
    (hb : t.Bounds)
    (h5 : 1 - pairingAllowance ≤ kernelSum n (kernelKPlus (tableProfile t.F)) V V) (k : ℕ)
    {J₁ : ℝ} (hJ : J n V ≤ J₁) (hk : fracN n (exc (t.p^k) V) ≤ 0.063)
    (hq : fracN n (mult (t.p^(k+1)) V) ≤ 0.118 + 1/t.p) :
    fracN n (mult (t.p^(k+1)) V) - charge n V (mult (t.p^(k+1)) V) ≤ largeCap t.p J₁ := by
  obtain ⟨hp, hk0⟩ := largeTables_ok t ht
  have hκ : 0 < (t.k:ℝ)/1000000 := by positivity
  have hS := H.shift_capped hp hκ hb h5 hk
  rw [show ∀ a b c d e f : ℝ, a + ((b + c*a + d)/e + f) = a + (((b+d)/e+f) + c/e*a) by
    intros; ring] at hS
  unfold largeCap
  simp only [largeTables, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  · refine H.cap_of_shift hp k hJ hq hS ?_ ?_ ?_ ?_ <;>
    norm_num [large11, large13, large17, large19, large23, large29, large31, large37,
      large41, large43, large47, largeEnd, pairingAllowance]

/-- The caps (19) at every prime p ≥ 11, for the exponent of p in the common factor G. -/
theorem Almost.large_prime_cap (H : Almost n V) {G : ℕ} (HG : Core n V G) (hp : p.Prime)
    (h11 : 11 ≤ p) {J₁ : ℝ} (hJ : J n V ≤ J₁) (hb : ∀ t ∈ largeTables, t.Bounds)
    (h5 : ∀ t ∈ largeTables,
      1 - pairingAllowance ≤ kernelSum n (kernelKPlus (tableProfile t.F)) V V) :
    ∃ k : ℕ, p^k ∣ G ∧
      fracN n (mult (p^(k+1)) V) - charge n V (mult (p^(k+1)) V) ≤ largeCap p J₁ := by
  obtain ⟨k, hd, hk, hk'⟩ := HG.maximal p hp
  have hq := (H.dichotomy hp (Nat.succ_pos k)).resolve_left (not_le.mpr hk')
  rw [add_comm] at hq
  refine ⟨k, hd, ?_⟩
  by_cases h53 : 53 ≤ p
  · exact H.cap_far hp h53 k hJ hq.le
  have hmem : ∃ t ∈ largeTables, t.p = p := by
    interval_cases p <;> first | decide +kernel | (exfalso; revert hp; decide)
  obtain ⟨t, ht, rfl⟩ := hmem
  exact H.cap_table ht (hb t ht) (h5 t ht) k hJ hk hq.le

end LonelyRunner.Gain55
