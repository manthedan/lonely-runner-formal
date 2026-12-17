module

public import Gain55.ChargeCenter

@[expose] public section

/-!
The joint row of one primary speed divisible by p (§5). The profile B is used at the centers
with p ∣ i with multiplier p, and the profile E at the others with multiplier p/(p-1).
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

variable {N β ε r : ℝ} {B E qB qE : ℝ → ℝ} {V : Finset ℕ} {p v w : ℕ} {σ : ℤ}

/-- The multiplier of the center i/v. -/
def jointMult (p i : ℕ) : ℝ := if p ∣ i then p else p/((p:ℝ)-1)

/-- The profile mass at the center i/v. -/
def jointMass (p : ℕ) (β ε : ℝ) (i : ℕ) : ℝ := if p ∣ i then β else ε

/-- The profile at the center i/v. -/
def jointProfile (p : ℕ) (B E : ℝ → ℝ) (i : ℕ) : ℝ → ℝ := if p ∣ i then B else E

/-- The relative increase H of the charge in (15). -/
def jointH (p : ℕ) (β ε : ℝ) : ℝ := max 0 (max (p*β-1) (p*ε/((p:ℝ)-1)-1))

/-- The row entry at a primary speed divisible by p. -/
def jointEntry (p : ℕ) (B E : ℝ → ℝ) (β ε r N : ℝ) (v w : ℕ) : ℝ :=
  if v.factorization p > w.factorization p then
    jointRz p B E β ε r (pairingX N v w) (pairingY N v w)
  else jointRo B E β ε r (pairingX N v w) (pairingY N v w)

theorem jointH_nonneg (p : ℕ) (β ε : ℝ) : 0 ≤ jointH p β ε := le_max_left _ _

theorem jointProfile_valid (hB : PairingProfile B β) (hE : PairingProfile E ε) (p i : ℕ) :
    PairingProfile (jointProfile p B E i) (jointMass p β ε i) := by
  unfold jointProfile jointMass
  split_ifs
  · exact hB
  · exact hE

theorem jointMult_pos (hp : p.Prime) (i : ℕ) : 0 < jointMult p i := by
  have : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold jointMult
  split_ifs
  · linarith
  · exact div_pos (by linarith) (by linarith)

/-- Multiplier times mass is at most 1 + H at every center. -/
theorem jointMult_mass_le (p : ℕ) (β ε : ℝ) (i : ℕ) :
    jointMult p i * jointMass p β ε i ≤ 1 + jointH p β ε := by
  have h₁ := le_max_left (p*β-1) (p*ε/((p:ℝ)-1)-1)
  have h₂ := le_max_right (p*β-1) (p*ε/((p:ℝ)-1)-1)
  have h := le_max_right 0 (max (p*β-1) (p*ε/((p:ℝ)-1)-1))
  unfold jointMult jointMass jointH
  split_ifs
  · linarith
  · rw [div_mul_eq_mul_div]; linarith

/-- The centers with p ∣ i are a fraction 1/p of all centers. -/
theorem charge_card_selected (hp : p.Prime) (hv : 0 < v) (hpv : p ∣ v) :
    (((range v).filter (p ∣ ·)).card:ℝ) = v/p ∧
      (((range v).filter (¬ p ∣ ·)).card:ℝ) = v - v/p := by
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have h := charge_count_le hp hv hv hpv le_rfl 0
  have e : ((range v).filter (p ∣ ·)).filter
      (fun i : ℕ => ((v/v.gcd v : ℕ):ℤ) ∣ 0 + i*((v/v.gcd v : ℕ):ℤ)) =
        (range v).filter (p ∣ ·) :=
    filter_true_of_mem fun i _ => ⟨i, by ring⟩
  rw [e, Nat.gcd_self] at h
  have h₁ : (((range v).filter (p ∣ ·)).card:ℝ) = v/p := by rw [h, Nat.cast_div hpv hp']
  refine ⟨h₁, ?_⟩
  have h₂ := card_filter_add_card_filter_not (s := range v) (p ∣ ·)
  rw [card_range] at h₂
  have : (((range v).filter (p ∣ ·)).card:ℝ) + ((range v).filter (¬ p ∣ ·)).card = v := by
    exact_mod_cast h₂
  linarith

private theorem joint_sum_split (f g : ℕ → ℝ) (c₁ c₂ : ℝ)
    (h₁ : ∀ i, p ∣ i → f i = c₁ * g i) (h₂ : ∀ i, ¬ p ∣ i → f i = c₂ * g i) :
    ∑ i ∈ range v, f i = c₁ * ∑ i ∈ (range v).filter (p ∣ ·), g i +
      c₂ * ∑ i ∈ (range v).filter (¬ p ∣ ·), g i := by
  rw [← sum_filter_add_sum_filter_not _ (p ∣ ·), mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun i hi => h₁ i (mem_filter.mp hi).2)
    (sum_congr rfl fun i hi => h₂ i (mem_filter.mp hi).2)

/-- The two shares combine to the joint row entry. -/
private theorem joint_entry_eq (hp : p.Prime) (N : ℝ) :
    p * chargeShare p B β r N v w + p/((p:ℝ)-1) *
      (pairingR E ε r (pairingX N v w) (pairingY N v w) - chargeShare p E ε r N v w) =
        jointEntry p B E β ε r N v w := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h₀ : (p:ℝ) ≠ 0 := by linarith
  have h₁ : (p:ℝ)-1 ≠ 0 := by linarith
  unfold jointEntry chargeShare jointRz jointRo
  simp only [gt_iff_lt]
  split_ifs <;> field_simp

/-- One traversal of all primary intervals of v, with the multipliers of §5. -/
private theorem joint_traverse (hσ : σ = 1 ∨ σ = -1) (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u)
    (hv : v ∈ V) (hp : p.Prime) (hpv : p ∣ v)
    (hB : PairingProfile B β) (hE : PairingProfile E ε)
    (hr : 0 < r) (hr' : r ≤ 2) (P : ℤ → ℝ → Prop)
    (hP : ∀ (q : ℝ → ℝ) (i : ℤ) (b : ℝ), 0 < q b → ¬ P i (pairingPoint N v i (σ*(1-r*b))) →
      ∀ w ∈ V.erase v, ∀ m, PairingHit N w m (pairingPoint N v i (σ*(1+q b))) →
        ¬ PairingHit N w m (pairingPoint N v i (σ*(1-r*b)))) :
    (β+ε)/N ≤ ∑ i ∈ range v, jointMult p i * jointMass p β ε i/(N*v) * chargePaid N v i r σ P +
      (∑ w ∈ V.erase v, jointEntry p B E β ε r N v w)/N^2 +
      ∑ i ∈ range v, jointMult p i * jointMass p β ε i/(N*v) * chargeCenter N V v i
        (pairingInv (jointProfile p B E i) (jointMass p β ε i)) r σ P := by
  have hN' : 0 < N := by linarith
  have hv₀ := hV v hv
  have hv' : (0:ℝ) < v := by exact_mod_cast hv₀
  have hp₁ : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp₀ : (0:ℝ) < p := by linarith
  have hp₂ : 0 < (p:ℝ)-1 := by linarith
  have hβ := hB.pos
  have hε := hE.pos
  have hpos (w) (hw : w ∈ V.erase v) : 0 < w := hV w (mem_of_mem_erase hw)
  have h₁ := charge_class_row hσ hN hV hv hB hB.inverse P (hP _)
    ((range v).filter (p ∣ ·)) (fun w => v/(N*β) * chargeShare p B β r N v w)
    (fun w hw => mul_nonneg (by positivity)
      (chargeShare_range hp hpv hN' hv₀ (hpos w hw) hB hr hr').1)
    (fun w hw => charge_partner_selected hp hpv hσ hN' hv₀ (hpos w hw) hB hB.inverse hr hr')
  have h₂ := charge_class_row hσ hN hV hv hE hE.inverse P (hP _)
    ((range v).filter (¬ p ∣ ·)) (fun w => v/(N*ε) *
      (pairingR E ε r (pairingX N v w) (pairingY N v w) - chargeShare p E ε r N v w))
    (fun w hw => mul_nonneg (by positivity)
      (sub_nonneg.mpr (chargeShare_range hp hpv hN' hv₀ (hpos w hw) hE hr hr').2))
    (fun w hw => charge_partner_unselected hp hpv hσ hN' hv₀ (hpos w hw) hE hE.inverse hr hr')
  rw [(charge_card_selected hp hv₀ hpv).1] at h₁
  rw [(charge_card_selected hp hv₀ hpv).2] at h₂
  have h₁ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ p*β/(N*v))
  have h₂ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ p/((p:ℝ)-1)*ε/(N*v))
  rw [joint_sum_split (p := p) (v := v) _ (fun i => chargePaid N v i r σ P)
      (p*β/(N*v)) (p/((p:ℝ)-1)*ε/(N*v))
      (fun i hi => by simp only [jointMult, jointMass, ite_eq_left hi])
      (fun i hi => by simp only [jointMult, jointMass, ite_eq_right hi])]
  rw [← sum_filter_add_sum_filter_not (range v) (p ∣ ·) (fun i => jointMult p i *
    jointMass p β ε i/(N*v) * chargeCenter N V v i _ r σ P)]
  have e₁ : ∑ i ∈ (range v).filter (p ∣ ·), jointMult p i * jointMass p β ε i/(N*v) *
      chargeCenter N V v i (pairingInv (jointProfile p B E i) (jointMass p β ε i)) r σ P =
      p*β/(N*v) * ∑ i ∈ (range v).filter (p ∣ ·),
        chargeCenter N V v i (pairingInv B β) r σ P := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [jointMult, jointMass, jointProfile, ite_eq_left (mem_filter.mp hi).2]
  have e₂ : ∑ i ∈ (range v).filter (¬ p ∣ ·), jointMult p i * jointMass p β ε i/(N*v) *
      chargeCenter N V v i (pairingInv (jointProfile p B E i) (jointMass p β ε i)) r σ P =
      p/((p:ℝ)-1)*ε/(N*v) * ∑ i ∈ (range v).filter (¬ p ∣ ·),
        chargeCenter N V v i (pairingInv E ε) r σ P := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    simp only [jointMult, jointMass, jointProfile, ite_eq_right (mem_filter.mp hi).2]
  rw [e₁, e₂]
  have e₃ : (∑ w ∈ V.erase v, jointEntry p B E β ε r N v w)/N^2 =
      p*β/(N*v) * ∑ w ∈ V.erase v, v/(N*β) * chargeShare p B β r N v w +
      p/((p:ℝ)-1)*ε/(N*v) * ∑ w ∈ V.erase v, v/(N*ε) *
        (pairingR E ε r (pairingX N v w) (pairingY N v w) - chargeShare p E ε r N v w) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun w _ => ?_
    rw [← joint_entry_eq hp]
    field_simp
  have e₄ : (β+ε)/N = p*β/(N*v) * (v/p) + p/((p:ℝ)-1)*ε/(N*v) * (v - v/p) := by field_simp
  rw [e₃, e₄]
  linarith

/-- The charge of v with multipliers is at most 1 + H times the original charge. -/
private theorem joint_charge_le (hN : 1 < N) (hv : 0 < v) {P : ℤ → ℝ → Prop}
    (hP : PairingPeriodic v P) (p : ℕ) (β ε : ℝ) :
    ∑ i ∈ range v, jointMult p i * jointMass p β ε i * chargeHit N v P i ≤
      (1 + jointH p β ε) * pairingCharge N v P := by
  rw [← chargeHit_sum hN hv hP, mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (jointMult_mass_le p β ε i)
    chargeHit_nonneg

/-- The joint row of one speed of 𝒜 for r = 2, paying c_v^→. -/
theorem joint_row_later (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u) (hv : v ∈ V) (hp : p.Prime)
    (hpv : p ∣ v) (hB : PairingProfile B β) (hE : PairingProfile E ε) :
    (β+ε)/N ≤ (1 + jointH p β ε) * pairingCharge N v (pairingPaidLater N V v) +
      (∑ w ∈ V.erase v, jointEntry p B E β ε 2 N v w)/N^2 +
      ∑ i ∈ range v, jointMult p i * jointMass p β ε i/(N*v) * chargeCenter N V v i
        (pairingInv (jointProfile p B E i) (jointMass p β ε i)) 2 1 (pairingPaidLater N V v) := by
  have hN' : 0 < N := by linarith
  have hv' : (0:ℝ) < v := by exact_mod_cast hV v hv
  have h := joint_traverse (Or.inl rfl) hN hV hv hp hpv hB hE two_pos le_rfl
    (pairingPaidLater N V v) (fun q i b ha hp w hw m hm hm' => by
      refine hp ⟨w, mem_of_mem_erase hw, ne_of_mem_erase hw, m, hm', Or.inl ?_⟩
      have hw' : (0:ℝ) < w := by exact_mod_cast hV w (mem_of_mem_erase hw)
      have h₁ : pairingPoint N v i 1 < pairingPoint N v i (((1:ℤ):ℝ)*(1+q b)) := by
        unfold pairingPoint
        push_cast
        gcongr
        linarith
      refine h₁.trans_le ((le_div_iff₀ hw').mpr ?_)
      linarith [(abs_le.mp hm).2])
  have hc := joint_charge_le (by linarith : 1 < N) (hV v hv)
    (pairingPaidLater_periodic N hV (hV v hv)) p β ε
  have e : ∑ i ∈ range v, jointMult p i * jointMass p β ε i/(N*v) *
      chargePaid N v i 2 1 (pairingPaidLater N V v) =
      ∑ i ∈ range v, jointMult p i * jointMass p β ε i *
        chargeHit N v (pairingPaidLater N V v) i := by
    refine sum_congr rfl fun i _ => ?_
    rw [chargePaid_two hN' (hV v hv)]
    field_simp
  rw [e] at h
  linarith

/-- The joint row of one speed of 𝒜 for r = 1, paying c_v. -/
theorem joint_row_paid (hN : 2 < N) (hV : ∀ u ∈ V, 0 < u) (hv : v ∈ V) (hp : p.Prime)
    (hpv : p ∣ v) (hB : PairingProfile B β) (hE : PairingProfile E ε) :
    (β+ε)/N ≤ (1 + jointH p β ε) * pairingCharge N v (pairingPaid N V v) +
      (∑ w ∈ V.erase v, jointEntry p B E β ε 1 N v w)/N^2 +
      ∑ i ∈ range v, jointMult p i * jointMass p β ε i/(N*v) *
        ((chargeCenter N V v i (pairingInv (jointProfile p B E i) (jointMass p β ε i)) 1 1
            (pairingPaid N V v) +
          chargeCenter N V v i (pairingInv (jointProfile p B E i) (jointMass p β ε i)) 1 (-1)
            (pairingPaid N V v))/2) := by
  have hN' : 0 < N := by linarith
  have hv' : (0:ℝ) < v := by exact_mod_cast hV v hv
  have hP (σ : ℤ) (q : ℝ → ℝ) (i : ℤ) (b : ℝ) (_ : 0 < q b)
      (h : ¬ pairingPaid N V v i (pairingPoint N v i (σ*(1-1*b)))) (w) (hw : w ∈ V.erase v)
      (m : ℤ) (_ : PairingHit N w m (pairingPoint N v i (σ*(1+q b)))) :
      ¬ PairingHit N w m (pairingPoint N v i (σ*(1-1*b))) := fun hm =>
    h ⟨w, mem_of_mem_erase hw, ne_of_mem_erase hw, m, hm⟩
  have h₁ := joint_traverse (Or.inl rfl) hN hV hv hp hpv hB hE one_pos one_le_two
    (pairingPaid N V v) (hP 1)
  have h₂ := joint_traverse (Or.inr rfl) hN hV hv hp hpv hB hE one_pos one_le_two
    (pairingPaid N V v) (hP (-1))
  have hc := joint_charge_le (by linarith : 1 < N) (hV v hv)
    (pairingPaid_periodic N V v) p β ε
  have e : ∑ i ∈ range v, jointMult p i * jointMass p β ε i/(N*v) *
        chargePaid N v i 1 1 (pairingPaid N V v) +
      ∑ i ∈ range v, jointMult p i * jointMass p β ε i/(N*v) *
        chargePaid N v i 1 (-1) (pairingPaid N V v) ≤
      2 * ∑ i ∈ range v, jointMult p i * jointMass p β ε i *
        chargeHit N v (pairingPaid N V v) i := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hm : 0 ≤ jointMult p i * jointMass p β ε i/(N*v) :=
      div_nonneg (mul_pos (jointMult_pos hp i) (jointProfile_valid hB hE p i).pos).le
        (by positivity)
    rw [← mul_add]
    refine (mul_le_mul_of_nonneg_left (chargePaid_one hN' (hV v hv) _ _) hm).trans_eq ?_
    field_simp
  simp_rw [add_div (chargeCenter _ _ _ _ _ _ _ _), mul_add, sum_add_distrib, ← mul_div_assoc,
    ← sum_div]
  linarith

end LonelyRunner.Gain55
