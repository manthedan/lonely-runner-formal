module

public import Gain55.ChargeRow
public import Gain55.ChargeTests

@[expose] public section

/-!
The joint row test of §5 with the charge bound (15). Here Q = p^(k+1), 𝒜 = mult Q V,
𝒲 = exc Q V. The rows in 𝒲 use a profile of mass one. The rows in 𝒜 use B and E at selected
centers. The transported error is chargeErrorOne or chargeErrorTwo of the combined data.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n β ε r : ℝ} {Wp B E : ℝ → ℝ} {V S : Finset ℕ} {p k v w : ℕ}

/-! ### The transported error -/

/-- Transported error of a sum of tests with r = 1 over S. Center i of speed v has the
multiplier c v i, the mass α v i and the inverse profile q v i. -/
def chargeErrorOne (N : ℝ) (V S : Finset ℕ) (c α : ℕ → ℕ → ℝ) (q : ℕ → ℕ → ℝ → ℝ)
    (P : ℕ → ℤ → ℝ → Prop) : ℝ :=
  ∑ v ∈ S, ∑ i ∈ range v, c v i * α v i/(N*v) *
    ((chargeCenter N V v i (q v i) 1 1 (P v) + chargeCenter N V v i (q v i) 1 (-1) (P v))/2)

/-- Transported error of a sum of tests with r = 2 over S. -/
def chargeErrorTwo (N : ℝ) (V S : Finset ℕ) (c α : ℕ → ℕ → ℝ) (q : ℕ → ℕ → ℝ → ℝ)
    (P : ℕ → ℤ → ℝ → Prop) : ℝ :=
  ∑ v ∈ S, ∑ i ∈ range v, c v i * α v i/(N*v) * chargeCenter N V v i (q v i) 2 1 (P v)

/-- The multiplier at the center i/v: one off the multiples of Q. -/
def chargeMult (p Q v i : ℕ) : ℝ := if Q ∣ v then jointMult p i else 1

/-- The profile mass at the center i/v. -/
def chargeMass (p Q : ℕ) (β ε : ℝ) (v i : ℕ) : ℝ := if Q ∣ v then jointMass p β ε i else 1

/-- The profile at the center i/v. -/
def chargeProfile (p Q : ℕ) (Wp B E : ℝ → ℝ) (v i : ℕ) : ℝ → ℝ :=
  if Q ∣ v then jointProfile p B E i else Wp

/-- The generalized inverse at the center i/v. -/
def chargeInverse (p Q : ℕ) (Wp B E : ℝ → ℝ) (β ε : ℝ) (v i : ℕ) : ℝ → ℝ :=
  pairingInv (chargeProfile p Q Wp B E v i) (chargeMass p Q β ε v i)

theorem chargeProfile_valid (hW : PairingProfile Wp 1) (hB : PairingProfile B β)
    (hE : PairingProfile E ε) (p Q v i : ℕ) :
    PairingProfile (chargeProfile p Q Wp B E v i) (chargeMass p Q β ε v i) := by
  unfold chargeProfile chargeMass
  split_ifs
  · exact jointProfile_valid hB hE p i
  · exact hW

theorem chargeMult_pos (hp : p.Prime) (Q v i : ℕ) : 0 < chargeMult p Q v i := by
  unfold chargeMult
  split_ifs
  · exact jointMult_pos hp i
  · exact one_pos

/-- The Lipschitz constant at the center i/v. -/
def chargeSlope (p Q : ℕ) (MW MB ME : ℝ) (v i : ℕ) : ℝ :=
  if Q ∣ v then (if p ∣ i then MB else ME) else MW

theorem chargeSlope_valid {MW MB ME : ℝ} (hW : ∀ s t, |Wp s - Wp t| ≤ MW * |s-t|)
    (hB : ∀ s t, |B s - B t| ≤ MB * |s-t|) (hE : ∀ s t, |E s - E t| ≤ ME * |s-t|)
    (p Q v i : ℕ) (s t : ℝ) :
    |chargeProfile p Q Wp B E v i s - chargeProfile p Q Wp B E v i t| ≤
      chargeSlope p Q MW MB ME v i * |s-t| := by
  unfold chargeProfile chargeSlope jointProfile
  split_ifs
  · exact hB s t
  · exact hE s t
  · exact hW s t

/-- The quantity Λ of (4a) for the joint test. -/
theorem chargeSlope_mult_le {MW MB ME Λ : ℝ} (hW : r*MW ≤ Λ) (hB : p*r*MB ≤ Λ)
    (hE : p/((p:ℝ)-1)*r*ME ≤ Λ) (Q v i : ℕ) :
    chargeMult p Q v i * r * chargeSlope p Q MW MB ME v i ≤ Λ := by
  unfold chargeMult chargeSlope jointMult
  split_ifs
  · exact hB
  · exact hE
  · rwa [one_mul]

/-- The error of the joint test with r = 1. -/
def jointErrorOne (n : ℝ) (V : Finset ℕ) (p Q : ℕ) (Wp B E : ℝ → ℝ) (β ε : ℝ) : ℝ :=
  chargeErrorOne n V V (chargeMult p Q) (chargeMass p Q β ε) (chargeInverse p Q Wp B E β ε)
    (pairingPaid n V)

/-- The error of the joint test with r = 2. -/
def jointErrorTwo (n : ℝ) (V : Finset ℕ) (p Q : ℕ) (Wp B E : ℝ → ℝ) (β ε : ℝ) : ℝ :=
  chargeErrorTwo n V V (chargeMult p Q) (chargeMass p Q β ε) (chargeInverse p Q Wp B E β ε)
    (pairingPaidLater n V)

/-! ### Summation over the two classes -/

private theorem charge_class_sum (Q : ℕ) (V : Finset ℕ) (f : ℕ → ℝ) :
    ∑ v ∈ V, f v = ∑ v ∈ mult Q V, f v + ∑ v ∈ exc Q V, f v :=
  (sum_filter_add_sum_filter_not V (Q ∣ ·) f).symm

private theorem charge_class_kernel (Q : ℕ) (K : ℝ → ℝ → ℝ) (S V : Finset ℕ) :
    kernelSum n K S V = kernelSum n K S (exc Q V) + kernelSum n K S (mult Q V) := by
  unfold kernelSum
  rw [← add_div, ← sum_add_distrib]
  exact congrArg (· / n^2) (sum_congr rfl fun v _ => by rw [charge_class_sum Q V, add_comm])

/-- Summing the rows of 𝒜 and 𝒲, for either payment. -/
private theorem joint_assemble (H : Almost n V) (hp : p.Prime)
    (hW : PairingProfile Wp 1) (hB : PairingProfile B β) (hE : PairingProfile E ε)
    (c e : ℕ → ℝ)
    (hA : ∀ v ∈ mult (p^(k+1)) V, (β+ε)/n ≤ (1 + jointH p β ε) * c v +
      (∑ w ∈ V.erase v, jointEntry p B E β ε r n v w)/n^2 + e v)
    (hw : ∀ v ∈ exc (p^(k+1)) V, 1/n ≤ c v +
      (∑ w ∈ V.erase v, pairingR Wp 1 r (pairingX n v w) (pairingY n v w))/n^2 + e v) :
    fracN n (exc (p^(k+1)) V) + (β+ε) * fracN n (mult (p^(k+1)) V) ≤
      ∑ v ∈ V, c v + jointH p β ε * ∑ v ∈ mult (p^(k+1)) V, c v + ∑ v ∈ V, e v +
      kernelSum n (pairingR Wp 1 r) (exc (p^(k+1)) V) (exc (p^(k+1)) V) +
      kernelSum n (pairingR Wp 1 r) (exc (p^(k+1)) V) (mult (p^(k+1)) V) +
      kernelSum n (jointRz p B E β ε r) (mult (p^(k+1)) V) (exc (p^(k+1)) V) +
      (∑ v ∈ mult (p^(k+1)) V, ∑ w ∈ mult (p^(k+1)) V, jointEntry p B E β ε r n v w)/n^2 := by
  have hn : 2 ≤ n := by linarith [H.large]
  let A := mult (p^(k+1)) V
  let W := exc (p^(k+1)) V
  have hAV : A ⊆ V := filter_subset _ _
  have hWV : W ⊆ V := filter_subset _ _
  have hcard (S : Finset ℕ) (m : ℝ) : ∑ _v ∈ S, m/n = m * fracN n S := by
    rw [sum_const, nsmul_eq_mul, fracN]; ring
  have h₁ : ∑ v ∈ W, (∑ w ∈ V.erase v, pairingR Wp 1 r (pairingX n v w) (pairingY n v w))/n^2 =
      kernelSum n (pairingR Wp 1 r) W W + kernelSum n (pairingR Wp 1 r) W A := by
    rw [← charge_class_kernel, kernelSum, sum_div]
    refine sum_congr rfl fun v hv => ?_
    rw [← sum_erase_add _ _ (hWV hv), pairingR_diag hW hn, add_zero]
  have hdiag (v) (hv : v ∈ V) : jointEntry p B E β ε r n v v = 0 := by
    rw [jointEntry, ite_eq_right (lt_irrefl _), jointRo_diag hB hE hn]
  have h₂ : ∑ v ∈ A, (∑ w ∈ V.erase v, jointEntry p B E β ε r n v w)/n^2 =
      kernelSum n (jointRz p B E β ε r) A W +
        (∑ v ∈ A, ∑ w ∈ A, jointEntry p B E β ε r n v w)/n^2 := by
    rw [kernelSum, ← add_div, ← sum_add_distrib, ← sum_div]
    refine congrArg (· / n^2) (sum_congr rfl fun v hv => ?_)
    have h := sum_erase_add V (jointEntry p B E β ε r n v) (hAV hv)
    rw [hdiag v (hAV hv), add_zero] at h
    rw [h, charge_class_sum (p^(k+1)) V, add_comm]
    refine congrArg₂ _ (sum_congr rfl fun w hw => ?_) rfl
    refine ite_eq_left ?_
    have hv₀ := H.pos v (hAV hv)
    have hw₀ := H.pos w (hWV hw)
    have hv' := (hp.pow_dvd_iff_le_factorization hv₀.ne').mp (mem_filter.mp hv).2
    have hw' := mt (hp.pow_dvd_iff_le_factorization hw₀.ne').mpr (mem_filter.mp hw).2
    omega
  have hsA := sum_le_sum hA
  have hsW := sum_le_sum hw
  rw [sum_add_distrib, sum_add_distrib, hcard, ← mul_sum] at hsA
  rw [sum_add_distrib, sum_add_distrib, hcard, one_mul] at hsW
  change ∑ v ∈ A, (∑ w ∈ V.erase v, jointEntry p B E β ε r n v w)/n^2 = _ at h₂
  change _ ≤ _ + ∑ v ∈ W, (∑ w ∈ V.erase v, _)/n^2 + _ at hsW
  change _ ≤ _ + ∑ v ∈ A, (∑ w ∈ V.erase v, _)/n^2 + _ at hsA
  rw [h₂] at hsA
  rw [h₁] at hsW
  rw [charge_class_sum (p^(k+1)) V c, charge_class_sum (p^(k+1)) V e]
  linarith

/-- (15), r = 1: the joint test of §5 for the next power Q = p^(k+1) with its total charge. -/
theorem Almost.joint_test_one (H : Almost n V) (hp : p.Prime) (k : ℕ)
    (hW : PairingProfile Wp 1) (hB : PairingProfile B β) (hE : PairingProfile E ε) :
    fracN n (exc (p^(k+1)) V) + (β+ε) * fracN n (mult (p^(k+1)) V) ≤
      2*0.055 - J n V + 2*holes n V + jointH p β ε * charge n V (mult (p^(k+1)) V) +
      jointErrorOne n V p (p^(k+1)) Wp B E β ε +
      kernelSum n (pairingR Wp 1 1) (exc (p^(k+1)) V) (exc (p^(k+1)) V) +
      kernelSum n (pairingR Wp 1 1) (exc (p^(k+1)) V) (mult (p^(k+1)) V) +
      kernelSum n (jointRz p B E β ε 1) (mult (p^(k+1)) V) (exc (p^(k+1)) V) +
      (∑ v ∈ mult (p^(k+1)) V, ∑ w ∈ mult (p^(k+1)) V,
        if v.factorization p > w.factorization p then
          jointRz p B E β ε 1 (pairingX n v w) (pairingY n v w)
        else jointRo B E β ε 1 (pairingX n v w) (pairingY n v w))/n^2 := by
  have hn : 2 < n := by linarith [H.large]
  have hd : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero k)
  have h := joint_assemble H (k := k) hp hW hB hE
    (fun v => pairingCharge n v (pairingPaid n V v))
    (fun v => ∑ i ∈ range v, chargeMult p (p^(k+1)) v i * chargeMass p (p^(k+1)) β ε v i/(n*v) *
      ((chargeCenter n V v i (chargeInverse p (p^(k+1)) Wp B E β ε v i) 1 1 (pairingPaid n V v) +
        chargeCenter n V v i (chargeInverse p (p^(k+1)) Wp B E β ε v i) 1 (-1)
          (pairingPaid n V v))/2))
    (fun v hv => by
      obtain ⟨hv,hQ⟩ := mem_filter.mp hv
      simpa only [chargeMult, chargeMass, chargeInverse, chargeProfile, ite_eq_left hQ] using
        joint_row_paid hn H.pos hv hp (hd.trans hQ) hB hE)
    (fun v hv => by
      obtain ⟨hv,hQ⟩ := mem_filter.mp hv
      have h := interval_pairing hn H.pos hv hW hW.inverse
      rw [one_mul, pairingError_charge_center, pairingError_charge_center] at h
      refine h.trans_eq (congrArg₂ _ rfl ?_)
      simp only [chargeMult, chargeMass, chargeInverse, chargeProfile, ite_eq_right hQ]
      rw [← mul_sum, ← sum_div, sum_add_distrib]
      ring)
  rw [charge_paid_sum (Subset.refl V),
    charge_paid_sum (S := mult (p^(k+1)) V) (filter_subset _ _)] at h
  unfold jointErrorOne chargeErrorOne
  simp only [jointEntry] at h
  linarith [H.charge_bound]

/-- (15), r = 2: the joint test of §5 for the next power Q = p^(k+1) with its total charge. -/
theorem Almost.joint_test_two (H : Almost n V) (hp : p.Prime) (k : ℕ)
    (hW : PairingProfile Wp 1) (hB : PairingProfile B β) (hE : PairingProfile E ε) :
    fracN n (exc (p^(k+1)) V) + (β+ε) * fracN n (mult (p^(k+1)) V) ≤
      0.055 + holes n V +
        jointH p β ε * min (0.055 + holes n V) (charge n V (mult (p^(k+1)) V)) +
      jointErrorTwo n V p (p^(k+1)) Wp B E β ε +
      kernelSum n (pairingR Wp 1 2) (exc (p^(k+1)) V) (exc (p^(k+1)) V) +
      kernelSum n (pairingR Wp 1 2) (exc (p^(k+1)) V) (mult (p^(k+1)) V) +
      kernelSum n (jointRz p B E β ε 2) (mult (p^(k+1)) V) (exc (p^(k+1)) V) +
      (∑ v ∈ mult (p^(k+1)) V, ∑ w ∈ mult (p^(k+1)) V,
        if v.factorization p > w.factorization p then
          jointRz p B E β ε 2 (pairingX n v w) (pairingY n v w)
        else jointRo B E β ε 2 (pairingX n v w) (pairingY n v w))/n^2 := by
  have hn : 2 < n := by linarith [H.large]
  have hd : p ∣ p^(k+1) := dvd_pow_self p (Nat.succ_ne_zero k)
  have h := joint_assemble H (k := k) hp hW hB hE
    (fun v => pairingCharge n v (pairingPaidLater n V v))
    (fun v => ∑ i ∈ range v, chargeMult p (p^(k+1)) v i * chargeMass p (p^(k+1)) β ε v i/(n*v) *
      chargeCenter n V v i (chargeInverse p (p^(k+1)) Wp B E β ε v i) 2 1
        (pairingPaidLater n V v))
    (fun v hv => by
      obtain ⟨hv,hQ⟩ := mem_filter.mp hv
      simpa only [chargeMult, chargeMass, chargeInverse, chargeProfile, ite_eq_left hQ] using
        joint_row_later hn H.pos hv hp (hd.trans hQ) hB hE)
    (fun v hv => by
      obtain ⟨hv,hQ⟩ := mem_filter.mp hv
      have h := interval_pairing_later hn H.pos hv hW hW.inverse
      rw [one_mul, pairingError_charge_center] at h
      refine h.trans_eq (congrArg₂ _ rfl ?_)
      simp only [chargeMult, chargeMass, chargeInverse, chargeProfile, ite_eq_right hQ]
      rw [← mul_sum]
      ring)
  have hc := mul_le_mul_of_nonneg_left (H.charge_later_le (filter_subset (p^(k+1) ∣ ·) V))
    (jointH_nonneg p β ε)
  rw [H.charge_later_sum] at h
  rw [min_comm] at hc
  unfold jointErrorTwo chargeErrorTwo
  simp only [jointEntry] at h
  change jointH p β ε * ∑ v ∈ mult (p^(k+1)) V, _ ≤ jointH p β ε *
    min (0.055 + holes n V) (charge n V (mult (p^(k+1)) V)) at hc
  linarith

/-! ### Both orientations, in the form used with (16) -/

/-- The three rows of 𝒲 × 𝒲, 𝒲 × 𝒜 and 𝒜 × 𝒲, with reverse pairs grouped. -/
theorem joint_rows_grouped (n : ℝ) (K K' : ℝ → ℝ → ℝ) (A W : Finset ℕ) :
    kernelSum n K W W + kernelSum n K W A + kernelSum n K' A W =
      kernelSum n (fun x y => (K x y + K y x)/2) W W +
        kernelSum n (fun x y => K x y + K' y x) W A := by
  rw [kernelSum_symm n K W, add_assoc, kernelSum_cross]

/-- The last line of (16) bounds the rows of 𝒜 × 𝒜 by l q². The combination of two
strictly larger valuations never occurs. -/
theorem jointEntry_sum_le (hn : 0 < n) {A : Finset ℕ} (hA : posSpeeds A) {l : ℝ}
    (hoo : ∀ x y, 0 < x → 0 < y → jointRo B E β ε r x y + jointRo B E β ε r y x ≤ 2*l)
    (hoz : ∀ x y, 0 < x → 0 < y → jointRo B E β ε r x y + jointRz p B E β ε r y x ≤ 2*l) :
    (∑ v ∈ A, ∑ w ∈ A, if v.factorization p > w.factorization p then
        jointRz p B E β ε r (pairingX n v w) (pairingY n v w)
      else jointRo B E β ε r (pairingX n v w) (pairingY n v w))/n^2 ≤ l * fracN n A^2 := by
  change (∑ v ∈ A, ∑ w ∈ A, jointEntry p B E β ε r n v w)/n^2 ≤ _
  have hpair (v) (hv : v ∈ A) (w) (hw : w ∈ A) :
      jointEntry p B E β ε r n v w + jointEntry p B E β ε r n w v ≤ 2*l := by
    obtain ⟨hx,hy⟩ := pairing_xy_pos hn (hA v hv) (hA w hw)
    unfold jointEntry
    rw [(pairing_swap n v w).1, (pairing_swap n v w).2]
    rcases lt_trichotomy (v.factorization p) (w.factorization p) with h|h|h
    · rw [ite_eq_right h.not_gt, ite_eq_left h]
      exact hoz _ _ hx hy
    · rw [ite_eq_right h.not_gt, ite_eq_right h.symm.not_gt]
      exact hoo _ _ hx hy
    · rw [ite_eq_left h, ite_eq_right h.not_gt, add_comm]
      exact hoz _ _ hy hx
  have h := sum_le_sum fun v hv => sum_le_sum fun w hw => hpair v hv w hw
  simp only [sum_add_distrib] at h
  rw [sum_comm (f := fun v w => jointEntry p B E β ε r n w v)] at h
  simp only [sum_const, nsmul_eq_mul] at h
  rw [div_le_iff₀ (by positivity), fracN]
  have e : l * ((A.card:ℝ)/n)^2 * n^2 = l*A.card*A.card := by field_simp
  rw [e]
  linarith

end LonelyRunner.Gain55
