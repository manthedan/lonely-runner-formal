module

public import Gain55.PrimeCapData
public import Gain55.BoxData
public import Gain55.WeightedDivisibility

@[expose] public section

/-!
The caps α_p on each strip of the parameter file. For p ≤ 7 the eight inequalities of (17) are
decided in ℚ for the proposed cap. For p ≥ 11 the cap is (19). Together with the transfer of
Section 6 this gives the second inequality of (26) at every prime.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {G p : ℕ}

/-- The check on one row (J₀, p, i, α): table i is a table at p and certifies α. -/
def CapRowOK (r : ℕ × ℕ × ℕ × ℕ) : Prop :=
  ∃ t ∈ jointTables[r.2.2.1]?, t.p = r.2.1 ∧ t.Certifies (r.1/1000000) (r.2.2.2/1000000)

instance (r : ℕ × ℕ × ℕ × ℕ) : Decidable (CapRowOK r) := by
  unfold CapRowOK; infer_instance

/-- The strict inequalities at all eight vertices for every row. -/
theorem capRows_ok : ∀ r ∈ capRows, CapRowOK r := by decide +kernel

/-- The cap α_p for p ∈ {2,3,5,7} on each strip, from the kernel bounds (16). -/
theorem Almost.small_prime_cap (H : Almost n V) (HG : Core n V G)
    (hb : ∀ t ∈ jointTables, t.Bounds) {r : ℕ × ℕ × ℕ × ℕ} (hr : r ∈ capRows)
    (hJ : (r.1:ℝ)/1000000 ≤ J n V) : ∃ k : ℕ, r.2.1^k ∣ G ∧
      fracN n (mult (r.2.1^(k+1)) V) - charge n V (mult (r.2.1^(k+1)) V) ≤
        (r.2.2.2:ℝ)/1000000 := by
  obtain ⟨t, ht, hp, hc⟩ := capRows_ok r hr
  have ht' : t ∈ jointTables := List.mem_of_getElem? ht
  have hprime := (jointTables_steep t ht').2.1
  rw [← hp]
  obtain ⟨k, hd, hk, hk'⟩ := HG.maximal t.p hprime
  have hq := (H.dichotomy hprime (Nat.succ_pos k)).resolve_left (not_le.mpr hk')
  rw [add_comm] at hq
  refine ⟨k, hd, ?_⟩
  have h := H.joint_cap ht' (hb t ht') hc k (by push_cast; exact hJ) hk hq.le
  push_cast at h
  exact h

/-- The four caps listed at J₀, in millionths. -/
def smallCap (J₀ p : ℕ) : ℕ :=
  ((capRows.find? fun r => r.1 = J₀ ∧ r.2.1 = p).map (·.2.2.2)).getD 0

/-- The cap α_p of (26) on a strip with ends J₀ and J₁ in millionths. -/
def stripCap (J₀ J₁ p : ℕ) : ℝ :=
  if p ≤ 7 then (smallCap J₀ p : ℝ)/1000000 else largeCap p (J₁/1000000)

/-- The left ends of the strips. -/
def capStarts : List ℕ := (capRows.map (·.1)).dedup

/-- Every parameter rectangle starts at a listed J₀. -/
theorem capStarts_boxes : ∀ r ∈ parameterBoxes.rows, r.2.jLo ∈ capStarts := by decide +kernel

private theorem smallCap_mem : ∀ J₀ ∈ capStarts, ∀ p ∈ [2,3,5,7],
    ∃ r ∈ capRows, r.1 = J₀ ∧ r.2.1 = p ∧ r.2.2.2 = smallCap J₀ p := by decide +kernel

/-- The cap α_p at every prime, for the power of p in the common factor G. The kernel bounds (16)
and (18) are the only hypotheses beyond the small hole. -/
theorem Almost.strip_cap (H : Almost n V) (HG : Core n V G)
    (hs : ∀ t ∈ jointTables, t.Bounds) (hl : ∀ t ∈ largeTables, t.Bounds) {J₀ J₁ : ℕ}
    (h₀ : J₀ ∈ capStarts) (hJ₀ : (J₀:ℝ)/1000000 ≤ J n V) (hJ₁ : J n V ≤ (J₁:ℝ)/1000000)
    (hp : p.Prime) : ∃ k : ℕ, p^k ∣ G ∧
      fracN n (mult (p^(k+1)) V) - charge n V (mult (p^(k+1)) V) ≤ stripCap J₀ J₁ p := by
  unfold stripCap
  split_ifs with h7
  · have hm : p ∈ [2,3,5,7] := by interval_cases p <;> first | decide | (revert hp; decide)
    obtain ⟨r, hr, h₁, h₂, h₃⟩ := smallCap_mem J₀ h₀ p hm
    have h := H.small_prime_cap HG hs hr (by rw [h₁]; exact hJ₀)
    rwa [h₂, h₃] at h
  · refine H.large_caps HG hl hp ?_ hJ₁
    by_contra! h
    interval_cases p <;> revert hp <;> decide

/-- The second inequality of (26), for any selection S among the high integers. -/
theorem Almost.strip_weighted_cap (H : Almost n V) (HG : Core n V G)
    (hs : ∀ t ∈ jointTables, t.Bounds) (hl : ∀ t ∈ largeTables, t.Bounds) {J₀ J₁ : ℕ}
    (h₀ : J₀ ∈ capStarts) (hJ₀ : (J₀:ℝ)/1000000 ≤ J n V) (hJ₁ : J n V ≤ (J₁:ℝ)/1000000)
    {S : Finset ℕ} (hS : S ⊆ highQuotients n V G) {w : ℕ → ℝ}
    (hw : ∀ u ∈ S, w u ≤ weight n V (G*u)) (cutoff : ℕ) (hp : p.Prime) :
    selMass n w (mult p S) + (if p ≤ cutoff then lowPrimeMass n V G p else 0) ≤
      stripCap J₀ J₁ p := by
  obtain ⟨k, hd, h⟩ := H.strip_cap HG hs hl h₀ hJ₀ hJ₁ hp
  exact weighted_cap_transfer H.one H.pos HG.pos hd hS hw h cutoff

end LonelyRunner.Gain55
