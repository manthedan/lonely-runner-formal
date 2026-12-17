module

public import Gain55.ChargeJoint
public import Gain55.TransportError
public import Gain55.PrimeCaps

@[expose] public section

/-!
The summed tests for the actual profiles. The slopes of every table satisfy the bound 9
that (4a) needs, so (5) and (15) hold with their errors inside the allowance Δ.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {a : List ℕ}

/-- The slopes of the table, multiplied by M/D, are at most 9. -/
def TableSteep (a : List ℕ) (M D : ℕ) : Prop :=
  ∀ i < tablePieces a, M*(tablePieces a*(a.getD (i+1) 0 - a.getD i 0)) ≤ 18000000*D

instance (a : List ℕ) (M D : ℕ) : Decidable (TableSteep a M D) := by
  unfold TableSteep; infer_instance

/-- The largest slope allowed by TableSteep is a Lipschitz constant. -/
theorem tableProfile_steep (h : TableValid a) {M D : ℕ} (hM : 0 < M) (hs : TableSteep a M D)
    (s t : ℝ) : |tableProfile a s - tableProfile a t| ≤ 9*D/M*|s-t| := by
  refine tableProfile_lipschitz h (fun i hi => ?_) s t
  have h₁ : ((M*(tablePieces a*(a.getD (i+1) 0 - a.getD i 0)) : ℕ) : ℝ) ≤ (18000000*D : ℕ) := by
    exact_mod_cast hs i hi
  push_cast [Nat.cast_sub (h.2.2.2 i hi)] at h₁
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [le_div_iff₀ hM', tableSlope, tableStep]
  linarith

/-- The symmetric test (5) for any table of mass one whose slopes are at most 9. -/
theorem Almost.table_symmetric (H : Almost n V) (h : TableValid a) (hm : tableMass a = 1)
    (hs : TableSteep a 1 1) :
    1 - pairingAllowance ≤ kernelSum n (kernelKPlus (tableProfile a)) V V := by
  have hF := tableProfile_pairing h
  rw [hm] at hF
  refine H.symmetric_allowance hF (H.pairing_error_slower (L := 9) (Λ := 9) (Subset.refl V) hF
    (fun s t => ?_) le_rfl) (by unfold pairingAllowance; norm_num)
  simpa using tableProfile_steep h one_pos hs s t

private theorem large_checks : ∀ t ∈ largeTables,
    t.F.getD (tablePieces t.F) 0 = 1000000 ∧ TableSteep t.F 1 1 := by decide +kernel

private theorem main_checks : mainTable.getD (tablePieces mainTable) 0 = 1000000 ∧
    TableSteep mainTable 1 1 := by decide +kernel

private theorem aux_checks : auxTable.getD (tablePieces auxTable) 0 = 1000000 ∧
    TableSteep auxTable 1 1 := by decide +kernel

private theorem mass_one (h : a.getD (tablePieces a) 0 = 1000000) : tableMass a = 1 := by
  rw [tableMass, h]; norm_num

theorem mainTable_mass : tableMass mainTable = 1 := mass_one main_checks.1

theorem auxTable_mass : tableMass auxTable = 1 := mass_one aux_checks.1

/-- (5) for the main profile. -/
theorem Almost.main_symmetric (H : Almost n V) :
    1 - pairingAllowance ≤ kernelSum n (kernelKPlus (tableProfile mainTable)) V V :=
  H.table_symmetric mainTable_valid mainTable_mass main_checks.2

/-- (5) for the auxiliary profile. -/
theorem Almost.aux_symmetric (H : Almost n V) :
    1 - pairingAllowance ≤ kernelSum n (kernelKPlus (tableProfile auxTable)) V V :=
  H.table_symmetric auxTable_valid auxTable_mass aux_checks.2

/-- (5) for the profile of each prime from 11 to 47. -/
theorem Almost.large_symmetric (H : Almost n V) : ∀ t ∈ largeTables,
    1 - pairingAllowance ≤ kernelSum n (kernelKPlus (tableProfile t.F)) V V := fun t ht =>
  H.table_symmetric (largeTables_valid t ht) (mass_one (large_checks t ht).1) (large_checks t ht).2

/-- The caps (19) at every prime p ≥ 11. The kernel bounds (18) are the only hypotheses beyond
the small hole. -/
theorem Almost.large_caps (H : Almost n V) {G : ℕ} (HG : Core n V G)
    (hb : ∀ t ∈ largeTables, t.Bounds) {p : ℕ} (hp : p.Prime) (h11 : 11 ≤ p) {J₁ : ℝ}
    (hJ : J n V ≤ J₁) : ∃ k : ℕ, p^k ∣ G ∧
      fracN n (mult (p^(k+1)) V) - charge n V (mult (p^(k+1)) V) ≤ largeCap p J₁ :=
  H.large_prime_cap HG hp h11 hJ hb H.large_symmetric

/-! ### The joint tests for a table -/

/-- The profiles of a joint table, with masses 1, β, ε, and the slope conditions of (4a). -/
def JointTable.Steep (t : JointTable) : Prop :=
  t.W.getD (tablePieces t.W) 0 = 1000000 ∧ TableSteep t.W t.r 1 ∧ TableSteep t.B (t.p*t.r) 1 ∧
    TableSteep t.E (t.p*t.r) (t.p-1)

instance (t : JointTable) : Decidable t.Steep := by unfold JointTable.Steep; infer_instance

theorem jointTables_steep :
    ∀ t ∈ jointTables, t.Steep ∧ t.p.Prime ∧ (t.r = 1 ∨ t.r = 2) := by decide +kernel

theorem jointTables_mass : ∀ t ∈ jointTables, tableMass t.W = 1 := fun t ht =>
  mass_one (jointTables_steep t ht).1.1

private theorem JointTable.slopes {t : JointTable} (hp : t.p.Prime) (hr : 0 < t.r)
    (v i : ℕ) (Q : ℕ) :
    chargeMult t.p Q v i * t.r * chargeSlope t.p Q (9*(1:ℕ)/t.r) (9*(1:ℕ)/(t.p*t.r : ℕ))
      (9*(t.p-1 : ℕ)/(t.p*t.r : ℕ)) v i ≤ 9 := by
  have hp0 : (0:ℝ) < t.p := by exact_mod_cast hp.pos
  have hp1 : (0:ℝ) < (t.p:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
  have hr0 : (0:ℝ) < t.r := by exact_mod_cast hr
  refine chargeSlope_mult_le ?_ ?_ ?_ Q v i
  · exact le_of_eq (by push_cast; field_simp)
  · exact le_of_eq (by push_cast; field_simp)
  · exact le_of_eq (by push_cast [Nat.cast_sub hp.one_lt.le]; field_simp)

/-- (4a) for both joint tests of a table. -/
theorem Almost.joint_errors (H : Almost n V) {t : JointTable} (ht : t ∈ jointTables) (Q : ℕ) :
    (t.r = 1 → jointErrorOne n V t.p Q (tableProfile t.W) (tableProfile t.B) (tableProfile t.E)
      (tableMass t.B) (tableMass t.E) ≤ 0.00000324) ∧
    (t.r = 2 → jointErrorTwo n V t.p Q (tableProfile t.W) (tableProfile t.B) (tableProfile t.E)
      (tableMass t.B) (tableMass t.E) ≤ 0.00000324) := by
  obtain ⟨hs, hp, hr⟩ := jointTables_steep t ht
  obtain ⟨vW, vB, vE⟩ := jointTables_valid t ht
  have hr0 : 0 < t.r := by omega
  have hpr : 0 < t.p*t.r := Nat.mul_pos hp.pos hr0
  have hW := tableProfile_pairing vW
  rw [jointTables_mass t ht] at hW
  have hB := tableProfile_pairing vB
  have hE := tableProfile_pairing vE
  have hp1 : ((t.p-1 : ℕ) : ℝ) = (t.p:ℝ)-1 := by push_cast [Nat.cast_sub hp.one_lt.le]; rfl
  have hM := fun v i => JointTable.slopes hp hr0 v i Q
  have hc (v i : ℕ) := (chargeMult_pos hp Q v i).le
  have hF (v i : ℕ) := chargeProfile_valid hW hB hE t.p Q v i
  have hL (v i : ℕ) := chargeSlope_valid (tableProfile_steep vW hr0 hs.2.1)
    (tableProfile_steep vB hpr hs.2.2.1) (tableProfile_steep vE hpr hs.2.2.2) t.p Q v i
  constructor <;> intro h <;> simp only [h, Nat.cast_one, Nat.cast_ofNat] at hM hL
  · refine le_trans (H.transport_error_paid (Subset.refl V) (Λ := 9) (by norm_num)
      (fun v _ i _ => hF v i) (fun v _ i _ => (hF v i).inverse) (fun v _ i _ => hL v i)
      (fun v _ i _ => hc v i) fun v _ i _ => hM v i) (by norm_num)
  · refine le_trans (H.transport_error_later (Subset.refl V) (Λ := 9) (by norm_num)
      (fun v _ i _ => hF v i) (fun v _ i _ => (hF v i).inverse) (fun v _ i _ => hL v i)
      (fun v _ i _ => hc v i) fun v _ i _ => hM v i) (by norm_num)

end LonelyRunner.Gain55
