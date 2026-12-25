module

public import Paper3RiffordArrival.Chain
public import Mathlib.Data.Fin.VecNotation
import Paper3RiffordArrival.Arrival
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Lower bounds for `S₅`, `S₆`, `S₇` and `S₉`

The families (3.5), (3.8) and (5.2) with the chains printed in the manuscript, and the vector of nine
speeds from Section 6. Runners are numbered from `0`, so `(4, 7)` below is `(5, 7)` in the manuscript.
The vectors passed as `m` are the lap counts `(m₁, …, mₖ)` of the manuscript.
-/

@[expose] public section
noncomputable section

namespace Paper3

/-! ### Five speeds -/

/-- The family (3.5), `v = n (38, 90, 110, 145, 190) + (0, 0, 1, 1, 1)`. -/
def fam5 : ℕ → Fin 5 → ℕ :=
  fam ![38, 90, 110, 145, 190] ![0, 0, 1, 1, 1]

/-- The chain of Remark 3.4, without its first endpoint `(1, 1)`. -/
def chain5 : List (Endpoint 5) :=
  [(4, 7), (3, 7), (2, 7), (1, 7), (3, 13), (4, 19), (2, 13), (3, 19), (1, 13), (0, 7), (4, 37),
    (1, 19), (2, 25)]

theorem affineSpeeds5 :
    AffineSpeeds ![38, 90, 110, 145, 190] ![0, 0, 1, 1, 1] := by
  decide +kernel

/-- Every jump of the chain, for the whole family. -/
theorem isChain5 : List.IsChain
    (AffineJump 6 ![38, 90, 110, 145, 190] ![0, 0, 1, 1, 1])
    ((0, 1) :: chain5) := by
  decide +kernel

/-- The last endpoint is a good time for `n = 1`. -/
theorem endGood5 : EndGood 6
    (fam ![38, 90, 110, 145, 190] ![0, 0, 1, 1, 1] 1)
    (2, 25) ![1, 3, 4, 5, 7] := by
  decide +kernel

/-- The last endpoint is a good time for the leading coefficients. -/
theorem endGood5' : EndGood 6 ![38, 90, 110, 145, 190] (2, 25)
    ![1, 3, 4, 5, 7] := by
  decide +kernel

theorem isSpeeds_fam5 {n : ℕ} (hn : 1 ≤ n) : IsSpeeds fun i => (fam5 n i : ℝ) :=
  affineSpeeds5.isSpeeds hn

/-- The exact first arrival of the family (3.5), in laps of the slowest runner. -/
theorem isLeast_fam5 {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (arrivals fun i => (fam5 n i : ℝ)) (475 * n / (3 * (110 * n + 1))) := by
  have h := isLeast_fam affineSpeeds5 isChain5 rfl (by decide) endGood5 endGood5' hn
  have e : (475 * n / (3 * (110 * n + 1)) : ℝ) = (25 : ℕ) / ((5 : ℕ) + 1) *
      (((0 : ℕ) + (38 : ℕ) * n) / ((1 : ℕ) + (110 : ℕ) * n)) := by
    push_cast
    field_simp
    ring
  rw [e]
  exact h

theorem tau_fam5 {n : ℕ} (hn : 1 ≤ n) :
    tau (fun i => (fam5 n i : ℝ)) = ((475 * n / (3 * (110 * n + 1)) : ℝ) : EReal) :=
  tau_eq_of_isLeast (isLeast_fam5 hn)

/-- The first arrivals of the family tend to `95/66`. -/
theorem five_le_SInt : ((95 / 66 : ℝ) : EReal) ≤ SInt 5 := by
  have h := le_SInt_of_fam affineSpeeds5 isChain5 rfl (by decide) endGood5 endGood5'
  have e : (95 / 66 : ℝ) = (25 : ℕ) / ((5 : ℕ) + 1) * ((38 : ℕ) / (110 : ℕ)) := by norm_num
  rw [e]
  exact h

/-- **`S_5 ≥ 95/66`.** -/
theorem S_five_ge : ((95 / 66 : ℝ) : EReal) ≤ S 5 := five_le_SInt.trans (SInt_le_S 5)

/-! ### Six speeds -/

/-- The family (3.8), `v = n (3509, 8580, 11310, 14520, 19140, 21054) + (0, 1, 1, 1, 1, 1)`. -/
def fam6 : ℕ → Fin 6 → ℕ :=
  fam ![3509, 8580, 11310, 14520, 19140, 21054] ![0, 1, 1, 1, 1, 1]

/-- The chain of the proof of Theorem 1.2, without its first endpoint `(1, 1)`. -/
def chain6 : List (Endpoint 6) :=
  [(5, 8), (4, 8), (3, 8), (2, 8), (1, 8), (3, 15), (5, 22), (4, 22), (2, 15), (5, 29), (3, 22),
    (1, 15), (0, 8), (5, 50), (1, 22), (4, 50)]

theorem affineSpeeds6 :
    AffineSpeeds ![3509, 8580, 11310, 14520, 19140, 21054] ![0, 1, 1, 1, 1, 1] := by
  decide +kernel

/-- Every jump of the chain, for the whole family. -/
theorem isChain6 : List.IsChain
    (AffineJump 7 ![3509, 8580, 11310, 14520, 19140, 21054] ![0, 1, 1, 1, 1, 1])
    ((0, 1) :: chain6) := by
  decide +kernel

/-- The last endpoint is a good time for `n = 1`. -/
theorem endGood6 : EndGood 7
    (fam ![3509, 8580, 11310, 14520, 19140, 21054] ![0, 1, 1, 1, 1, 1] 1)
    (4, 50) ![1, 3, 4, 5, 7, 7] := by
  decide +kernel

/-- The last endpoint is a good time for the leading coefficients. -/
theorem endGood6' : EndGood 7 ![3509, 8580, 11310, 14520, 19140, 21054] (4, 50)
    ![1, 3, 4, 5, 7, 7] := by
  decide +kernel

theorem isSpeeds_fam6 {n : ℕ} (hn : 1 ≤ n) : IsSpeeds fun i => (fam6 n i : ℝ) :=
  affineSpeeds6.isSpeeds hn

/-- The exact first arrival of the family (3.8), in laps of the slowest runner. -/
theorem isLeast_fam6 {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (arrivals fun i => (fam6 n i : ℝ)) (50 * 3509 * n / (7 * (19140 * n + 1))) := by
  have h := isLeast_fam affineSpeeds6 isChain6 rfl (by decide) endGood6 endGood6' hn
  have e : (50 * 3509 * n / (7 * (19140 * n + 1)) : ℝ) = (50 : ℕ) / ((6 : ℕ) + 1) *
      (((0 : ℕ) + (3509 : ℕ) * n) / ((1 : ℕ) + (19140 : ℕ) * n)) := by
    push_cast
    field_simp
    ring
  rw [e]
  exact h

theorem tau_fam6 {n : ℕ} (hn : 1 ≤ n) :
    tau (fun i => (fam6 n i : ℝ)) = ((50 * 3509 * n / (7 * (19140 * n + 1)) : ℝ) : EReal) :=
  tau_eq_of_isLeast (isLeast_fam6 hn)

/-- The first arrivals of the family tend to `55/42`. -/
theorem six_le_SInt : ((55 / 42 : ℝ) : EReal) ≤ SInt 6 := by
  have h := le_SInt_of_fam affineSpeeds6 isChain6 rfl (by decide) endGood6 endGood6'
  have e : (55 / 42 : ℝ) = (50 : ℕ) / ((6 : ℕ) + 1) * ((3509 : ℕ) / (19140 : ℕ)) := by norm_num
  rw [e]
  exact h

/-- **`S_6 ≥ 55/42`.** -/
theorem S_six_ge : ((55 / 42 : ℝ) : EReal) ≤ S 6 := six_le_SInt.trans (SInt_le_S 6)

/-! ### Seven speeds -/

/-- The family (5.2), `v = n (297, 698, 931, 1243, 1551, 1719, 2209) + (0, 2, 1, 2, 1, 2, 2)`. -/
def fam7 : ℕ → Fin 7 → ℕ :=
  fam ![297, 698, 931, 1243, 1551, 1719, 2209] ![0, 2, 1, 2, 1, 2, 2]

/-- The chain of Table 2, without its first endpoint `(1, 1)`. -/
def chain7 : List (Endpoint 7) :=
  [(6, 9), (5, 9), (4, 9), (3, 9), (6, 17), (2, 9), (5, 17), (4, 17), (1, 9), (3, 17), (5, 25),
    (6, 33), (4, 25), (2, 17), (5, 33), (3, 25), (4, 33), (6, 49), (1, 17), (0, 9), (4, 49), (3,
    41), (1, 25), (4, 57), (5, 65), (3, 49), (6, 89)]

theorem affineSpeeds7 :
    AffineSpeeds ![297, 698, 931, 1243, 1551, 1719, 2209] ![0, 2, 1, 2, 1, 2, 2] := by
  decide +kernel

/-- Every jump of the chain, for the whole family. -/
theorem isChain7 : List.IsChain
    (AffineJump 8 ![297, 698, 931, 1243, 1551, 1719, 2209] ![0, 2, 1, 2, 1, 2, 2])
    ((0, 1) :: chain7) := by
  decide +kernel

/-- The last endpoint is a good time for `n = 1`. -/
theorem endGood7 : EndGood 8
    (fam ![297, 698, 931, 1243, 1551, 1719, 2209] ![0, 2, 1, 2, 1, 2, 2] 1)
    (6, 89) ![1, 3, 4, 6, 7, 8, 11] := by
  decide +kernel

/-- The last endpoint is a good time for the leading coefficients. -/
theorem endGood7' : EndGood 8 ![297, 698, 931, 1243, 1551, 1719, 2209] (6, 89)
    ![1, 3, 4, 6, 7, 8, 11] := by
  decide +kernel

theorem isSpeeds_fam7 {n : ℕ} (hn : 1 ≤ n) : IsSpeeds fun i => (fam7 n i : ℝ) :=
  affineSpeeds7.isSpeeds hn

/-- The exact first arrival of the family (5.2), in laps of the slowest runner. -/
theorem isLeast_fam7 {n : ℕ} (hn : 1 ≤ n) :
    IsLeast (arrivals fun i => (fam7 n i : ℝ)) (26433 * n / (8 * (2209 * n + 2))) := by
  have h := isLeast_fam affineSpeeds7 isChain7 rfl (by decide) endGood7 endGood7' hn
  have e : (26433 * n / (8 * (2209 * n + 2)) : ℝ) = (89 : ℕ) / ((7 : ℕ) + 1) *
      (((0 : ℕ) + (297 : ℕ) * n) / ((2 : ℕ) + (2209 : ℕ) * n)) := by
    push_cast
    field_simp
    ring
  rw [e]
  exact h

theorem tau_fam7 {n : ℕ} (hn : 1 ≤ n) :
    tau (fun i => (fam7 n i : ℝ)) = ((26433 * n / (8 * (2209 * n + 2)) : ℝ) : EReal) :=
  tau_eq_of_isLeast (isLeast_fam7 hn)

/-- The first arrivals of the family tend to `26433/17672`. -/
theorem seven_le_SInt : ((26433 / 17672 : ℝ) : EReal) ≤ SInt 7 := by
  have h := le_SInt_of_fam affineSpeeds7 isChain7 rfl (by decide) endGood7 endGood7'
  have e : (26433 / 17672 : ℝ) = (89 : ℕ) / ((7 : ℕ) + 1) * ((297 : ℕ) / (2209 : ℕ)) := by norm_num
  rw [e]
  exact h

/-- **`S_7 ≥ 26433/17672`.** -/
theorem S_seven_ge : ((26433 / 17672 : ℝ) : EReal) ≤ S 7 := seven_le_SInt.trans (SInt_le_S 7)

/-- The vector at the end of Remark 3.4, whose ratio `518 / 79` lies in the exceptional interval
`(85 / 13, 361 / 55)` of Theorem 1.1. -/
def exceptional5 : Fin 5 → ℕ := ![79, 228, 300, 396, 518]

/-- A chain for `exceptional5`, without its first endpoint `(1, 1)`. -/
def exceptional5Chain : List (Endpoint 5) :=
  [(3, 7), (2, 7), (1, 7), (3, 13), (4, 19), (2, 13), (3, 19), (4, 25), (1, 13), (2, 19), (0,
    7), (3, 37), (4, 49)]

theorem isSpeeds_exceptional5 : IsSpeeds fun i => (exceptional5 i : ℝ) := by
  have h : ∀ i j, i < j → exceptional5 i < exceptional5 j := by decide +kernel
  exact ⟨Nat.cast_pos.mpr (by decide +kernel), fun i j hij => Nat.cast_lt.mpr (h i j hij)⟩

/-- Its exact first arrival, in laps of the slowest runner. -/
theorem isLeast_exceptional5 : IsLeast (arrivals fun i => (exceptional5 i : ℝ)) (553 / 444) := by
  have h := isLeast_of_chain (v := exceptional5) (l := exceptional5Chain) (p := (4, 49))
    (m := ![1, 3, 4, 6, 8]) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel)
  have e : (553 / 444 : ℝ) = (79 : ℕ) * ((49 : ℕ) / ((5 + 1 : ℕ) * (518 : ℕ))) := by norm_num
  rw [e]
  exact h

theorem tau_exceptional5 : tau (fun i => (exceptional5 i : ℝ)) = ((553 / 444 : ℝ) : EReal) :=
  tau_eq_of_isLeast isLeast_exceptional5

/-! ### Nine speeds -/

/-- The vector of nine speeds in Section 6. -/
def witness9 : Fin 9 → ℕ := ![2000, 4596, 5642, 6479, 8056, 10239, 12308, 15043, 18006]

/-- A chain for `witness9`, without its first endpoint `(1, 1)`. -/
def witness9Chain : List (Endpoint 9) :=
  [(8, 11), (7, 11), (6, 11), (5, 11), (8, 21), (4, 11), (7, 21), (3, 11), (2, 11), (7, 31), (1,
    11), (4, 21), (7, 41), (8, 51), (5, 31), (3, 21), (6, 41), (7, 51), (2, 21), (4, 31), (5, 41),
    (6, 51), (1, 21), (0, 11), (8, 101), (6, 71), (5, 61), (7, 91), (3, 41), (1, 31), (5, 71), (2,
    41), (6, 91), (4, 61), (3, 51), (5, 81), (7, 121), (6, 101)]

theorem isSpeeds_witness9 : IsSpeeds fun i => (witness9 i : ℝ) := by
  have h : ∀ i j, i < j → witness9 i < witness9 j := by decide +kernel
  exact ⟨Nat.cast_pos.mpr (by decide +kernel), fun i j hij => Nat.cast_lt.mpr (h i j hij)⟩

/-- Its exact first arrival, in laps of the slowest runner. -/
theorem isLeast_witness9 : IsLeast (arrivals fun i => (witness9 i : ℝ)) (5050 / 3077) := by
  have h := isLeast_of_chain (v := witness9) (l := witness9Chain) (p := (6, 101))
    (m := ![1, 3, 4, 5, 6, 8, 10, 12, 14]) (by decide +kernel) (by decide +kernel) rfl (by decide)
    (by decide +kernel)
  have e : (5050 / 3077 : ℝ) = (2000 : ℕ) * ((101 : ℕ) / ((9 + 1 : ℕ) * (12308 : ℕ))) := by norm_num
  rw [e]
  exact h

theorem tau_witness9 : tau (fun i => (witness9 i : ℝ)) = ((5050 / 3077 : ℝ) : EReal) :=
  tau_eq_of_isLeast isLeast_witness9

/-- `5050 / 3077` is a lower bound for integer speeds. -/
theorem nine_le_SInt : ((5050 / 3077 : ℝ) : EReal) ≤ SInt 9 :=
  tau_witness9.symm.le.trans (tau_le_SInt isSpeeds_witness9)

/-- **`S_9 ≥ 5050/3077`.** -/
theorem S_nine_ge : ((5050 / 3077 : ℝ) : EReal) ≤ S 9 := nine_le_SInt.trans (SInt_le_S 9)

end Paper3
