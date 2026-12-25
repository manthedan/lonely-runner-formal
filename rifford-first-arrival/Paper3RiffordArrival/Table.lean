module

public import Paper3RiffordArrival.Chain
public import Mathlib.Data.Fin.VecNotation
import Paper3RiffordArrival.Arrival
import Mathlib.Tactic.NormNum

/-!
# The table of Section 6

The vectors for `k = 8, 10, 11, 12, 14, 16`, each with its exact first arrival in laps of the slowest
runner. The row `k = 9` is `isLeast_witness9` in `Families`. The chains take at every step the
forbidden interval that reaches furthest. Runners are numbered from `0`.
-/

@[expose] public section
noncomputable section

namespace Paper3

theorem isSpeeds_of_nat {k : ℕ} [NeZero k] {v : Fin k → ℕ} (h0 : 0 < v 0)
    (h : ∀ i j, i < j → v i < v j) : IsSpeeds fun i => (v i : ℝ) :=
  ⟨Nat.cast_pos.mpr h0, fun i j hij => Nat.cast_lt.mpr (h i j hij)⟩

/-! ### `k = 8` -/

/-- The vector for `k = 8`. -/
def witness8 : Fin 8 → ℕ :=
  ![5000, 6308, 17164, 22899, 28603, 31513, 37144, 40001]

/-- A chain for `witness8`, without its first endpoint `(1, 1)`. -/
def witness8Chain : List (Endpoint 8) :=
  [(7, 10), (6, 10), (5, 10), (4, 10), (3, 10), (7, 19), (2, 10), (5, 19), (4, 19), (7, 28),
    (6, 28), (3, 19), (5, 28), (7, 37), (4, 28), (6, 37), (2, 19), (7, 46), (3, 28), (6, 46),
    (4, 37), (1, 10), (2, 28), (0, 10), (7, 82), (2, 37), (6, 82), (4, 64), (7, 91), (5, 73),
    (3, 55), (6, 91)]

theorem isSpeeds_witness8 : IsSpeeds fun i => (witness8 i : ℝ) :=
  isSpeeds_of_nat (by decide +kernel) (by decide +kernel)

theorem isLeast_witness8 : IsLeast (arrivals fun i => (witness8 i : ℝ)) (56875 / 41787) := by
  have h := isLeast_of_chain (v := witness8) (l := witness8Chain) (p := (6, 91))
    (m := ![1, 1, 4, 6, 7, 8, 10, 10])
    (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide +kernel)
  have e : (56875 / 41787 : ℝ) = (5000 : ℕ) * ((91 : ℕ) / ((8 + 1 : ℕ) * (37144 : ℕ))) := by
    norm_num
  rw [e]
  exact h

/-- `56875 / 41787` is a lower bound for `k = 8`, already for integer speeds. -/
theorem eight_le_SInt : ((56875 / 41787 : ℝ) : EReal) ≤ SInt 8 :=
  (tau_eq_of_isLeast isLeast_witness8).symm.le.trans (tau_le_SInt isSpeeds_witness8)

theorem S_eight_ge : ((56875 / 41787 : ℝ) : EReal) ≤ S 8 := eight_le_SInt.trans (SInt_le_S 8)

/-! ### `k = 10` -/

/-- The vector for `k = 10`. -/
def witness10 : Fin 10 → ℕ :=
  ![10000, 16498, 26651, 37606, 44104, 57295, 61948, 71070, 84070, 100269]

/-- A chain for `witness10`, without its first endpoint `(1, 1)`. -/
def witness10Chain : List (Endpoint 10) :=
  [(9, 12), (8, 12), (7, 12), (6, 12), (5, 12), (9, 23), (4, 12), (3, 12), (7, 23), (9, 34),
    (6, 23), (5, 23), (2, 12), (7, 34), (4, 23), (6, 34), (9, 56), (3, 23), (1, 12), (4, 34),
    (7, 56), (8, 67), (2, 23), (3, 34), (8, 78), (7, 67), (5, 56), (4, 45), (0, 12), (9, 122),
    (2, 34), (1, 23), (7, 100), (6, 89), (3, 56), (4, 67), (5, 89), (7, 111), (8, 133), (6, 100),
    (2, 45), (7, 122), (5, 100), (3, 67), (6, 111)]

theorem isSpeeds_witness10 : IsSpeeds fun i => (witness10 i : ℝ) :=
  isSpeeds_of_nat (by decide +kernel) (by decide +kernel)

theorem isLeast_witness10 : IsLeast (arrivals fun i => (witness10 i : ℝ)) (277500 / 170357) := by
  have h := isLeast_of_chain (v := witness10) (l := witness10Chain) (p := (6, 111))
    (m := ![1, 2, 4, 6, 7, 9, 10, 11, 13, 16])
    (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide +kernel)
  have e : (277500 / 170357 : ℝ) = (10000 : ℕ) * ((111 : ℕ) / ((10 + 1 : ℕ) * (61948 : ℕ))) := by
    norm_num
  rw [e]
  exact h

/-- `277500 / 170357` is a lower bound for `k = 10`, already for integer speeds. -/
theorem ten_le_SInt : ((277500 / 170357 : ℝ) : EReal) ≤ SInt 10 :=
  (tau_eq_of_isLeast isLeast_witness10).symm.le.trans (tau_le_SInt isSpeeds_witness10)

theorem S_ten_ge : ((277500 / 170357 : ℝ) : EReal) ≤ S 10 := ten_le_SInt.trans (SInt_le_S 10)

/-! ### `k = 11` -/

/-- The vector for `k = 11`. -/
def witness11 : Fin 11 → ℕ :=
  ![10000, 26925, 32128, 43240, 50070, 60320, 70209, 76685, 90235, 102923, 111548]

/-- A chain for `witness11`, without its first endpoint `(1, 1)`. -/
def witness11Chain : List (Endpoint 11) :=
  [(10, 13), (9, 13), (8, 13), (7, 13), (6, 13), (5, 13), (10, 25), (4, 13), (3, 13), (7, 25),
    (10, 37), (6, 25), (2, 13), (5, 25), (1, 13), (4, 25), (6, 37), (8, 49), (3, 25), (9, 61),
    (5, 37), (7, 49), (10, 73), (8, 61), (6, 49), (9, 73), (4, 37), (2, 25), (7, 61), (5, 49),
    (3, 37), (1, 25), (7, 73), (4, 49), (5, 61), (6, 73), (9, 109), (8, 97), (10, 121), (7, 85),
    (0, 13), (1, 37), (3, 61), (7, 109), (4, 73), (8, 133), (2, 49), (6, 109), (7, 121), (5, 97),
    (10, 181), (9, 169), (3, 73), (4, 85), (6, 121), (8, 157), (9, 181), (1, 49), (10, 205),
    (2, 61), (4, 97), (3, 85)]

theorem isSpeeds_witness11 : IsSpeeds fun i => (witness11 i : ℝ) :=
  isSpeeds_of_nat (by decide +kernel) (by decide +kernel)

theorem isLeast_witness11 : IsLeast (arrivals fun i => (witness11 i : ℝ)) (10625 / 6486) := by
  have h := isLeast_of_chain (v := witness11) (l := witness11Chain) (p := (3, 85))
    (m := ![1, 4, 5, 7, 8, 9, 11, 12, 14, 16, 18])
    (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide +kernel)
  have e : (10625 / 6486 : ℝ) = (10000 : ℕ) * ((85 : ℕ) / ((11 + 1 : ℕ) * (43240 : ℕ))) := by
    norm_num
  rw [e]
  exact h

/-- `10625 / 6486` is a lower bound for `k = 11`, already for integer speeds. -/
theorem eleven_le_SInt : ((10625 / 6486 : ℝ) : EReal) ≤ SInt 11 :=
  (tau_eq_of_isLeast isLeast_witness11).symm.le.trans (tau_le_SInt isSpeeds_witness11)

theorem S_eleven_ge : ((10625 / 6486 : ℝ) : EReal) ≤ S 11 := eleven_le_SInt.trans (SInt_le_S 11)

/-! ### `k = 12` -/

/-- The vector for `k = 12`. -/
def witness12 : Fin 12 → ℕ :=
  ![10000, 36003, 44184, 50556, 56903, 62185, 69308, 79032, 91042, 97546, 108360, 120009]

/-- A chain for `witness12`, without its first endpoint `(1, 1)`. -/
def witness12Chain : List (Endpoint 12) :=
  [(11, 14), (10, 14), (9, 14), (8, 14), (7, 14), (6, 14), (5, 14), (4, 14), (3, 14), (2, 14),
    (7, 27), (1, 14), (6, 27), (9, 40), (5, 27), (11, 53), (4, 27), (10, 53), (7, 40), (3, 27),
    (11, 66), (6, 40), (2, 27), (5, 40), (11, 79), (9, 66), (4, 40), (1, 27), (6, 53), (3, 40),
    (9, 79), (7, 66), (5, 53), (8, 79), (2, 40), (4, 53), (6, 66), (10, 105), (11, 118), (7, 79),
    (8, 92), (3, 53), (5, 66), (1, 40), (6, 79), (7, 92), (2, 53), (9, 118), (0, 14), (11, 170),
    (1, 53), (2, 66), (6, 105), (11, 183), (3, 79), (8, 144), (4, 92), (11, 196), (7, 131),
    (5, 105), (6, 118), (8, 157), (9, 170), (2, 79), (1, 66), (4, 105), (11, 222), (8, 170),
    (5, 118)]

theorem isSpeeds_witness12 : IsSpeeds fun i => (witness12 i : ℝ) :=
  isSpeeds_of_nat (by decide +kernel) (by decide +kernel)

theorem isLeast_witness12 : IsLeast (arrivals fun i => (witness12 i : ℝ)) (236000 / 161681) := by
  have h := isLeast_of_chain (v := witness12) (l := witness12Chain) (p := (5, 118))
    (m := ![1, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17])
    (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide +kernel)
  have e : (236000 / 161681 : ℝ) = (10000 : ℕ) * ((118 : ℕ) / ((12 + 1 : ℕ) * (62185 : ℕ))) := by
    norm_num
  rw [e]
  exact h

/-- `236000 / 161681` is a lower bound for `k = 12`, already for integer speeds. -/
theorem twelve_le_SInt : ((236000 / 161681 : ℝ) : EReal) ≤ SInt 12 :=
  (tau_eq_of_isLeast isLeast_witness12).symm.le.trans (tau_le_SInt isSpeeds_witness12)

theorem S_twelve_ge : ((236000 / 161681 : ℝ) : EReal) ≤ S 12 := twelve_le_SInt.trans (SInt_le_S 12)

/-! ### `k = 14` -/

/-- The vector for `k = 14`. -/
def witness14 : Fin 14 → ℕ :=
  ![1000, 4525, 5013, 5532, 5826, 6507, 7170, 7947, 8502, 9406, 10315, 11287, 12253, 14002]

/-- A chain for `witness14`, without its first endpoint `(1, 1)`. -/
def witness14Chain : List (Endpoint 14) :=
  [(13, 16), (12, 16), (11, 16), (10, 16), (9, 16), (8, 16), (7, 16), (6, 16), (5, 16), (4, 16),
    (3, 16), (2, 16), (1, 16), (8, 31), (12, 46), (7, 31), (11, 46), (6, 31), (10, 46), (5, 31),
    (9, 46), (12, 61), (4, 31), (3, 31), (7, 46), (2, 31), (6, 46), (1, 31), (5, 46), (8, 61),
    (10, 76), (12, 91), (7, 61), (4, 46), (9, 76), (3, 46), (6, 61), (12, 106), (10, 91), (2, 46),
    (5, 61), (7, 76), (9, 91), (13, 136), (12, 121), (1, 46), (4, 61), (8, 91), (3, 61), (12, 136),
    (9, 106), (7, 91), (5, 76), (10, 121), (13, 166), (2, 61), (12, 151), (8, 106), (6, 91),
    (9, 121), (4, 76), (1, 61), (3, 76), (5, 91), (13, 196), (8, 121), (0, 16), (5, 106), (3, 91),
    (1, 76), (6, 121), (7, 136), (12, 211), (11, 196), (10, 181), (8, 151), (2, 91), (13, 256),
    (12, 226), (5, 121), (11, 211), (6, 136), (3, 106), (9, 181), (13, 271), (8, 166), (12, 241),
    (1, 91)]

theorem isSpeeds_witness14 : IsSpeeds fun i => (witness14 i : ℝ) :=
  isSpeeds_of_nat (by decide +kernel) (by decide +kernel)

theorem isLeast_witness14 : IsLeast (arrivals fun i => (witness14 i : ℝ)) (728 / 543) := by
  have h := isLeast_of_chain (v := witness14) (l := witness14Chain) (p := (1, 91))
    (m := ![1, 6, 6, 7, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18])
    (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide +kernel)
  have e : (728 / 543 : ℝ) = (1000 : ℕ) * ((91 : ℕ) / ((14 + 1 : ℕ) * (4525 : ℕ))) := by
    norm_num
  rw [e]
  exact h

/-- `728 / 543` is a lower bound for `k = 14`, already for integer speeds. -/
theorem fourteen_le_SInt : ((728 / 543 : ℝ) : EReal) ≤ SInt 14 :=
  (tau_eq_of_isLeast isLeast_witness14).symm.le.trans (tau_le_SInt isSpeeds_witness14)

theorem S_fourteen_ge : ((728 / 543 : ℝ) : EReal) ≤ S 14 := fourteen_le_SInt.trans (SInt_le_S 14)

/-! ### `k = 16` -/

/-- The vector for `k = 16`. -/
def witness16 : Fin 16 → ℕ :=
  ![10000, 15327, 35536, 42635, 49885, 55276, 65159, 78851, 88705, 94315, 103945, 115275, 121827,
    136365, 144626, 160027]

/-- A chain for `witness16`, without its first endpoint `(1, 1)`. -/
def witness16Chain : List (Endpoint 16) :=
  [(15, 18), (14, 18), (13, 18), (12, 18), (11, 18), (10, 18), (9, 18), (8, 18), (7, 18), (14, 35),
    (13, 35), (6, 18), (12, 35), (11, 35), (5, 18), (4, 18), (9, 35), (13, 52), (3, 18), (7, 35),
    (11, 52), (2, 18), (6, 35), (9, 52), (12, 69), (8, 52), (11, 69), (5, 35), (15, 103), (7, 52),
    (10, 69), (4, 35), (14, 103), (9, 69), (11, 86), (13, 103), (8, 69), (3, 35), (14, 120),
    (12, 103), (15, 137), (7, 69), (13, 120), (11, 103), (9, 86), (5, 52), (2, 35), (10, 103),
    (13, 137), (4, 52), (6, 69), (1, 18), (3, 52), (5, 69), (12, 154), (9, 120), (15, 205),
    (7, 103), (6, 86), (11, 154), (8, 120), (4, 69), (15, 222), (12, 171), (14, 205), (2, 52),
    (10, 154), (15, 239), (13, 205), (7, 120), (5, 86), (6, 103), (3, 69), (0, 18), (9, 171),
    (6, 120), (5, 103), (13, 256), (14, 273), (2, 69), (7, 154), (10, 205), (3, 86), (15, 324),
    (4, 103), (11, 239), (6, 137), (8, 188), (10, 222), (5, 120), (1, 35), (10, 239), (8, 205)]

theorem isSpeeds_witness16 : IsSpeeds fun i => (witness16 i : ℝ) :=
  isSpeeds_of_nat (by decide +kernel) (by decide +kernel)

theorem isLeast_witness16 : IsLeast (arrivals fun i => (witness16 i : ℝ)) (410000 / 301597) := by
  have h := isLeast_of_chain (v := witness16) (l := witness16Chain) (p := (8, 205))
    (m := ![1, 2, 4, 5, 6, 7, 8, 10, 12, 12, 14, 15, 16, 18, 19, 21])
    (by decide +kernel) (by decide +kernel) rfl (by decide) (by decide +kernel)
  have e : (410000 / 301597 : ℝ) = (10000 : ℕ) * ((205 : ℕ) / ((16 + 1 : ℕ) * (88705 : ℕ))) := by
    norm_num
  rw [e]
  exact h

/-- `410000 / 301597` is a lower bound for `k = 16`, already for integer speeds. -/
theorem sixteen_le_SInt : ((410000 / 301597 : ℝ) : EReal) ≤ SInt 16 :=
  (tau_eq_of_isLeast isLeast_witness16).symm.le.trans (tau_le_SInt isSpeeds_witness16)

theorem S_sixteen_ge : ((410000 / 301597 : ℝ) : EReal) ≤ S 16 := sixteen_le_SInt.trans (SInt_le_S 16)

end Paper3
