module

public import Gain55.ProfileTables

@[expose] public section

/-!
Convex and concave line tables for the bounded boxes of §9.

Write K for the number of pieces of a table and consider 2X·F((s-X)/X) in millionths. On the cone
of (X,s) belonging to piece i it is a linear form in (X,s). Dropping the concave kinks on both sides
of a reference piece m gives a convex majorant, row m of the upper table. Dropping the convex kinks
gives a concave minorant, row m of the lower table. A row lists one linear form for each piece. All
numbers are natural. The two coefficients of a form are shifted by 2^29 and packed into 60 bits.

Nothing is assumed about the construction: `ArrUpper` and `ArrLower` are decidable and imply the
inequalities used later.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### Packed linear forms -/

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul

/-- The shift of the coefficients. -/
abbrev arrO : ℕ := 536870912

/-- Entry i of row m in a table with rows of length W. -/
def arrEnt (T W m i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight T (60 *' (W *' m +' i))) 1152921504606846975

def arrLo (e : ℕ) : ℕ := Nat.land e 1073741823
def arrHi (e : ℕ) : ℕ := Nat.shiftRight e 30

/-- The linear form of an entry. -/
def arrLine (e : ℕ) (X s : ℝ) : ℝ := ((arrLo e : ℝ) - arrO)*X + ((arrHi e : ℝ) - arrO)*s

/-- Sums by recursion, for evaluation in the kernel. -/
def arrSum (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun i s => s +' f i) n

/-- The increment on piece i = 1, …, K, and zero for i = 0 and i = K+1. -/
def arrInc (a : List ℕ) (i : ℕ) : ℕ := a.getD i 0 -' a.getD (i -' 1) 0

/-- A packed row with the same entry c everywhere. -/
def arrConst (K c : ℕ) : ℕ := arrSum (fun i => Nat.shiftLeft c (60 *' i)) (K +' 2)

/-- Row m of a piece, before the kinks are added. -/
def arrBase (a : List ℕ) (K m : ℕ) : ℕ :=
  (arrO +' 2 *' a.getD (m -' 1) 0 +' Nat.shiftLeft (arrO +' K *' arrInc a m) 30) -'
    (2 *' (m -' 1) +' K) *' arrInc a m

/-- The packed partial sums over the kinks of size J. -/
def arrKinks (K c : ℕ) (J : ℕ → ℕ) : ℕ :=
  arrSum (fun i => Nat.shiftLeft (arrSum (fun k => J k *' (K +' c *' k)) i) (60 *' i)) (K +' 2)

/-- The upper table. Row K+1 is the constant α. -/
def arrUpper (a : List ℕ) : ℕ :=
  let K := a.length -' 1
  let J := fun k => arrInc a (k +' 1) -' arrInc a k
  arrSum (fun m => Nat.shiftLeft
    (cond (Nat.beq m (K +' 1)) (arrConst K (arrO +' 2 *' a.getD K 0 +' Nat.shiftLeft arrO 30))
      ((arrConst K (arrBase a K m +' arrSum (fun k => J k *' (K +' 2 *' k)) m -'
        Nat.shiftLeft (arrSum (fun k => J k *' K) m) 30) +' Nat.shiftLeft (arrKinks K 0 J) 30) -'
        arrKinks K 2 J)) (60 *' ((K +' 3) *' m))) (K +' 2)

/-- The lower table. Row 0 is the linear term of (3), or zero for the plus row, and row K+2 is
zero. -/
def arrLower (plus : Bool) (r : ℕ) (a : List ℕ) : ℕ :=
  let K := a.length -' 1
  let J := fun k => arrInc a k -' arrInc a (k +' 1)
  let z := arrO +' Nat.shiftLeft arrO 30
  arrSum (fun m => Nat.shiftLeft
    (cond (Nat.beq m 0) (arrConst K (cond plus z
        ((z +' Nat.div (2 *' a.getD K 0) r) -' Nat.shiftLeft (Nat.div (2 *' a.getD K 0) r) 30)))
      (cond (Nat.beq m (K +' 2)) (arrConst K z)
      ((arrConst K (arrBase a K m +' Nat.shiftLeft (arrSum (fun k => J k *' K) m) 30 -'
        arrSum (fun k => J k *' (K +' 2 *' k)) m) +' arrKinks K 2 J) -'
        Nat.shiftLeft (arrKinks K 0 J) 30))) (60 *' ((K +' 3) *' m))) (K +' 3)

/-- The increments, packed into 30 bits each. -/
def arrIncs (a : List ℕ) : ℕ :=
  arrSum (fun i => Nat.shiftLeft (arrInc a i) (30 *' i)) (a.length +' 1)

def arrField (E i : ℕ) : ℕ := Nat.land (Nat.shiftRight E (30 *' i)) 1073741823

/-! ### The conditions on a table -/

/-- The value of an entry at the knot (K, K+2i), with the shifts. -/
def arrAt (K e i : ℕ) : ℕ := arrLo e *' K +' arrHi e *' (K +' 2 *' i)

/-- Every row is convex, with its kinks at the knots, and lies above the profile. -/
def ArrUpper (a : List ℕ) (U : ℕ) : Prop :=
  let K := tablePieces a
  ∀ m < K+2, arrHi (arrEnt U (K+3) m 0) ≤ arrO ∧ arrO ≤ arrHi (arrEnt U (K+3) m (K+1)) ∧
    ∀ i < K+1, arrAt K (arrEnt U (K+3) m i) i = arrAt K (arrEnt U (K+3) m (i+1)) i ∧
      arrHi (arrEnt U (K+3) m i) ≤ arrHi (arrEnt U (K+3) m (i+1)) ∧
      2*K*a.getD i 0 + arrO*(2*K+2*i) ≤ arrAt K (arrEnt U (K+3) m i) i

/-- Every row is concave, with its kinks at the knots, and lies below the profile or is the linear
term of (3). -/
def ArrLower (plus : Bool) (r : ℕ) (a : List ℕ) (L : ℕ) : Prop :=
  let K := tablePieces a
  ∀ m < K+3, (∀ i < K+1, arrAt K (arrEnt L (K+3) m i) i = arrAt K (arrEnt L (K+3) m (i+1)) i ∧
      arrHi (arrEnt L (K+3) m (i+1)) ≤ arrHi (arrEnt L (K+3) m i)) ∧
    ((plus = false ∧ ∀ i < K+2, r*arrLo (arrEnt L (K+3) m i) = r*arrO + 2*a.getD K 0 ∧
        r*arrHi (arrEnt L (K+3) m i) + 2*a.getD K 0 = r*arrO) ∨
      (arrO ≤ arrHi (arrEnt L (K+3) m 0) ∧ arrHi (arrEnt L (K+3) m (K+1)) ≤ arrO ∧
        ∀ i < K+1, arrAt K (arrEnt L (K+3) m i) i ≤ 2*K*a.getD i 0 + arrO*(2*K+2*i)))

instance (a : List ℕ) (U : ℕ) : Decidable (ArrUpper a U) := by unfold ArrUpper; infer_instance

instance (plus : Bool) (r : ℕ) (a : List ℕ) (L : ℕ) : Decidable (ArrLower plus r a L) := by
  unfold ArrLower; infer_instance

/-! ### Cones of the pieces -/

/-- The pair (X,s) belongs to piece k, where 0 and K+1 are the two constant pieces. -/
def ArrCone (K k : ℕ) (X s : ℝ) : Prop :=
  0 ≤ X ∧ (∀ i < k, (K+2*i)*X ≤ K*s) ∧ ∀ i, k ≤ i → i ≤ K → K*s ≤ (K+2*i)*X

private theorem cone_exists {K : ℕ} {X : ℝ} (hX : 0 ≤ X) (s : ℝ) :
    ∃ k ≤ K+1, ArrCone K k X s := by
  have h (n : ℕ) : ∃ k ≤ n, (∀ i < k, (K+2*i)*X ≤ K*s) ∧ ∀ i, k ≤ i → i < n →
      K*s ≤ (K+2*i)*X := by
    induction n with
    | zero => exact ⟨0, le_rfl, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk, h1, h2⟩ := ih
      rcases le_total (K*s) ((K+2*n)*X) with h|h
      · refine ⟨k, by omega, h1, fun i hi hn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn|rfl
        exacts [h2 i hi hn, h]
      · refine ⟨n+1, le_rfl, fun i hi => le_trans ?_ h, fun i hi hn => absurd hn (by omega)⟩
        have : (i:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp hi
        gcongr
  obtain ⟨k, hk, h1, h2⟩ := h (K+1)
  exact ⟨k, hk, hX, h1, fun i hi hK => h2 i hi (by omega)⟩

/-- A sequence that rises up to k and then falls is largest at k. -/
theorem arr_peak {f : ℕ → ℝ} {n k : ℕ} (h1 : ∀ i < k, f i ≤ f (i+1))
    (h2 : ∀ i, k ≤ i → i < n → f (i+1) ≤ f i) {j : ℕ} (hj : j ≤ n) : f j ≤ f k := by
  rcases le_total j k with h|h
  · have : ∀ m, j ≤ m → m ≤ k → f j ≤ f m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m _ ih => exact fun hk => (ih (by omega)).trans (h1 m (by omega))
    exact this k h le_rfl
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hk ih => exact (h2 j hk (by omega)).trans (ih (by omega))

/-! ### The profile on one piece -/

/-- 2X·F((s-X)/X) in millionths. -/
def arrG (a : List ℕ) (X s : ℝ) : ℝ := 2000000*X*tableProfile a ((s-X)/X)

/-- The subtracted function of a row of (3) in the same form, with s = z - y. -/
def arrB (plus : Bool) (r : ℕ) (a : List ℕ) (X s : ℝ) : ℝ :=
  if plus then arrG a X s else max (arrG a X s) (2*a.getD (tablePieces a) 0*(X-s)/r)

variable {a : List ℕ} {X s : ℝ}

private theorem clamp_arg (hX : 0 < X) :
    tablePieces a * ((s-X)/X)/2 = (tablePieces a*s - tablePieces a*X)/(2*X) := by
  field_simp

theorem arrG_zero (h : s ≤ X) (hX : 0 < X) : arrG a X s = 0 := by
  rw [arrG, tableProfile_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hX.le), mul_zero]

theorem arrG_top (hv : TableValid a) (h : 3*X ≤ s) (hX : 0 < X) :
    arrG a X s = 2*a.getD (tablePieces a) 0*X := by
  rw [arrG, tableProfile_top hv ((le_div_iff₀ hX).mpr (by linarith)), tableMass]
  ring

private theorem arrG_piece (hv : TableValid a) (hX : 0 < X) {i : ℕ} (hi : i < tablePieces a)
    (h1 : (tablePieces a + 2*i)*X ≤ tablePieces a*s)
    (h2 : tablePieces a*s ≤ (tablePieces a + 2*(i+1:ℕ))*X) :
    arrG a X s = 2*a.getD i 0*X +
      (a.getD (i+1) 0 - a.getD i 0)*(tablePieces a*s - (tablePieces a + 2*i)*X) := by
  set u := (tablePieces a*s - tablePieces a*X)/(2*X) with hu
  push_cast at h2
  have hu1 : (i:ℝ) ≤ u := by rw [hu, le_div_iff₀ (by linarith)]; linarith
  have hu2 : u ≤ i+1 := by rw [hu, div_le_iff₀ (by linarith)]; linarith
  have hF : tableProfile a ((s-X)/X) = (a.getD i 0 : ℝ)/1000000 + tableStep a i*(u-i) := by
    rw [← tableStep_sum hv.2.1, tableProfile,
      ← sum_subset (range_subset_range.mpr (Nat.succ_le_iff.mpr hi))]
    · rw [sum_range_succ, clamp_arg hX, ← hu, min_eq_right (by linarith),
        max_eq_right (by linarith)]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have : (j:ℝ) + 1 ≤ i := by exact_mod_cast mem_range.mp hj
      rw [min_eq_left (by linarith), max_eq_right zero_le_one, mul_one]
    · intro j _ hj
      have : (i:ℝ) + 1 ≤ j := by exact_mod_cast not_lt.mp (mem_range.not.mp hj)
      rw [clamp_arg hX, ← hu, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  have hX2 : 2*X*u = tablePieces a*s - tablePieces a*X := by rw [hu]; field_simp
  rw [arrG, hF, tableStep]
  linear_combination ((a.getD (i+1) 0 : ℝ) - a.getD i 0)*hX2

/-! ### Rows and the profile -/

/-- The shifted value at a knot. -/
private theorem line_knot (K e i : ℕ) :
    arrLine e K (K+2*i) = (arrAt K e i : ℝ) - (arrO*(2*K+2*i) : ℕ) := by
  have : arrAt K e i = arrLo e*K + arrHi e*(K+2*i) := rfl
  rw [arrLine, this]; push_cast; ring

private theorem line_step {K e e' i : ℕ} (h : arrAt K e i = arrAt K e' i) (X s : ℝ) :
    K*(arrLine e' X s - arrLine e X s) =
      ((arrHi e':ℝ) - arrHi e)*(K*s - (K+2*i)*X) := by
  have h : ((arrLo e*K + arrHi e*(K+2*i) : ℕ) : ℝ) = (arrLo e'*K + arrHi e'*(K+2*i) : ℕ) :=
    congrArg _ h
  push_cast at h
  rw [arrLine, arrLine]
  linear_combination (-X)*h

/-- A form on the cone of piece i+1 from its values at the two knots. -/
private theorem line_split (K e i : ℕ) (X s : ℝ) :
    2*K*arrLine e X s = (K*s - (K+2*i)*X)*arrLine e K (K+2*(i+1:ℕ)) +
      ((K+2*(i+1:ℕ))*X - K*s)*arrLine e K (K+2*i) := by
  simp only [arrLine]; push_cast; ring

variable {U L m k r : ℕ} {plus : Bool}

local notation "K'" => tablePieces a

/-- On the cone of piece k the form k of an upper row is the largest. -/
private theorem upper_le (h : ArrUpper a U) (hK : 0 < K') (hm : m < K' + 2)
    (hc : ArrCone K' k X s) {j : ℕ} (hk : k ≤ K' + 1) (hj : j ≤ K' + 1) :
    arrLine (arrEnt U (K'+3) m j) X s ≤ arrLine (arrEnt U (K'+3) m k) X s := by
  have hK' : (0:ℝ) < K' := by exact_mod_cast hK
  refine arr_peak (f := fun j => arrLine (arrEnt U (K'+3) m j) X s) (n := K'+1) (fun i hi => ?_)
    (fun i hi hn => ?_) hj
  all_goals
    obtain ⟨e, g, -⟩ := (h m hm).2.2 i (by omega)
    have g : (arrHi (arrEnt U (K'+3) m i) : ℝ) ≤ arrHi (arrEnt U (K'+3) m (i+1)) :=
      Nat.cast_le.mpr g
    have e := line_step e X s
    rw [mul_sub] at e
    refine le_of_mul_le_mul_left ?_ hK'
  · linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (hc.2.1 i hi))]
  · linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (hc.2.2 i hi (by omega)))]

/-- On the cone of piece k the form k of a lower row is the smallest. -/
private theorem lower_le (h : ArrLower plus r a L) (hK : 0 < K') (hm : m < K' + 3)
    (hc : ArrCone K' k X s) {j : ℕ} (hk : k ≤ K' + 1) (hj : j ≤ K' + 1) :
    arrLine (arrEnt L (K'+3) m k) X s ≤ arrLine (arrEnt L (K'+3) m j) X s := by
  have hK' : (0:ℝ) < K' := by exact_mod_cast hK
  refine neg_le_neg_iff.mp (arr_peak (f := fun j => -arrLine (arrEnt L (K'+3) m j) X s) (n := K'+1)
    (fun i hi => ?_) (fun i hi hn => ?_) hj)
  all_goals
    obtain ⟨e, g⟩ := (h m hm).1 i (by omega)
    have g : (arrHi (arrEnt L (K'+3) m (i+1)) : ℝ) ≤ arrHi (arrEnt L (K'+3) m i) :=
      Nat.cast_le.mpr g
    have e := line_step e X s
    rw [mul_sub] at e
    refine neg_le_neg (le_of_mul_le_mul_left ?_ hK')
  · linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (hc.2.1 i hi))]
  · linarith [mul_nonneg (sub_nonneg.mpr g) (sub_nonneg.mpr (hc.2.2 i hi (by omega)))]

/-- The form of piece k in an upper row lies above the profile. -/
private theorem upper_base (hv : TableValid a) (h : ArrUpper a U) (hm : m < K' + 2) (hX : 0 < X)
    (hc : ArrCone K' k X s) (hk : k ≤ K' + 1) :
    arrG a X s ≤ arrLine (arrEnt U (K'+3) m k) X s := by
  have hK' : (0:ℝ) < K' := by exact_mod_cast hv.1
  obtain ⟨h0, h1, h⟩ := h m hm
  have hb (i : ℕ) (hi : i < K' + 1) :
      2*K'*a.getD i 0 ≤ arrLine (arrEnt U (K'+3) m i) K' (K'+2*i) ∧
      2*K'*a.getD i 0 ≤ arrLine (arrEnt U (K'+3) m (i+1)) K' (K'+2*i) := by
    have e := (h i hi).2.2
    have e : ((2*K'*a.getD i 0 + arrO*(2*K'+2*i) : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr e
    rw [line_knot, line_knot, ← (h i hi).1]
    push_cast at e ⊢
    constructor <;> linarith
  rcases Nat.eq_zero_or_pos k with rfl|hk0
  · have hs : s ≤ X := by
      have := hc.2.2 0 le_rfl (Nat.zero_le _)
      rw [Nat.cast_zero, mul_zero, add_zero] at this
      exact le_of_mul_le_mul_left this hK'
    have h0 : (arrHi (arrEnt U (K'+3) m 0) : ℝ) ≤ arrO := Nat.cast_le.mpr h0
    have := (hb 0 (by omega)).1
    rw [hv.2.1, arrLine] at this
    push_cast at this h0
    rw [arrG_zero hs hX, arrLine]
    push_cast
    have h2 : 0 ≤ (arrLo (arrEnt U (K'+3) m 0) : ℝ) - 536870912 +
        (arrHi (arrEnt U (K'+3) m 0) - 536870912) :=
      nonneg_of_mul_nonneg_right (by linarith) hK'
    nlinarith [mul_nonneg h2 hX.le, mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hs)]
  obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  have h2 := hc.2.1 i (by omega)
  rcases Nat.lt_or_ge i K' with hi|hi
  · have h3 := hc.2.2 (i+1) le_rfl (by omega)
    rw [arrG_piece hv hX hi h2 h3]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2*K')
    rw [line_split _ _ i]
    have e1 := mul_le_mul_of_nonneg_left (hb (i+1) (by omega)).1 (sub_nonneg.mpr h2)
    have e2 := mul_le_mul_of_nonneg_left (hb i (by omega)).2 (sub_nonneg.mpr h3)
    push_cast at e1 e2 ⊢
    linarith
  · obtain rfl : i = K' := by omega
    have hs : 3*X ≤ s := by
      refine le_of_mul_le_mul_left ?_ hK'
      linarith
    have h1 : (arrO:ℝ) ≤ arrHi (arrEnt U (K'+3) m (K'+1)) := Nat.cast_le.mpr h1
    have := (hb K' (by omega)).2
    rw [arrLine] at this
    rw [arrG_top hv hs hX, arrLine]
    have h2 : 0 ≤ (arrLo (arrEnt U (K'+3) m (K'+1)) : ℝ) - arrO +
        3*(arrHi (arrEnt U (K'+3) m (K'+1)) - arrO) - 2*a.getD K' 0 :=
      nonneg_of_mul_nonneg_right (by linarith) hK'
    nlinarith [mul_nonneg h2 hX.le, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hs)]

/-- The form of piece k in a lower row lies below the subtracted function. -/
private theorem lower_base (hv : TableValid a) (h : ArrLower plus r a L) (hr : 0 < r)
    (hm : m < K' + 3) (hX : 0 < X) (hc : ArrCone K' k X s) (hk : k ≤ K' + 1) :
    arrLine (arrEnt L (K'+3) m k) X s ≤ arrB plus r a X s := by
  have hK' : (0:ℝ) < K' := by exact_mod_cast hv.1
  obtain ⟨h, ⟨rfl, h'⟩|⟨h0, h1, h'⟩⟩ := h m hm
  · have hr : (0:ℝ) < r := by exact_mod_cast hr
    obtain ⟨e1, e2⟩ := h' k (by omega)
    have e1 : ((r*arrLo (arrEnt L (K'+3) m k) : ℕ) : ℝ) = (r*arrO + 2*a.getD K' 0 : ℕ) :=
      congrArg _ e1
    have e2 : ((r*arrHi (arrEnt L (K'+3) m k) + 2*a.getD K' 0 : ℕ) : ℝ) = (r*arrO : ℕ) :=
      congrArg _ e2
    rw [arrB, ite_eq_right (by simp)]
    refine le_max_of_le_right ((le_div_iff₀ hr).mpr (le_of_eq ?_))
    rw [arrLine]
    push_cast at e1 e2 ⊢
    linear_combination X*e1 + s*e2
  have hG : arrG a X s ≤ arrB plus r a X s := by
    unfold arrB; split_ifs
    exacts [le_rfl, le_max_left _ _]
  refine le_trans ?_ hG
  have hb (i : ℕ) (hi : i < K' + 1) :
      arrLine (arrEnt L (K'+3) m i) K' (K'+2*i) ≤ 2*K'*a.getD i 0 ∧
      arrLine (arrEnt L (K'+3) m (i+1)) K' (K'+2*i) ≤ 2*K'*a.getD i 0 := by
    have e : _ ≤ ((2*K'*a.getD i 0 + arrO*(2*K'+2*i) : ℕ) : ℝ) := Nat.cast_le.mpr (h' i hi)
    rw [line_knot, line_knot, ← (h i hi).1]
    push_cast at e ⊢
    constructor <;> linarith
  rcases Nat.eq_zero_or_pos k with rfl|hk0
  · have hs : s ≤ X := by
      have := hc.2.2 0 le_rfl (Nat.zero_le _)
      rw [Nat.cast_zero, mul_zero, add_zero] at this
      exact le_of_mul_le_mul_left this hK'
    have h0 : (arrO:ℝ) ≤ arrHi (arrEnt L (K'+3) m 0) := Nat.cast_le.mpr h0
    have := (hb 0 (by omega)).1
    rw [hv.2.1, arrLine] at this
    push_cast at this h0
    rw [arrG_zero hs hX, arrLine]
    push_cast
    have h2 : 0 ≤ -((arrLo (arrEnt L (K'+3) m 0) : ℝ) - 536870912 +
        (arrHi (arrEnt L (K'+3) m 0) - 536870912)) :=
      nonneg_of_mul_nonneg_right (by linarith) hK'
    nlinarith [mul_nonneg h2 hX.le, mul_nonneg (sub_nonneg.mpr h0) (sub_nonneg.mpr hs)]
  obtain ⟨i, rfl⟩ : ∃ i, k = i+1 := ⟨k-1, by omega⟩
  have h2 := hc.2.1 i (by omega)
  rcases Nat.lt_or_ge i K' with hi|hi
  · have h3 := hc.2.2 (i+1) le_rfl (by omega)
    rw [arrG_piece hv hX hi h2 h3]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 2*K')
    rw [line_split _ _ i]
    have e1 := mul_le_mul_of_nonneg_left (hb (i+1) (by omega)).1 (sub_nonneg.mpr h2)
    have e2 := mul_le_mul_of_nonneg_left (hb i (by omega)).2 (sub_nonneg.mpr h3)
    push_cast at e1 e2 ⊢
    linarith
  · obtain rfl : i = K' := by omega
    have hs : 3*X ≤ s := by
      refine le_of_mul_le_mul_left ?_ hK'
      linarith
    have h1 : (arrHi (arrEnt L (K'+3) m (K'+1)) : ℝ) ≤ arrO := Nat.cast_le.mpr h1
    have := (hb K' (by omega)).2
    rw [arrLine] at this
    rw [arrG_top hv hs hX, arrLine]
    have h2 : 0 ≤ -((arrLo (arrEnt L (K'+3) m (K'+1)) : ℝ) - arrO +
        3*(arrHi (arrEnt L (K'+3) m (K'+1)) - arrO) - 2*a.getD K' 0) :=
      nonneg_of_mul_nonneg_right (by linarith) hK'
    nlinarith [mul_nonneg h2 hX.le, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hs)]

/-! ### Three points -/

variable {X₁ X₂ X₃ s₁ s₂ s₃ μ₁ μ₂ μ₃ : ℝ} {k₁ k₂ k₃ : ℕ}

private theorem line_comb (e : ℕ) : arrLine e (μ₁*X₁ + μ₂*X₂ + μ₃*X₃) (μ₁*s₁ + μ₂*s₂ + μ₃*s₃) =
    μ₁*arrLine e X₁ s₁ + μ₂*arrLine e X₂ s₂ + μ₃*arrLine e X₃ s₃ := by
  simp only [arrLine]; ring

/-- A convex row bounds the profile at a combination of three points by its values there. -/
theorem ArrUpper.comb (h : ArrUpper a U) (hv : TableValid a) (hm : m < K' + 2)
    (h₁ : ArrCone K' k₁ X₁ s₁) (h₂ : ArrCone K' k₂ X₂ s₂) (h₃ : ArrCone K' k₃ X₃ s₃)
    (hk₁ : k₁ ≤ K' + 1) (hk₂ : k₂ ≤ K' + 1) (hk₃ : k₃ ≤ K' + 1)
    (m₁ : 0 ≤ μ₁) (m₂ : 0 ≤ μ₂) (m₃ : 0 ≤ μ₃) (hX : 0 < μ₁*X₁ + μ₂*X₂ + μ₃*X₃) :
    arrG a (μ₁*X₁ + μ₂*X₂ + μ₃*X₃) (μ₁*s₁ + μ₂*s₂ + μ₃*s₃) ≤
      μ₁*arrLine (arrEnt U (K'+3) m k₁) X₁ s₁ + μ₂*arrLine (arrEnt U (K'+3) m k₂) X₂ s₂ +
        μ₃*arrLine (arrEnt U (K'+3) m k₃) X₃ s₃ := by
  obtain ⟨k, hk, hc⟩ := cone_exists (K := K') hX.le (μ₁*s₁ + μ₂*s₂ + μ₃*s₃)
  refine (upper_base hv h hm hX hc hk).trans ?_
  rw [line_comb]
  have e₁ := mul_le_mul_of_nonneg_left (upper_le h hv.1 hm h₁ hk₁ hk) m₁
  have e₂ := mul_le_mul_of_nonneg_left (upper_le h hv.1 hm h₂ hk₂ hk) m₂
  have e₃ := mul_le_mul_of_nonneg_left (upper_le h hv.1 hm h₃ hk₃ hk) m₃
  linarith

/-- A concave row bounds the subtracted function at a combination of three points. -/
theorem ArrLower.comb (h : ArrLower plus r a L) (hv : TableValid a) (hr : 0 < r) (hm : m < K' + 3)
    (h₁ : ArrCone K' k₁ X₁ s₁) (h₂ : ArrCone K' k₂ X₂ s₂) (h₃ : ArrCone K' k₃ X₃ s₃)
    (hk₁ : k₁ ≤ K' + 1) (hk₂ : k₂ ≤ K' + 1) (hk₃ : k₃ ≤ K' + 1)
    (m₁ : 0 ≤ μ₁) (m₂ : 0 ≤ μ₂) (m₃ : 0 ≤ μ₃) (hX : 0 < μ₁*X₁ + μ₂*X₂ + μ₃*X₃) :
    μ₁*arrLine (arrEnt L (K'+3) m k₁) X₁ s₁ + μ₂*arrLine (arrEnt L (K'+3) m k₂) X₂ s₂ +
        μ₃*arrLine (arrEnt L (K'+3) m k₃) X₃ s₃ ≤
      arrB plus r a (μ₁*X₁ + μ₂*X₂ + μ₃*X₃) (μ₁*s₁ + μ₂*s₂ + μ₃*s₃) := by
  obtain ⟨k, hk, hc⟩ := cone_exists (K := K') hX.le (μ₁*s₁ + μ₂*s₂ + μ₃*s₃)
  refine le_trans ?_ (lower_base hv h hr hm hX hc hk)
  rw [line_comb]
  have e₁ := mul_le_mul_of_nonneg_left (lower_le h hv.1 hm h₁ hk₁ hk) m₁
  have e₂ := mul_le_mul_of_nonneg_left (lower_le h hv.1 hm h₂ hk₂ hk) m₂
  have e₃ := mul_le_mul_of_nonneg_left (lower_le h hv.1 hm h₃ hk₃ hk) m₃
  linarith

/-! ### The slope bound -/

/-- The ramps add up to a single ramp of length k. -/
private theorem ramp_sum (m : ℕ) (u : ℝ) :
    ∑ i ∈ range m, max 0 (min 1 (u - i)) = max 0 (min (m:ℝ) u) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
    rw [sum_range_succ, ih]
    push_cast
    rcases le_total u m with h|h
    · rw [min_eq_right h, min_eq_right (by linarith : u ≤ m+1),
        min_eq_right (by linarith : u-m ≤ 1), max_eq_left (by linarith : u-m ≤ 0), add_zero]
    rcases le_total u (m+1) with h'|h'
    · rw [min_eq_left h, min_eq_right h', min_eq_right (by linarith : u-m ≤ 1),
        max_eq_right (by linarith : 0 ≤ u-m), max_eq_right hm, max_eq_right (by linarith)]
      ring
    · rw [min_eq_left h, min_eq_left h', min_eq_left (by linarith : 1 ≤ u-m),
        max_eq_right hm, max_eq_right zero_le_one, max_eq_right (by linarith)]

private theorem ramp_lip {c u v : ℝ} (h : v ≤ u) :
    max 0 (min c u) - max 0 (min c v) ≤ u - v := by
  have e : max 0 (min c u) ≤ max 0 (min c v) + (u - v) := by
    refine max_le (by linarith [le_max_left 0 (min c v)]) ?_
    rcases le_total c v with g|g
    · linarith [min_le_left c u, le_max_right 0 (min c v), min_eq_left g]
    · linarith [min_le_right c u, le_max_right 0 (min c v), min_eq_right g]
  linarith

/-- The increase of the profile from the largest increment on the pieces i₀, …, i₁ it meets. -/
theorem arrG_slope (hv : TableValid a) (hX : 0 < X) {t : ℝ} (hts : t ≤ s) {i₀ i₁ S : ℕ}
    (h0 : ∀ i < i₀, (K'+2*i)*X ≤ K'*t) (h1 : ∀ i, i₁ ≤ i → i ≤ K' → K'*s ≤ (K'+2*i)*X)
    (hS : ∀ i, i₀ ≤ i → i ≤ i₁ → arrInc a i ≤ S) :
    arrG a X s - arrG a X t ≤ K'*S*(s-t) := by
  have hK' : (0:ℝ) < K' := by exact_mod_cast hv.1
  have h2X : 0 < 2*X := by linarith
  set u := (K'*s - K'*X)/(2*X) with hu
  set v := (K'*t - K'*X)/(2*X) with hv'
  have hvu : v ≤ u := by rw [hu, hv']; gcongr
  have hc (j : ℕ) : max 0 (min 1 (v-j)) ≤ max 0 (min 1 (u-j)) := by gcongr
  have hF : tableProfile a ((s-X)/X) - tableProfile a ((t-X)/X) ≤ (S:ℝ)/1000000 * (u - v) := by
    simp only [tableProfile, clamp_arg hX, ← hu, ← hv']
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ j ∈ range K', (S:ℝ)/1000000*(max 0 (min 1 (u-j)) - max 0 (min 1 (v-j))) := by
          refine sum_le_sum fun j hj => ?_
          have hj := mem_range.mp hj
          rw [← mul_sub]
          rcases Nat.lt_or_ge (j+1) i₀ with h|h
          · have := h0 (j+1) h
            push_cast at this
            have e : (j:ℝ) + 1 ≤ v := by rw [hv', le_div_iff₀ h2X]; linarith
            rw [min_eq_left (by linarith), min_eq_left (by linarith), sub_self, mul_zero, mul_zero]
          rcases Nat.lt_or_ge i₁ (j+1) with h'|h'
          · have := h1 j (by omega) hj.le
            have e : u ≤ j := by rw [hu, div_le_iff₀ h2X]; linarith
            rw [max_eq_left ((min_le_right _ _).trans (by linarith)),
              max_eq_left ((min_le_right _ _).trans (by linarith)), sub_self, mul_zero, mul_zero]
          · refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr (hc j))
            have e : a.getD (j+1) 0 - a.getD j 0 ≤ S := hS (j+1) h h'
            have e : a.getD (j+1) 0 ≤ S + a.getD j 0 := by omega
            have e : (a.getD (j+1) 0 : ℝ) ≤ S + a.getD j 0 := by exact_mod_cast e
            exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
      _ ≤ _ := by
          rw [← mul_sum, sum_sub_distrib, ramp_sum, ramp_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact ramp_lip hvu
  have e : 2*X*(u - v) = K'*(s-t) := by rw [hu, hv']; field_simp; ring
  calc _ = 2000000*X*(tableProfile a ((s-X)/X) - tableProfile a ((t-X)/X)) := by
        rw [arrG, arrG]; ring
    _ ≤ 2000000*X*((S:ℝ)/1000000*(u-v)) := mul_le_mul_of_nonneg_left hF (by positivity)
    _ = _ := by linear_combination (S:ℝ)*e

end LonelyRunner.Gain55
