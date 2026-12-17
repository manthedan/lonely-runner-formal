module

public import Gain55.ArrangeTables
public import Gain55.ExteriorTables

@[expose] public section

/-!
A finite check for the bounded boxes of §9, by subdivision into triangles.

For a row with primary coordinate x the numerator 2·10⁶·xy·R(x,y) is a sum over j of positive parts
of differences F - max(F, linear), each homogeneous in (x,y,z) with z = 2j. On a triangle with
vertices v₁, v₂, v₃ every term is at most the affine function with vertex values b₁, b₂, b₃ read off
from the line tables of `ArrangeTables`, or from the largest slope. The function (d_p(B)-d_p(A))
of (9) is -p(p-1)xy plus a difference of convex piecewise linear functions, and is treated in the
same way. If B₁, B₂, B₃ are the sums at the vertices (X_i,Y_i)/Q_i, then

  B_i Q_j + B_j Q_i ≤ C (X_i Y_j + X_j Y_i)   for i ≤ j

gives the bound C on the whole triangle. A certificate is a tree of cuts of a triangle.

All numbers are natural and every intermediate value is forced by a recursor, so that the kernel
evaluates the check with its arithmetic on literals.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### The check -/

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " /' " => Nat.div

/-- Evaluate n before it is substituted. -/
def arrForce {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  @Nat.rec (fun _ => α) (f 0) (fun m _ => f (Nat.succ m)) n

def arrSel {α : Type} (c : Bool) (t e : α) : α := @Bool.rec (fun _ => α) e t c

def arrMin (a b : ℕ) : ℕ := arrSel (Nat.ble a b) a b
def arrMax (a b : ℕ) : ℕ := arrSel (Nat.ble a b) b a

/-- A point (x/q, y/q). -/
structure ArrPt where
  (x y q : ℕ)

def arrMk {α : Type} (x y q : ℕ) (k : ArrPt → α) : α :=
  arrForce x fun x => arrForce y fun y => arrForce q fun q => k ⟨x, y, q⟩

/-- The piece of s/X, that is of the argument (s-X)/X. -/
def arrPc (K X s : ℕ) : ℕ :=
  arrSel (Nat.ble s X) 0 (arrSel (Nat.ble (3 *' X) s) (K +' 1) (K *' (s -' X) /' (2 *' X) +' 1))

/-- The common piece of three vertices, or a substitute. -/
def arrPick (i j k e : ℕ) : ℕ := arrSel (Nat.beq i j) (arrSel (Nat.beq j k) i e) e

/-- The value of the forms u at z+Y and l at z-Y, with truncated subtraction. -/
def arrTv (u l X Y z : ℕ) : ℕ :=
  (arrLo u *' X +' arrHi u *' (z +' Y) +' arrHi l *' Y) -'
    (arrLo l *' X +' arrHi l *' z +' 1073741824 *' Y)

/-- The largest of n increments from i₀ on. -/
def arrTop (E i₀ n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun i s => arrForce s fun s => arrForce (arrField E (i₀ +' i)) fun e =>
    arrMax s e) n

/-- A row: pieces, the two tables, the increments, the weight and the grid. -/
structure ArrRow where
  (K U L E w : ℕ)
  g : ExtKind
  r : ℕ
  plus : Bool

/-- The continuation of a computation with three vertex values. -/
abbrev ArrCont := ℕ → ℕ → ℕ → Bool

/-- The slope bound replaces t₁, t₂, t₃ if it is smaller. -/
def arrSlope (R : ArrRow) (y₁ y₂ y₃ i₀ i₁ t₁ t₂ t₃ : ℕ) (k : ArrCont) : Bool :=
  arrForce (2 *' R.K *' arrTop R.E i₀ (i₁ +' 1 -' i₀)) fun c =>
  arrForce (c *' y₁) fun s₁ => arrForce (c *' y₂) fun s₂ => arrForce (c *' y₃) fun s₃ =>
  arrSel (Nat.ble t₁ (4 *' s₁)) (arrSel (Nat.ble t₂ (4 *' s₂)) (arrSel (Nat.ble t₃ (4 *' s₃))
    (arrSel (Nat.ble (t₁ +' t₂ +' t₃) (s₁ +' s₂ +' s₃)) (k t₁ t₂ t₃) (k s₁ s₂ s₃))
    (k s₁ s₂ s₃)) (k s₁ s₂ s₃)) (k s₁ s₂ s₃)

/-- The vertex values of the term with index n. The flags say that some x or y vanishes. -/
def arrTerm (R : ArrRow) (n : ℕ) (ox oy : Bool) (A B C : ArrPt) (k : ArrCont) : Bool :=
  arrForce (2 *' n *' A.q) fun z₁ => arrForce (2 *' n *' B.q) fun z₂ =>
  arrForce (2 *' n *' C.q) fun z₃ =>
  arrForce (arrPc R.K A.x (z₁ +' A.y)) fun h₁ => arrForce (arrPc R.K B.x (z₂ +' B.y)) fun h₂ =>
  arrForce (arrPc R.K C.x (z₃ +' C.y)) fun h₃ =>
  arrForce (arrPc R.K A.x (z₁ -' A.y)) fun l₁ => arrForce (arrPc R.K B.x (z₂ -' B.y)) fun l₂ =>
  arrForce (arrPc R.K C.x (z₃ -' C.y)) fun l₃ =>
  arrForce (arrPick h₁ h₂ h₃ (arrSel ox (R.K +' 1)
    (arrPc R.K (A.x +' B.x +' C.x) (z₁ +' z₂ +' z₃ +' (A.y +' B.y +' C.y))))) fun m =>
  arrForce (arrPick l₁ l₂ l₃ (arrSel ox (R.K +' 2)
    (arrPc R.K (A.x +' B.x +' C.x) (z₁ +' z₂ +' z₃ -' (A.y +' B.y +' C.y))))) fun l =>
  arrForce (arrTv (arrEnt R.U (R.K +' 3) m h₁) (arrEnt R.L (R.K +' 3) l l₁) A.x A.y z₁) fun t₁ =>
  arrForce (arrTv (arrEnt R.U (R.K +' 3) m h₂) (arrEnt R.L (R.K +' 3) l l₂) B.x B.y z₂) fun t₂ =>
  arrForce (arrTv (arrEnt R.U (R.K +' 3) m h₃) (arrEnt R.L (R.K +' 3) l l₃) C.x C.y z₃) fun t₃ =>
  arrSel oy (arrSlope R A.y B.y C.y (arrMin l₁ (arrMin l₂ l₃)) (arrMax h₁ (arrMax h₂ h₃))
    t₁ t₂ t₃ k) (k t₁ t₂ t₃)

/-- The indices of positive weight. -/
def arrLive (g : ExtKind) (n : ℕ) : Bool :=
  @ExtKind.rec (fun _ => Bool) true (fun p => Nat.beq (Nat.mod n p) 0)
    (fun p => arrSel (Nat.beq (Nat.mod n p) 0) false true) g

/-- The weight of these indices times p(p-1). -/
def arrWeight (p : ℕ) (g : ExtKind) : ℕ :=
  @ExtKind.rec (fun _ => ℕ) (p *' (p -' 1)) (fun _ => p *' p *' (p -' 1)) (fun _ => p *' p) g

/-- Add the terms with indices t₀+1, …, t₀+n. -/
def arrLoop (R : ArrRow) (t₀ : ℕ) (ox oy : Bool) (A B C : ArrPt) (n : ℕ) :
    ℕ → ℕ → ℕ → ArrCont → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ArrCont → Bool) (fun b₁ b₂ b₃ k => k b₁ b₂ b₃)
    (fun i ih b₁ b₂ b₃ k => arrForce (t₀ +' i +' 1) fun n =>
      arrSel (arrLive R.g n)
        (arrTerm R n ox oy A B C fun t₁ t₂ t₃ =>
          arrForce (b₁ +' R.w *' t₁) fun b₁ => arrForce (b₂ +' R.w *' t₂) fun b₂ =>
          arrForce (b₃ +' R.w *' t₃) fun b₃ => ih b₁ b₂ b₃ k)
        (ih b₁ b₂ b₃ k)) n

/-- The last index with a nonzero term. -/
def arrLast (A B C : ArrPt) : ℕ :=
  arrMax ((3 *' A.x +' A.y) /' (2 *' A.q)) (arrMax ((3 *' B.x +' B.y) /' (2 *' B.q))
    ((3 *' C.x +' C.y) /' (2 *' C.q)))

/-- Indices up to this one have no term, since z ≤ x-y, or z ≤ y-(r-1)x if there is a linear
term. -/
def arrFirst (r : ℕ) (plus : Bool) (A B C : ArrPt) : ℕ :=
  arrMax (arrMin ((A.x -' A.y) /' (2 *' A.q)) (arrMin ((B.x -' B.y) /' (2 *' B.q))
    ((C.x -' C.y) /' (2 *' C.q))))
  (arrSel plus 0 (arrMin ((A.y -' (r -' 1) *' A.x) /' (2 *' A.q))
    (arrMin ((B.y -' (r -' 1) *' B.x) /' (2 *' B.q)) ((C.y -' (r -' 1) *' C.x) /' (2 *' C.q)))))

def arrRow (R : ArrRow) (A B C : ArrPt) (b₁ b₂ b₃ : ℕ) (k : ArrCont) : Bool :=
  arrForce (arrFirst R.r R.plus A B C) fun t₀ =>
    arrLoop R t₀ (Nat.beq (A.x *' B.x *' C.x) 0) (Nat.beq (A.y *' B.y *' C.y) 0) A B C
      (arrLast A B C -' t₀) b₁ b₂ b₃ k

def arrRows (A B C : ArrPt) (l : List ArrRow) : ℕ → ℕ → ℕ → ArrCont → Bool :=
  @List.rec ArrRow (fun _ => ℕ → ℕ → ℕ → ArrCont → Bool) (fun b₁ b₂ b₃ k => k b₁ b₂ b₃)
    (fun R _ ih b₁ b₂ b₃ k => arrRow R A B C b₁ b₂ b₃ fun b₁ b₂ b₃ => ih b₁ b₂ b₃ k) l

/-- The line of p(p-1)t² - d_p(t) on m ≤ pt ≤ m+1, as slope in 2t and subtracted constant. -/
def arrPiece {α : Type} (p m : ℕ) (k : ℕ → ℕ → α) : α :=
  arrForce (m /' p) fun n => arrForce (p *' (m -' n)) fun h =>
  arrForce (m *' (m +' 1) -' p *' (n *' (n +' 1))) fun c => k h c

/-- Add the vertex values of the shift term. -/
def arrShift (p k₂ : ℕ) (A B C : ArrPt) (b₁ b₂ b₃ : ℕ) (k : ArrCont) : Bool :=
  arrPiece p (p *' (A.x +' A.y) /' (2 *' A.q)) fun h₁ c₁ =>
  arrPiece p (p *' (B.x +' B.y) /' (2 *' B.q)) fun h₂ c₂ =>
  arrPiece p (p *' (C.x +' C.y) /' (2 *' C.q)) fun h₃ c₃ =>
  arrPiece p (p *' (A.y +' B.y +' C.y -' (A.x +' B.x +' C.x)) /' (2 *' (A.q +' B.q +' C.q)))
    fun h c =>
  arrForce (b₁ +' k₂ *' ((h₁ *' (A.x +' A.y) +' c *' A.q +' h *' A.x) -'
    (c₁ *' A.q +' h *' A.y))) fun b₁ =>
  arrForce (b₂ +' k₂ *' ((h₂ *' (B.x +' B.y) +' c *' B.q +' h *' B.x) -'
    (c₂ *' B.q +' h *' B.y))) fun b₂ =>
  arrForce (b₃ +' k₂ *' ((h₃ *' (C.x +' C.y) +' c *' C.q +' h *' C.x) -'
    (c₃ *' C.q +' h *' C.y))) fun b₃ => k b₁ b₂ b₃

def arrAnd (a b : Bool) : Bool := arrSel a b false

/-- The test at two vertices. -/
def arrPair (D : ℕ) (A B : ArrPt) (b₁ b₂ : ℕ) : Bool :=
  Nat.ble (b₁ *' B.q +' b₂ *' A.q) (D *' (A.x *' B.y +' B.x *' A.y))

def arrFinal (D : ℕ) (A B C : ArrPt) (b₁ b₂ b₃ : ℕ) : Bool :=
  arrAnd (arrPair D A A b₁ b₁) <| arrAnd (arrPair D B B b₂ b₂) <| arrAnd (arrPair D C C b₃ b₃) <|
  arrAnd (arrPair D A B b₁ b₂) <| arrAnd (arrPair D B C b₂ b₃) (arrPair D A C b₁ b₃)

/-- The test of a triangle. -/
def arrLeaf (p k D : ℕ) (f g : List ArrRow) (A B C : ArrPt) : Bool :=
  arrAnd (Nat.ble 1 A.q) <| arrAnd (Nat.ble 1 B.q) <| arrAnd (Nat.ble 1 C.q) <|
  arrRows A B C f 0 0 0 fun b₁ b₂ b₃ =>
  arrMk A.y A.x A.q fun A' => arrMk B.y B.x B.q fun B' => arrMk C.y C.x C.q fun C' =>
  arrRows A' B' C' g b₁ b₂ b₃ fun b₁ b₂ b₃ =>
  arrSel (Nat.beq k 0) (arrFinal D A B C b₁ b₂ b₃)
    (arrShift p (2 *' k) A B C b₁ b₂ b₃ (arrFinal D A B C))

/-- A subdivision of a triangle ABC. The constructors cut the edges AB, BC, CA at the point with
the given barycentric weights, or cut at an interior point. -/
inductive ArrTree
  | o
  | a (i j : ℕ) (s t : ArrTree)
  | b (i j : ℕ) (s t : ArrTree)
  | c (i j : ℕ) (s t : ArrTree)
  | d (i j k : ℕ) (s t u : ArrTree)

/-- The reduced point iA + jB + kC. -/
def arrMix (i j k : ℕ) (A B C : ArrPt) (f : ArrPt → Bool) : Bool :=
  arrForce (i *' A.x +' j *' B.x +' k *' C.x) fun x =>
  arrForce (i *' A.y +' j *' B.y +' k *' C.y) fun y =>
  arrForce (i *' A.q +' j *' B.q +' k *' C.q) fun q =>
  arrForce (Nat.gcd x (Nat.gcd y q)) fun g => arrMk (x /' g) (y /' g) (q /' g) f

/-- Test all triangles of a subdivision. -/
def arrCheck (leaf : ArrPt → ArrPt → ArrPt → Bool) (t : ArrTree) : ArrPt → ArrPt → ArrPt → Bool :=
  @ArrTree.rec (fun _ => ArrPt → ArrPt → ArrPt → Bool) leaf
    (fun i j _ _ s t A B C => arrAnd (Nat.ble 1 (i +' j)) <|
      arrMix i j 0 A B C fun D => arrAnd (s D B C) (t A D C))
    (fun i j _ _ s t A B C => arrAnd (Nat.ble 1 (i +' j)) <|
      arrMix 0 i j A B C fun D => arrAnd (s A D C) (t A B D))
    (fun i j _ _ s t A B C => arrAnd (Nat.ble 1 (i +' j)) <|
      arrMix j 0 i A B C fun D => arrAnd (s D B C) (t A B D))
    (fun i j k _ _ _ s t u A B C =>
      arrAnd (Nat.ble 1 i) <| arrAnd (Nat.ble 1 j) <| arrAnd (Nat.ble 1 k) <|
      arrMix i j k A B C fun D => arrAnd (s D B C) (arrAnd (t A D C) (u A B D))) t

/-- The data of a test as in `ExtTest`, with the multiplier k and the cap in millionths. -/
structure ArrTest where
  (r p k cap : ℕ)
  plus : Bool
  fwd : List (List ℕ × ExtKind)
  rev : List (List ℕ × ExtKind)

/-- The tables of the components, evaluated once. -/
def arrOpen (p r : ℕ) (plus : Bool) (l : List (List ℕ × ExtKind)) :
    (List ArrRow → Bool) → Bool :=
  @List.rec (List ℕ × ExtKind) (fun _ => (List ArrRow → Bool) → Bool) (fun k => k [])
    (fun c _ ih k => arrForce (tablePieces c.1) fun K => arrForce (arrUpper c.1) fun U =>
      arrForce (arrLower plus r c.1) fun L => arrForce (arrIncs c.1) fun E =>
      arrForce (arrWeight p c.2) fun w => ih fun l => k (⟨K, U, L, E, w, c.2, r, plus⟩ :: l)) l

/-- The check of a test on a triangle ABC with a subdivision. -/
def ArrTest.check (t : ArrTest) (A B C : ArrPt) (s : ArrTree) : Bool :=
  arrOpen t.p t.r false t.fwd fun f => arrOpen t.p t.r t.plus t.rev fun g =>
  arrForce (2 *' (t.p *' (t.p -' 1)) *' (t.cap +' t.k)) fun D =>
  arrCheck (arrLeaf t.p t.k D f g) s A B C

/-! ### Evaluation of the check -/

theorem arrForce_eq {α : Type} (n : ℕ) (f : ℕ → α) : arrForce n f = f n := by cases n <;> rfl

theorem arrSel_eq {α : Type} (c : Bool) (t e : α) : arrSel c t e = if c = true then t else e := by
  cases c <;> rfl

theorem arr_ble_iff (a b : ℕ) : (Nat.ble a b = true) = (a ≤ b) := Nat.ble_eq

theorem arrAnd_iff (a b : Bool) : (arrAnd a b = true) = (a = true ∧ b = true) := by
  cases a <;> simp [arrAnd, arrSel]

private theorem arrMax_eq (a b : ℕ) : arrMax a b = max a b := by
  simp only [arrMax, arrSel_eq, arr_ble_iff, max_def]

private theorem arrMin_eq (a b : ℕ) : arrMin a b = min a b := by
  simp only [arrMin, arrSel_eq, arr_ble_iff, min_def]

theorem arrMk_eq {α : Type} (x y q : ℕ) (k : ArrPt → α) : arrMk x y q k = k ⟨x, y, q⟩ := by
  simp only [arrMk, arrForce_eq]

theorem arrPiece_eq {α : Type} (p m : ℕ) (k : ℕ → ℕ → α) :
    arrPiece p m k = k (p*(m-m/p)) (m*(m+1) - p*(m/p*(m/p+1))) := by
  simp only [arrPiece, arrForce_eq]; rfl

/-! ### Pieces at a vertex -/

private theorem pc_le {K : ℕ} (hK : 0 < K) (X s : ℕ) : arrPc K X s ≤ K+1 := by
  simp only [arrPc, arrSel_eq, arr_ble_iff, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  split_ifs with h1 h2
  · exact Nat.zero_le _
  · exact le_rfl
  · have : K*(s-X)/(2*X) < K := Nat.div_lt_of_lt_mul (by
      rw [mul_comm (2*X)]; exact Nat.mul_lt_mul_of_pos_left (by omega) hK)
    exact Nat.succ_le_succ this.le

private theorem pc_cone {K : ℕ} (X s : ℕ) : ArrCone K (arrPc K X s) X s := by
  simp only [arrPc, arrSel_eq, arr_ble_iff, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  refine ⟨Nat.cast_nonneg _, ?_⟩
  split_ifs with h1 h2
  · refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ _ => ?_⟩
    have : K*s ≤ (K+2*i)*X := Nat.mul_le_mul (by omega) h1
    exact_mod_cast this
  · refine ⟨fun i hi => ?_, fun i hi hi' => by omega⟩
    have : (K+2*i)*X ≤ K*s := calc
      _ ≤ (3*K)*X := Nat.mul_le_mul_right _ (by omega)
      _ = K*(3*X) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  · set d := K*(s-X)/(2*X) with hd
    have hX : 0 < 2*X := by omega
    have e1 : d*(2*X) ≤ K*(s-X) := Nat.div_mul_le_self _ _
    have e2 : K*(s-X) < (d+1)*(2*X) := by
      rw [mul_comm (d+1)]; exact Nat.lt_mul_div_succ _ hX
    have e3 : K*s = K*X + K*(s-X) := by rw [← Nat.mul_add]; congr 1; omega
    refine ⟨fun i hi => ?_, fun i hi _ => ?_⟩
    · have hi : i ≤ d := Nat.lt_succ_iff.mp hi
      have : (K+2*i)*X ≤ K*s := by nlinarith [Nat.mul_le_mul_right (2*X) hi]
      exact_mod_cast this
    · have hi : d+1 ≤ i := hi
      have : K*s ≤ (K+2*i)*X := by nlinarith [Nat.mul_le_mul_right (2*X) hi]
      exact_mod_cast this

/-- The piece of z - Y, also when this number is negative. -/
private theorem pc_cone_sub {K : ℕ} (X Y z : ℕ) : ArrCone K (arrPc K X (z-Y)) X ((z:ℝ)-Y) := by
  rcases le_total Y z with h|h
  · rw [← Nat.cast_sub h]; exact pc_cone X (z-Y)
  · rw [Nat.sub_eq_zero_of_le h]
    have h : (z:ℝ) ≤ Y := by exact_mod_cast h
    have h0 : arrPc K X 0 = 0 := by simp [arrPc, arrSel_eq]
    rw [h0]
    refine ⟨Nat.cast_nonneg _, fun i hi => absurd hi (Nat.not_lt_zero i), fun i _ _ => ?_⟩
    exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (by positivity)

theorem arr_sub_le_cast (a b : ℕ) : (a:ℝ) - b ≤ (a-b : ℕ) := by
  rcases le_total b a with h|h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, sub_nonpos]; exact_mod_cast h

private theorem tv_le (u l X Y z : ℕ) :
    arrLine u X ((z:ℝ)+Y) - arrLine l X ((z:ℝ)-Y) ≤ arrTv u l X Y z := by
  refine le_trans (le_of_eq ?_) (arr_sub_le_cast _ _)
  simp only [arrLine, Nat.add_eq, Nat.mul_eq]
  push_cast
  ring

/-! ### One term -/

/-- The grids allowed in a test at p. -/
def ArrKind (p : ℕ) : ExtKind → Prop
  | .full => True
  | .mult q => q = p
  | .non q => q = p

instance (p : ℕ) (g : ExtKind) : Decidable (ArrKind p g) := by
  cases g <;> unfold ArrKind <;> infer_instance

/-- The conditions on a component. -/
def ArrOK (p r : ℕ) (plus : Bool) (c : List ℕ × ExtKind) : Prop :=
  TableValid c.1 ∧ ArrUpper c.1 (arrUpper c.1) ∧ ArrLower plus r c.1 (arrLower plus r c.1) ∧
    (∀ i < tablePieces c.1 + 2, arrField (arrIncs c.1) i = arrInc c.1 i) ∧ ArrKind p c.2

instance (p r : ℕ) (plus : Bool) (c : List ℕ × ExtKind) : Decidable (ArrOK p r plus c) := by
  unfold ArrOK; infer_instance

/-- The row of a component. -/
def arrRowOf (p r : ℕ) (plus : Bool) (c : List ℕ × ExtKind) : ArrRow :=
  ⟨tablePieces c.1, arrUpper c.1, arrLower plus r c.1, arrIncs c.1, arrWeight p c.2, c.2, r, plus⟩

/-- The term H(x,y;z) of (3) in millionths, times two. -/
def arrH (plus : Bool) (r : ℕ) (a : List ℕ) (x y z : ℝ) : ℝ :=
  max 0 (arrG a x (z+y) - arrB plus r a x (z-y))

/-- Nonnegative weights expressing (x,y) by three points. -/
structure ArrWt (A B C : ArrPt) (x y μ₁ μ₂ μ₃ : ℝ) : Prop where
  h₁ : 0 ≤ μ₁
  h₂ : 0 ≤ μ₂
  h₃ : 0 ≤ μ₃
  x : x = μ₁*A.x + μ₂*B.x + μ₃*C.x
  y : y = μ₁*A.y + μ₂*B.y + μ₃*C.y
  q : 1 = μ₁*A.q + μ₂*B.q + μ₃*C.q

variable {p r : ℕ} {plus : Bool} {c : List ℕ × ExtKind} {A B C : ArrPt} {x y μ₁ μ₂ μ₃ : ℝ}

private theorem pick_le {i j k e N : ℕ} (hi : i ≤ N) (he : e ≤ N) : arrPick i j k e ≤ N := by
  simp only [arrPick, arrSel_eq]; split_ifs <;> assumption

private theorem top_le (E i₀ n : ℕ) : ∀ i < n, arrField E (i₀+i) ≤ arrTop E i₀ n := by
  have e (n : ℕ) : arrTop E i₀ (n+1) = max (arrTop E i₀ n) (arrField E (i₀+n)) := by
    change arrForce (arrTop E i₀ n) (fun s => arrForce (arrField E (i₀+n)) fun e => arrMax s e) = _
    simp only [arrForce_eq, arrMax_eq]
  induction n with
  | zero => exact fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    intro i hi
    rw [e]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    exacts [(ih i hi).trans (le_max_left _ _), le_max_right _ _]

/-- The bound from the line tables. -/
private theorem lines_le (h : ArrOK p r plus c) (hr : 0 < r) (hx : 0 < x) {n m l : ℕ}
    (hm : m ≤ tablePieces c.1 + 1) (hl : l ≤ tablePieces c.1 + 2)
    (hw : ArrWt A B C x y μ₁ μ₂ μ₃) :
    let K := tablePieces c.1
    let t (P : ArrPt) := arrTv (arrEnt (arrUpper c.1) (K+3) m (arrPc K P.x (2*n*P.q + P.y)))
      (arrEnt (arrLower plus r c.1) (K+3) l (arrPc K P.x (2*n*P.q - P.y))) P.x P.y (2*n*P.q)
    arrH plus r c.1 x y (2*n) ≤ μ₁*t A + μ₂*t B + μ₃*t C := by
  intro K t
  obtain ⟨hv, hU, hL, -, -⟩ := h
  obtain ⟨h₁, h₂, h₃, rfl, rfl, hq⟩ := hw
  refine max_le (by positivity) ?_
  have hc (P : ArrPt) : ArrCone K (arrPc K P.x (2*n*P.q + P.y)) P.x
      (((2*n*P.q : ℕ) : ℝ) + P.y) := by
    rw [← Nat.cast_add]; exact pc_cone _ _
  have hK := pc_le hv.1
  have e₁ := hU.comb hv (Nat.lt_succ_of_le hm) (hc A) (hc B) (hc C) (hK _ _) (hK _ _) (hK _ _)
    h₁ h₂ h₃ hx
  have e₂ := hL.comb hv hr (Nat.lt_succ_of_le hl) (pc_cone_sub A.x A.y (2*n*A.q))
    (pc_cone_sub B.x B.y (2*n*B.q)) (pc_cone_sub C.x C.y (2*n*C.q)) (hK _ _) (hK _ _) (hK _ _)
    h₁ h₂ h₃ hx
  have z₁ : μ₁*(((2*n*A.q : ℕ) : ℝ) + A.y) + μ₂*(((2*n*B.q : ℕ) : ℝ) + B.y) +
      μ₃*(((2*n*C.q : ℕ) : ℝ) + C.y) = 2*n + (μ₁*A.y + μ₂*B.y + μ₃*C.y) := by
    push_cast; linear_combination -2*(n:ℝ)*hq
  have z₂ : μ₁*(((2*n*A.q : ℕ) : ℝ) - A.y) + μ₂*(((2*n*B.q : ℕ) : ℝ) - B.y) +
      μ₃*(((2*n*C.q : ℕ) : ℝ) - C.y) = 2*n - (μ₁*A.y + μ₂*B.y + μ₃*C.y) := by
    push_cast; linear_combination -2*(n:ℝ)*hq
  rw [z₁] at e₁
  rw [z₂] at e₂
  have t₁ := mul_le_mul_of_nonneg_left (tv_le (arrEnt (arrUpper c.1) (K+3) m
    (arrPc K A.x (2*n*A.q + A.y))) (arrEnt (arrLower plus r c.1) (K+3) l
    (arrPc K A.x (2*n*A.q - A.y))) A.x A.y (2*n*A.q)) h₁
  have t₂ := mul_le_mul_of_nonneg_left (tv_le (arrEnt (arrUpper c.1) (K+3) m
    (arrPc K B.x (2*n*B.q + B.y))) (arrEnt (arrLower plus r c.1) (K+3) l
    (arrPc K B.x (2*n*B.q - B.y))) B.x B.y (2*n*B.q)) h₂
  have t₃ := mul_le_mul_of_nonneg_left (tv_le (arrEnt (arrUpper c.1) (K+3) m
    (arrPc K C.x (2*n*C.q + C.y))) (arrEnt (arrLower plus r c.1) (K+3) l
    (arrPc K C.x (2*n*C.q - C.y))) C.x C.y (2*n*C.q)) h₃
  simp only [t]
  linarith

private theorem arrG_le_arrB (plus : Bool) (r : ℕ) (a : List ℕ) (X s : ℝ) :
    arrG a X s ≤ arrB plus r a X s := by
  unfold arrB; split_ifs
  exacts [le_rfl, le_max_left _ _]

/-- The bound from the largest slope. -/
private theorem slope_le (h : ArrOK p r plus c) (hx : 0 < x) (hy : 0 < y) {n : ℕ}
    (hw : ArrWt A B C x y μ₁ μ₂ μ₃) :
    let K := tablePieces c.1
    let f (P : ArrPt) := arrPc K P.x (2*n*P.q - P.y)
    let g (P : ArrPt) := arrPc K P.x (2*n*P.q + P.y)
    let i₀ := min (f A) (min (f B) (f C))
    let i₁ := max (g A) (max (g B) (g C))
    let S := 2*K*arrTop (arrIncs c.1) i₀ (i₁+1-i₀)
    arrH plus r c.1 x y (2*n) ≤ μ₁*(S*A.y : ℕ) + μ₂*(S*B.y : ℕ) + μ₃*(S*C.y : ℕ) := by
  intro K f g i₀ i₁ S
  obtain ⟨hv, -, -, hE, -⟩ := h
  obtain ⟨h₁, h₂, h₃, hX, hY, hq⟩ := hw
  refine max_le (by positivity) ?_
  have hK := pc_le hv.1
  have hc (P : ArrPt) : ArrCone K (g P) P.x (((2*n*P.q : ℕ) : ℝ) + P.y) := by
    rw [← Nat.cast_add]; exact pc_cone _ _
  have hi₁ : i₁ ≤ K+1 := max_le (hK _ _) (max_le (hK _ _) (hK _ _))
  have e := arrG_slope hv hx (t := 2*n-y) (s := 2*n+y) (by linarith) (i₀ := i₀) (i₁ := i₁)
    (S := arrTop (arrIncs c.1) i₀ (i₁+1-i₀)) (fun i hi => ?_) (fun i hi hK => ?_)
    (fun i hi hi' => ?_)
  · have := arrG_le_arrB plus r c.1 x (2*n-y)
    refine (sub_le_sub_left this _).trans (e.trans (le_of_eq ?_))
    simp only [S]
    rw [hY]; push_cast; ring
  · have e₁ := mul_le_mul_of_nonneg_left ((pc_cone_sub (K := K) A.x A.y (2*n*A.q)).2.1 i
      (hi.trans_le (min_le_left _ _))) h₁
    have e₂ := mul_le_mul_of_nonneg_left ((pc_cone_sub (K := K) B.x B.y (2*n*B.q)).2.1 i
      (hi.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) h₂
    have e₃ := mul_le_mul_of_nonneg_left ((pc_cone_sub (K := K) C.x C.y (2*n*C.q)).2.1 i
      (hi.trans_le ((min_le_right _ _).trans (min_le_right _ _)))) h₃
    rw [hX, hY]
    push_cast at e₁ e₂ e₃
    have e₄ : (K:ℝ)*(2*n) = K*(2*n)*(μ₁*A.q + μ₂*B.q + μ₃*C.q) := by rw [← hq, mul_one]
    rw [mul_sub, e₄]
    linarith
  · have e₁ := mul_le_mul_of_nonneg_left ((hc A).2.2 i ((le_max_left _ _).trans hi) hK) h₁
    have e₂ := mul_le_mul_of_nonneg_left ((hc B).2.2 i
      (((le_max_left _ _).trans (le_max_right _ _)).trans hi) hK) h₂
    have e₃ := mul_le_mul_of_nonneg_left ((hc C).2.2 i
      (((le_max_right _ _).trans (le_max_right _ _)).trans hi) hK) h₃
    rw [hX, hY]
    push_cast at e₁ e₂ e₃
    have e₄ : (K:ℝ)*(2*n) = K*(2*n)*(μ₁*A.q + μ₂*B.q + μ₃*C.q) := by rw [← hq, mul_one]
    rw [mul_add, e₄]
    linarith
  · rw [← hE i (by omega)]
    have := top_le (arrIncs c.1) i₀ (i₁+1-i₀) (i-i₀) (by omega)
    rwa [Nat.add_sub_cancel' hi] at this

private theorem slope_cases (R : ArrRow) (y₁ y₂ y₃ i₀ i₁ t₁ t₂ t₃ : ℕ) :
    (∀ k, arrSlope R y₁ y₂ y₃ i₀ i₁ t₁ t₂ t₃ k = k t₁ t₂ t₃) ∨
    ∀ k, arrSlope R y₁ y₂ y₃ i₀ i₁ t₁ t₂ t₃ k =
      k (2*R.K*arrTop R.E i₀ (i₁+1-i₀)*y₁) (2*R.K*arrTop R.E i₀ (i₁+1-i₀)*y₂)
        (2*R.K*arrTop R.E i₀ (i₁+1-i₀)*y₃) := by
  simp only [arrSlope, arrForce_eq, arrSel_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
  split_ifs <;> simp

/-- The vertex values of a term bound it on the triangle. -/
private theorem term_spec (h : ArrOK p r plus c) (hr : 0 < r) (n : ℕ) (ox oy : Bool)
    (A B C : ArrPt) : ∃ t₁ t₂ t₃ : ℕ,
      (∀ k, arrTerm (arrRowOf p r plus c) n ox oy A B C k = k t₁ t₂ t₃) ∧
      ∀ x y μ₁ μ₂ μ₃ : ℝ, 0 < x → 0 < y → ArrWt A B C x y μ₁ μ₂ μ₃ →
        arrH plus r c.1 x y (2*n) ≤ μ₁*t₁ + μ₂*t₂ + μ₃*t₃ := by
  have hK := pc_le h.1.1
  let K := tablePieces c.1
  let f (P : ArrPt) := arrPc K P.x (2*n*P.q - P.y)
  let g (P : ArrPt) := arrPc K P.x (2*n*P.q + P.y)
  let m := arrPick (g A) (g B) (g C) (arrSel ox (K+1) (arrPc K (A.x + B.x + C.x)
    (2*n*A.q + 2*n*B.q + 2*n*C.q + (A.y + B.y + C.y))))
  let l := arrPick (f A) (f B) (f C) (arrSel ox (K+2) (arrPc K (A.x + B.x + C.x)
    (2*n*A.q + 2*n*B.q + 2*n*C.q - (A.y + B.y + C.y))))
  have hm : m ≤ K+1 := pick_le (hK _ _) (by rw [arrSel_eq]; split_ifs; exacts [le_rfl, hK _ _])
  have hl : l ≤ K+2 := pick_le ((hK _ _).trans (Nat.le_succ _))
    (by rw [arrSel_eq]; split_ifs; exacts [le_rfl, (hK _ _).trans (Nat.le_succ _)])
  let t (P : ArrPt) := arrTv (arrEnt (arrUpper c.1) (K+3) m (g P))
    (arrEnt (arrLower plus r c.1) (K+3) l (f P)) P.x P.y (2*n*P.q)
  have e (k : ArrCont) : arrTerm (arrRowOf p r plus c) n ox oy A B C k =
      if oy = true then
        arrSlope (arrRowOf p r plus c) A.y B.y C.y (arrMin (f A) (arrMin (f B) (f C)))
        (arrMax (g A) (arrMax (g B) (g C))) (t A) (t B) (t C) k else k (t A) (t B) (t C) := by
    simp only [arrTerm, arrForce_eq]
    rw [arrSel_eq]
    rfl
  have h1 : ∀ x y μ₁ μ₂ μ₃ : ℝ, 0 < x → 0 < y → ArrWt A B C x y μ₁ μ₂ μ₃ →
      arrH plus r c.1 x y (2*n) ≤ μ₁*t A + μ₂*t B + μ₃*t C :=
    fun x y μ₁ μ₂ μ₃ hx _ hw => lines_le h hr hx hm hl hw
  simp only [e, arrMin_eq, arrMax_eq]
  cases oy
  · exact ⟨t A, t B, t C, fun k => rfl, h1⟩
  rcases slope_cases (arrRowOf p r plus c) A.y B.y C.y (min (f A) (min (f B) (f C)))
    (max (g A) (max (g B) (g C))) (t A) (t B) (t C) with e|e
  · exact ⟨t A, t B, t C, fun k => by rw [ite_eq_left rfl, e], h1⟩
  · exact ⟨_, _, _, fun k => by rw [ite_eq_left rfl, e]; rfl,
      fun x y μ₁ μ₂ μ₃ hx hy hw => slope_le h hx hy hw⟩

/-! ### One row -/

private theorem live_weight (h : ArrKind p c.2) (hp : 2 ≤ p) (n : ℕ) :
    (p*(p-1) : ℝ)*c.2.weight n = if arrLive c.2 n = true then (arrWeight p c.2 : ℝ) else 0 := by
  have hp1 : ((p-1 : ℕ) : ℝ) = p - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hp2 : (p:ℝ) - 1 ≠ 0 := by
    have : (2:ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hd : (Nat.beq (n % p) 0 = true) = (p ∣ n) := by
    rw [Nat.beq_eq, Nat.dvd_iff_mod_eq_zero]
  obtain ⟨a, g⟩ := c
  cases g with
  | full => simp [ExtKind.weight, arrLive, arrWeight, hp1]
  | mult q =>
    obtain rfl : q = p := h
    change _ * (if (q:ℤ) ∣ (n:ℤ) then (q:ℝ) else 0) =
      if Nat.beq (n % q) 0 = true then ((q*q*(q-1) : ℕ) : ℝ) else 0
    simp only [hd, Int.natCast_dvd_natCast]
    split_ifs
    · push_cast [hp1]; ring
    · simp
  | non q =>
    obtain rfl : q = p := h
    change _ * (if (q:ℤ) ∣ (n:ℤ) then 0 else (q:ℝ)/((q:ℝ)-1)) =
      if arrSel (Nat.beq (n % q) 0) false true = true then ((q*q : ℕ) : ℝ) else 0
    simp only [arrSel_eq, hd, Int.natCast_dvd_natCast]
    by_cases hn : q ∣ n
    · simp [hn]
    · simp only [hn, ite_false, ite_true]; push_cast; field_simp

/-- The weighted term of index n, in units of (2·10⁶ p(p-1))⁻¹. -/
private def wterm (p r : ℕ) (plus : Bool) (c : List ℕ × ExtKind) (x y : ℝ) (n : ℕ) : ℝ :=
  (p*(p-1) : ℝ)*c.2.weight n*arrH plus r c.1 x y (2*n)

private theorem loop_spec (h : ArrOK p r plus c) (hp : 2 ≤ p) (hr : 0 < r) (t₀ : ℕ) (ox oy : Bool)
    (A B C : ArrPt) (n : ℕ) : ∃ s₁ s₂ s₃ : ℕ,
      (∀ b₁ b₂ b₃ k, arrLoop (arrRowOf p r plus c) t₀ ox oy A B C n b₁ b₂ b₃ k =
        k (b₁+s₁) (b₂+s₂) (b₃+s₃)) ∧
      ∀ x y μ₁ μ₂ μ₃ : ℝ, 0 < x → 0 < y → ArrWt A B C x y μ₁ μ₂ μ₃ →
        ∑ i ∈ range n, wterm p r plus c x y (t₀+i+1) ≤ μ₁*s₁ + μ₂*s₂ + μ₃*s₃ := by
  induction n with
  | zero => exact ⟨0, 0, 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp⟩
  | succ n ih =>
    obtain ⟨s₁, s₂, s₃, e, hs⟩ := ih
    have eq (b₁ b₂ b₃ k) : arrLoop (arrRowOf p r plus c) t₀ ox oy A B C (n+1) b₁ b₂ b₃ k =
        if arrLive c.2 (t₀+n+1) = true then
          arrTerm (arrRowOf p r plus c) (t₀+n+1) ox oy A B C fun t₁ t₂ t₃ =>
            arrLoop (arrRowOf p r plus c) t₀ ox oy A B C n (b₁ + arrWeight p c.2*t₁)
              (b₂ + arrWeight p c.2*t₂) (b₃ + arrWeight p c.2*t₃) k
        else arrLoop (arrRowOf p r plus c) t₀ ox oy A B C n b₁ b₂ b₃ k := by
      rw [← arrSel_eq]
      change arrForce (t₀+n+1) (fun m => arrSel (arrLive c.2 m)
        (arrTerm (arrRowOf p r plus c) m ox oy A B C fun t₁ t₂ t₃ =>
          arrForce (b₁ + arrWeight p c.2*t₁) fun b₁ => arrForce (b₂ + arrWeight p c.2*t₂) fun b₂ =>
          arrForce (b₃ + arrWeight p c.2*t₃) fun b₃ =>
            arrLoop (arrRowOf p r plus c) t₀ ox oy A B C n b₁ b₂ b₃ k)
        (arrLoop (arrRowOf p r plus c) t₀ ox oy A B C n b₁ b₂ b₃ k)) = _
      simp only [arrForce_eq]
    by_cases hl : arrLive c.2 (t₀+n+1) = true
    · obtain ⟨t₁, t₂, t₃, e', ht⟩ := term_spec h hr (t₀+n+1) ox oy A B C
      refine ⟨s₁ + arrWeight p c.2*t₁, s₂ + arrWeight p c.2*t₂, s₃ + arrWeight p c.2*t₃,
        fun b₁ b₂ b₃ k => ?_, fun x y μ₁ μ₂ μ₃ hx hy hw => ?_⟩
      · rw [eq, ite_eq_left hl, e', e]
        congr 1 <;> ring
      · rw [sum_range_succ, wterm, live_weight h.2.2.2.2 hp, ite_eq_left hl]
        have h1 := hs x y μ₁ μ₂ μ₃ hx hy hw
        have h2 := mul_le_mul_of_nonneg_left (ht x y μ₁ μ₂ μ₃ hx hy hw)
          (Nat.cast_nonneg (α := ℝ) (arrWeight p c.2))
        push_cast at h2 ⊢
        linarith
    · refine ⟨s₁, s₂, s₃, fun b₁ b₂ b₃ k => by rw [eq, ite_eq_right hl, e],
        fun x y μ₁ μ₂ μ₃ hx hy hw => ?_⟩
      rw [sum_range_succ, wterm, live_weight h.2.2.2.2 hp, ite_eq_right hl, zero_mul, add_zero]
      exact hs x y μ₁ μ₂ μ₃ hx hy hw

/-- The numerator of a component, the plus row if the flag is set. -/
def arrPart (r : ℕ) (plus : Bool) (c : List ℕ × ExtKind) (x y : ℝ) : ℝ :=
  if plus then extRowPlus c x y else extRow r c x y

private theorem arrH_eq (hr : 0 < r) (hx : 0 < x) (z : ℝ) : arrH plus r c.1 x y z = 2000000*
    (if plus then quadPlusRow (tableProfile c.1) x y z
      else quadRow (tableProfile c.1) (tableMass c.1) (r:ℚ) x y z) := by
  have hr : (0:ℝ) < r := by exact_mod_cast hr
  have hx2 : 0 ≤ 2000000*x := by positivity
  have h (u : ℝ) : 2000000*(x*max 0 u) = max 0 (2000000*x*u) := by
    rw [← mul_assoc, mul_max_of_nonneg _ _ hx2, mul_zero]
  cases plus
  · simp only [Bool.false_eq_true, ite_false, quadRow, arrH, arrB, h]
    congr 1
    rw [mul_sub (2000000*x), mul_max_of_nonneg _ _ hx2, arrG, arrG, tableMass]
    congr 2
    push_cast
    field_simp
    ring
  · simp only [ite_true, quadPlusRow, arrH, arrB, h, arrG]
    congr 1
    ring

private theorem arrG_mem (hv : TableValid c.1) (hx : 0 < x) (s : ℝ) :
    0 ≤ arrG c.1 x s ∧ arrG c.1 x s ≤ 2*c.1.getD (tablePieces c.1) 0*x := by
  have h1 : 0 ≤ tableProfile c.1 ((s-x)/x) := by
    rw [← tableProfile_zero (a := c.1) (min_le_right ((s-x)/x) 0)]
    exact tableProfile_mono hv (min_le_left _ _)
  have h2 : tableProfile c.1 ((s-x)/x) ≤ (c.1.getD (tablePieces c.1) 0 : ℝ)/1000000 :=
    (tableProfile_mono hv (le_max_left _ _)).trans_eq
      (tableProfile_top hv (le_max_right ((s-x)/x) 2))
  refine ⟨by unfold arrG; positivity, ?_⟩
  have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2000000*x)
  unfold arrG
  linarith

private theorem arrH_low (hv : TableValid c.1) (hx : 0 < x) {z : ℝ} (h : z ≤ x-y) :
    arrH plus r c.1 x y z = 0 := by
  rw [arrH, arrG_zero (by linarith) hx]
  have := (arrG_mem hv hx (z-y)).1.trans (arrG_le_arrB plus r _ _ _)
  exact max_eq_left (by linarith)

private theorem arrH_linear (hv : TableValid c.1) (hr : 0 < r) (hx : 0 < x) {z : ℝ}
    (h : z ≤ y-(r-1)*x) : arrH false r c.1 x y z = 0 := by
  have hr : (0:ℝ) < r := by exact_mod_cast hr
  have h1 := (arrG_mem hv hx (z+y)).2
  have h2 : 2*c.1.getD (tablePieces c.1) 0*x ≤ arrB false r c.1 x (z-y) := by
    rw [arrB, ite_eq_right (by simp)]
    refine le_max_of_le_right ((le_div_iff₀ hr).mpr ?_)
    have := mul_le_mul_of_nonneg_left (by linarith : (r:ℝ)*x ≤ x-(z-y))
      (by positivity : (0:ℝ) ≤ 2*c.1.getD (tablePieces c.1) 0)
    linarith
  exact max_eq_left (by linarith)

private theorem arrH_high (hv : TableValid c.1) (hx : 0 < x) {z : ℝ} (h : 3*x+y ≤ z) :
    arrH plus r c.1 x y z = 0 := by
  have h1 := (arrG_mem hv hx (z+y)).2
  have h2 := arrG_top hv (by linarith : 3*x ≤ z-y) hx
  have h3 := arrG_le_arrB plus r c.1 x (z-y)
  exact max_eq_left (by linarith)

/-- Indices up to `arrFirst` have no term. -/
private theorem first_zero (hv : TableValid c.1) (hr : 0 < r) (hA : 1 ≤ A.q) (hB : 1 ≤ B.q)
    (hC : 1 ≤ C.q) (hx : 0 < x) (hw : ArrWt A B C x y μ₁ μ₂ μ₃) {n : ℕ} (h0 : 0 < n)
    (hn : n ≤ arrFirst r plus A B C) : arrH plus r c.1 x y (2*n) = 0 := by
  obtain ⟨h₁, h₂, h₃, hX, hY, hq⟩ := hw
  have div {u v q : ℕ} (hq : 1 ≤ q) (h : n ≤ (u-v)/(2*q)) : (2*n*q : ℝ) ≤ u - v := by
    have h := (Nat.le_div_iff_mul_le (by omega)).mp h
    have h' : 0 < n*(2*q) := by positivity
    have h : n*(2*q) + v ≤ u := by omega
    have h : ((n*(2*q) + v : ℕ) : ℝ) ≤ u := Nat.cast_le.mpr h
    push_cast at h
    linarith
  have e : (2*n : ℝ) = 2*n*(μ₁*A.q + μ₂*B.q + μ₃*C.q) := by rw [← hq, mul_one]
  simp only [arrFirst, arrMax_eq, arrMin_eq, arrSel_eq, Nat.mul_eq, Nat.sub_eq] at hn
  rcases le_max_iff.mp hn with hn|hn
  · obtain ⟨a, hn⟩ := le_min_iff.mp hn
    obtain ⟨b, c⟩ := le_min_iff.mp hn
    refine arrH_low hv hx ?_
    have a := mul_le_mul_of_nonneg_left (div hA a) h₁
    have b := mul_le_mul_of_nonneg_left (div hB b) h₂
    have c := mul_le_mul_of_nonneg_left (div hC c) h₃
    rw [e, hX, hY]
    linarith
  · cases plus
    · rw [ite_eq_right (by simp)] at hn
      obtain ⟨a, hn⟩ := le_min_iff.mp hn
      obtain ⟨b, c⟩ := le_min_iff.mp hn
      refine arrH_linear hv hr hx ?_
      have a := mul_le_mul_of_nonneg_left (div hA a) h₁
      have b := mul_le_mul_of_nonneg_left (div hB b) h₂
      have c := mul_le_mul_of_nonneg_left (div hC c) h₃
      push_cast [Nat.cast_sub (show 1 ≤ r from hr)] at a b c
      rw [e, hX, hY]
      linarith
    · rw [ite_eq_left rfl] at hn
      omega

/-- Indices after `arrLast` have no term. -/
private theorem last_zero (hv : TableValid c.1) (hA : 1 ≤ A.q) (hB : 1 ≤ B.q)
    (hC : 1 ≤ C.q) (hx : 0 < x) (hw : ArrWt A B C x y μ₁ μ₂ μ₃) {n : ℕ}
    (hn : arrLast A B C < n) : arrH plus r c.1 x y (2*n) = 0 := by
  obtain ⟨h₁, h₂, h₃, hX, hY, hq⟩ := hw
  have div {u q : ℕ} (hq : 1 ≤ q) (h : u/(2*q) < n) : (u:ℝ) ≤ 2*n*q := by
    have h := (Nat.div_lt_iff_lt_mul (by omega)).mp h
    have h : (u:ℝ) ≤ (n*(2*q) : ℕ) := Nat.cast_le.mpr h.le
    push_cast at h
    linarith
  have e : (2*n : ℝ) = 2*n*(μ₁*A.q + μ₂*B.q + μ₃*C.q) := by rw [← hq, mul_one]
  simp only [arrLast, arrMax_eq, Nat.add_eq, Nat.mul_eq] at hn
  obtain ⟨a, hn⟩ := max_lt_iff.mp hn
  obtain ⟨b, c⟩ := max_lt_iff.mp hn
  refine arrH_high hv hx ?_
  have a := mul_le_mul_of_nonneg_left (div hA a) h₁
  have b := mul_le_mul_of_nonneg_left (div hB b) h₂
  have c := mul_le_mul_of_nonneg_left (div hC c) h₃
  push_cast at a b c
  rw [e, hX, hY]
  linarith

/-- The vertex values of a row bound xy times the row. -/
private theorem row_spec (h : ArrOK p r plus c) (hp : 2 ≤ p) (hr : 0 < r) (hA : 1 ≤ A.q)
    (hB : 1 ≤ B.q) (hC : 1 ≤ C.q) : ∃ s₁ s₂ s₃ : ℕ,
      (∀ b₁ b₂ b₃ k, arrRow (arrRowOf p r plus c) A B C b₁ b₂ b₃ k = k (b₁+s₁) (b₂+s₂) (b₃+s₃)) ∧
      ∀ x y μ₁ μ₂ μ₃ : ℝ, 0 < x → 0 < y → ArrWt A B C x y μ₁ μ₂ μ₃ →
        2000000*(p*(p-1))*(x*y*arrPart r plus c x y) ≤ μ₁*s₁ + μ₂*s₂ + μ₃*s₃ := by
  set t₀ := arrFirst r plus A B C with ht₀
  obtain ⟨s₁, s₂, s₃, e, hs⟩ := loop_spec h hp hr t₀ (Nat.beq (A.x*B.x*C.x) 0)
    (Nat.beq (A.y*B.y*C.y) 0) A B C (arrLast A B C - t₀)
  refine ⟨s₁, s₂, s₃, fun b₁ b₂ b₃ k => ?_, fun x y μ₁ μ₂ μ₃ hx hy hw => ?_⟩
  · refine Eq.trans ?_ (e b₁ b₂ b₃ k)
    simp only [arrRow, arrForce_eq]
    rfl
  · refine le_trans (le_of_eq ?_) (hs x y μ₁ μ₂ μ₃ hx hy hw)
    have h1 : 2000000*(p*(p-1))*(x*y*arrPart r plus c x y) =
        ∑' j : ℕ, wterm p r plus c x y (j+1) := by
      have e1 (H : ℝ → ℝ) : 2000000*(p*(p-1))*(x*y*quadSample c.2.weight H x y) =
          ∑' j : ℕ, 2000000*(p*(p-1))*(c.2.weight ((j:ℤ)+1)*H (2*((j:ℝ)+1))) := by
        rw [quadSample, mul_inv_cancel_left₀ (by positivity), tsum_mul_left]
      have e2 : x*y*arrPart r plus c x y = x*y*quadSample c.2.weight (fun z =>
          if plus then quadPlusRow (tableProfile c.1) x y z
            else quadRow (tableProfile c.1) (tableMass c.1) (r:ℚ) x y z) x y := by
        cases plus <;> rfl
      rw [e2, e1]
      refine tsum_congr fun j => ?_
      rw [wterm, arrH_eq hr hx]
      push_cast
      ring
    have h2 : ∀ j ∉ range (t₀ + (arrLast A B C - t₀)), wterm p r plus c x y (j+1) = 0 := by
      intro j hj
      rw [wterm, last_zero h.1 hA hB hC hx hw (by rw [mem_range] at hj; omega), mul_zero]
    have h3 : ∑ j ∈ range t₀, wterm p r plus c x y (j+1) = 0 := sum_eq_zero fun j hj => by
      rw [wterm, first_zero h.1 hr hA hB hC hx hw (Nat.succ_pos j) (mem_range.mp hj), mul_zero]
    rw [h1, tsum_eq_sum h2, sum_range_add, h3, zero_add]

theorem arrRows_spec {l : List (List ℕ × ExtKind)} (h : ∀ c ∈ l, ArrOK p r plus c)
    (hp : 2 ≤ p) (hr : 0 < r) (hA : 1 ≤ A.q) (hB : 1 ≤ B.q) (hC : 1 ≤ C.q) : ∃ s₁ s₂ s₃ : ℕ,
      (∀ b₁ b₂ b₃ k, arrRows A B C (l.map (arrRowOf p r plus)) b₁ b₂ b₃ k =
        k (b₁+s₁) (b₂+s₂) (b₃+s₃)) ∧
      ∀ x y μ₁ μ₂ μ₃ : ℝ, 0 < x → 0 < y → ArrWt A B C x y μ₁ μ₂ μ₃ →
        2000000*(p*(p-1))*(x*y*(l.map fun c => arrPart r plus c x y).sum) ≤
          μ₁*s₁ + μ₂*s₂ + μ₃*s₃ := by
  induction l with
  | nil => exact ⟨0, 0, 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => by simp⟩
  | cons c l ih =>
    obtain ⟨s₁, s₂, s₃, e, hs⟩ := ih fun c hc => h c (List.mem_cons_of_mem _ hc)
    obtain ⟨t₁, t₂, t₃, e', ht⟩ := row_spec (h c List.mem_cons_self) hp hr hA hB hC
    refine ⟨t₁+s₁, t₂+s₂, t₃+s₃, fun b₁ b₂ b₃ k => ?_, fun x y μ₁ μ₂ μ₃ hx hy hw => ?_⟩
    · change arrRow _ A B C b₁ b₂ b₃ (fun b₁ b₂ b₃ => arrRows A B C _ b₁ b₂ b₃ k) = _
      rw [e', e, add_assoc, add_assoc, add_assoc]
    · rw [List.map_cons, List.sum_cons]
      have h1 := hs x y μ₁ μ₂ μ₃ hx hy hw
      have h2 := ht x y μ₁ μ₂ μ₃ hx hy hw
      push_cast
      linarith

end LonelyRunner.Gain55
