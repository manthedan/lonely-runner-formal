module

public import Gain55.HighDefs

@[expose] public section

/-!
The two finite computations of Section 10 behind (20a), as functions on the natural numbers. They
follow gain55/low.cpp line by line, in units of 10⁻⁵. `lowFiniteValue m` is *finite(m)* and
`lowCellValue r` is the integer *w* of *continuous(r, 1)* before the final division. Truncated
subtraction replaces the positive parts. The two inequalities checked by the program are
`LowFinite` and `LowContinuous`. They are too large for the kernel and stay hypotheses.
-/

open Finset
namespace LonelyRunner.Gain55

/-- The auxiliary profile in units of 10⁻⁵. -/
def lowTable : List ℕ := [0, 12286, 32983, 51385, 68496, 83706, 94179, 98371, 100000]

/-- Division rounded up, *up* in the program. -/
def upDiv (n d : ℕ) : ℕ := (n+d-1)/d

/-- *val*, the integer 10⁵ x F(v/x). -/
def lowVal (x v : ℕ) : ℕ :=
  if 2*x ≤ v then 100000*x
  else lowTable.getD (4*v/x) 0 * x +
    (4*v % x) * (lowTable.getD (4*v/x+1) 0 - lowTable.getD (4*v/x) 0)

/-- *ht*, the sum of H in (3) at (x/q, y/q) in units of 1/(10⁵q). A plus row omits the linear
term. -/
def lowRow (x y q : ℕ) (plus : Bool) : ℕ :=
  ((List.range ((3*x+y)/(2*q))).map fun j =>
    lowVal x (2*q*(j+1)+y-x) -
      max (lowVal x (2*q*(j+1)-(x+y))) (if plus then 0 else 100000*(x+y-2*q*(j+1)))).sum

/-- *best*, the sum of the first a/b entries in decreasing order, multiplied by b. The last
entry is used with the weight that remains. -/
def lowBest (v : List ℕ) (a b : ℕ) : ℕ :=
  ((v.insertionSort (· ≥ ·)).take (a/b)).sum*b + (a % b)*(v.insertionSort (· ≥ ·)).getD (a/b) 0

/-! ### The finite sizes -/

/-- The divisor g' of a pair, 2 for two even numbers and 1 otherwise. -/
def lowDivisor (a b : ℕ) : ℕ := if a % 2 = 0 ∧ b % 2 = 0 then 2 else 1

/-- K⁺ at x = 211a/(200mg'), y = 211b/(200mg'), rounded up, with q = 200mg'. -/
def lowPair (q x y : ℕ) : ℕ :=
  if 3*y+x ≤ 2*q then 0 else upDiv ((lowRow x y q false + lowRow y x q true)*q) (2*x*y)

/-- The matrix entry of *finite(m)* at the integers a, b. -/
def lowEntry (m a b : ℕ) : ℕ :=
  if a % 3 = 0 ∧ b % 3 = 0 ∨ a % 4 = 0 ∧ b % 4 = 0 ∨ a % 5 = 0 ∧ b % 5 = 0 then 0
  else lowPair (200*m*lowDivisor a b) (211*min a b) (211*max a b)

/-- The largest integer at most 4N/3 for N = 200m/211. -/
def lowCut (m : ℕ) : ℕ := 4*(200*m)/(3*211)

/-- The row of *finite(m)* at a, maximized over partner weights of total 0.72N. -/
def lowRowBest (m a : ℕ) : ℕ :=
  lowBest ((List.range (lowCut m)).map fun b => lowEntry m a (b+1)) (200*m*18) (211*25)

/-- *finite(m)*, the upper bound for the double sum of (20a) in units of 10⁻⁵/(211·25)². -/
def lowFiniteValue (m : ℕ) : ℕ :=
  lowBest ((List.range (lowCut m)).map fun a => lowRowBest m (a+1)) (200*m*18) (211*25)

/-- The comparison of *finite(m)* with 0.403. -/
def LowFiniteAt (m : ℕ) : Prop := lowFiniteValue m ≤ 40300*(200*m)^2*25^2

instance (m : ℕ) : Decidable (LowFiniteAt m) := by unfold LowFiniteAt; infer_instance

/-- The finite computation of (20a) for 9 ≤ m ≤ 2215. -/
def LowFinite : Prop := ∀ m ∈ Finset.Icc 9 2215, LowFiniteAt m

instance : Decidable LowFinite := by unfold LowFinite; infer_instance

/-! ### The cells -/

/-- *bound*, for a row over the rectangle [x,X] × [y,Y] in units of 1/q. -/
def cellBound (x X y Y q : ℕ) (plus : Bool) : ℕ :=
  upDiv (((List.range ((3*X+Y)/(2*q))).map fun j =>
    upDiv (lowVal x (2*q*(j+1)+Y-x)) x -
      max (lowVal X (2*q*(j+1)-(X+Y))/X)
        (if plus then 0 else 100000*(x+y-2*q*(j+1))/x)).sum * q) y

/-- *kplus*, a bound for K⁺ over the rectangle, with the cap 1.001 of (7). -/
def cellKernel (x X y Y q : ℕ) : ℕ :=
  if 3*max X Y + min X Y ≤ 2*q then 0
  else if x = 0 ∨ y = 0 then 100100
  else min 100100 (upDiv (cellBound (min x y) (min X Y) (max x y) (max X Y) q false +
    cellBound (max x y) (max X Y) (min x y) (min X Y) q true) 2)

/-- The bound for the cells i, j with divisor g at R₀ = r. The cells are [(i-3)/r, (i-2)/r] for
0 ≤ i < 4r/3+6. They are enlarged by 3/r and clipped to [0,4/3]. -/
def cellPair (r g i j : ℕ) : ℕ :=
  cellKernel (i-6) (min (i+1) (4*r/3)) (j-6) (min (j+1) (4*r/3)) (g*r)

/-- The list c_g of the bounds over all partner cells. -/
def cellRow (r g i : ℕ) : List ℕ := (List.range (4*r/3+6)).map (cellPair r g i)

/-- The six rows of a cell, for the primary residues 1, 5, 2, 4, 3, 0 modulo six. The second
and the third argument of `lowBest` are the total mass and the number of copies. -/
def cellRows (r i : ℕ) : List ℕ :=
  let c := cellRow r 1 i
  let d := c ++ cellRow r 2 i
  let a₁ := lowBest c (18*r*6) (25*6)
  let a₂ := lowBest d (18*r*6) (25*3)
  [a₁, a₁, a₂, a₂, lowBest c (18*r*6) (25*4), lowBest d (18*r*6) (25*2)]

/-- *continuous(r, 1)* before the final division by 25²(6r)². -/
def lowCellValue (r : ℕ) : ℕ :=
  lowBest ((List.range (4*r/3+6)).flatMap (cellRows r)) (18*r*6) 25

/-- The comparison of *continuous(r, 1)* with 0.403. -/
def LowCells (r : ℕ) : Prop := lowCellValue r ≤ 40300*(25^2*36*r^2)

instance (r : ℕ) : Decidable (LowCells r) := by unfold LowCells; infer_instance

/-- The computation of (20a) for N ≥ 2100. -/
def LowContinuous : Prop := LowCells 2100

instance : Decidable LowContinuous := by unfold LowContinuous; infer_instance

end LonelyRunner.Gain55
