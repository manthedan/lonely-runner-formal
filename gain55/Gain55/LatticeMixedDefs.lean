module

public import Gain55.HighDefs

@[expose] public section

/-!
The finite computations of §10 for mixed pairs, with the same integer arithmetic as grids.cpp.
Kernel values are rounded up in units of 1e-5. Tables are in millionths, whence the factors 10.
Every j ≥ 3 is absent in the mixed rectangles, so a row has the two summands d = 2q and d = 4q.
The propositions MixedFinite and MixedContinuous are decidable, but too large to be decided from
these definitions. LatticeMixedMeshAux proves MixedContinuous by a block tree, and MixedFinite stays
a hypothesis.
-/

namespace LonelyRunner.Gain55

/-- The sum of f i over i < n, by recursion. -/
def mixSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => mixSum f n + f n

/-- Division rounded up. -/
def mixUp (n d : ℕ) : ℕ := (n+d-1)/d

/-- 1e6 x F(v/x) for the profile F of the table, as an exact integer. -/
def mixVal (a : List ℕ) (x v : ℕ) : ℕ :=
  if 2*x ≤ v then 1000000*x else
    a.getD (v*(tablePieces a/2)/x) 0 * x + (v*(tablePieces a/2) - v*(tablePieces a/2)/x*x) *
      (a.getD (v*(tablePieces a/2)/x + 1) 0 - a.getD (v*(tablePieces a/2)/x) 0)

/-- 1e6 q H(x/q,y/q;d/q) for the function H of (3). -/
def mixTerm (a : List ℕ) (x y d : ℕ) : ℕ :=
  mixVal a x (d+y-x) - (mixVal a x (d-(x+y)) + 1000000*(x+y-d))

/-- R(x/q,y/q) rounded up in units of 1e-5. -/
def mixRow (a : List ℕ) (x y q : ℕ) : ℕ :=
  mixUp ((mixTerm a x y (2*q) + mixTerm a x y (4*q))*q) (10*(x*y))

/-- A column of (20b): the table, r₀ and e in units of 1e-5, and the number of mixed rectangles. -/
structure MixColumn where
  table : List ℕ
  (floor goal rects : ℕ)

/-- The four columns for the main profile and the one for the auxiliary profile. -/
def mixColumns : List MixColumn :=
  [⟨mainTable, 55000, 1000, 7⟩, ⟨mainTable, 60000, 450, 7⟩, ⟨mainTable, 65000, 160, 7⟩,
    ⟨mainTable, 70000, 30, 7⟩, ⟨auxTable, 58000, 750, 4⟩]

/-- The excess at the reduced pair (a,b) for N = q/211, zero if 2, 3 or 5 divides both. -/
def mixEntry (c : MixColumn) (q a b : ℕ) : ℕ :=
  if (a.gcd b).gcd 30 = 1 then mixRow c.table (211*a) (211*b) q - c.floor else 0

/-- The entry of *finite* in grids.cpp for m speeds, N = 200m/211 and one column. The partner
index a runs over 1..k and the primary index b over max(k+1, 2N-3a) ≤ b < 2N. -/
def mixFinite (c : MixColumn) (m : ℕ) : ℕ :=
  mixSum (fun g => mixSum (fun a => mixSum (fun t =>
      mixEntry c (200*m) (a+1) (max (4*(200*m)/(633*(g+1))+1) (2*(200*m)/211-3*(a+1)) + t))
    ((2*(200*m)+210)/211 - max (4*(200*m)/(633*(g+1))+1) (2*(200*m)/211-3*(a+1))))
    (4*(200*m)/(633*(g+1)))) c.rects

/-- The comparison of *finite* for one size, with the term 0.05/N. -/
def MixedFiniteAt (m : ℕ) : Prop :=
  ∀ c ∈ mixColumns, 211^2*mixFinite c m ≤ c.goal*(200*m)^2 + 5000*(211*(200*m))

instance (m : ℕ) : Decidable (MixedFiniteAt m) := by unfold MixedFiniteAt; infer_instance

/-- All sizes 9 ≤ m ≤ 2215 checked by grids.cpp. -/
def MixedFinite : Prop := ∀ m ∈ Finset.Icc 9 2215, MixedFiniteAt m

instance : Decidable MixedFinite := by unfold MixedFinite; infer_instance

/-- One summand of the bound on a rectangle, in units of 1e-5. At x = 0 the top term is one. -/
def mixCellTerm (a : List ℕ) (x X y Y d : ℕ) : ℕ :=
  (if x = 0 then 100000 else mixUp (mixVal a x (d+Y-x)) (10*x)) -
    max (mixVal a X (d-(X+Y))/(10*X)) ((x+y-d)*100000/x)

/-- An upper bound for R on [x/Q,X/Q]×[y/Q,Y/Q] in units of 1e-5, the function *row*. -/
def mixCell (a : List ℕ) (Q x X y Y : ℕ) : ℕ :=
  mixUp ((mixCellTerm a x X y Y (2*Q) + mixCellTerm a x X y Y (4*Q))*Q) y

/-- The excess on the square number (i,j) of side 1/R, enlarged by 1.5/R and clipped to the mixed
rectangle with divisor g. Coordinates have denominator Q = 6R, and 8R/g is the cutoff. -/
def mixSquare (c : MixColumn) (R g i j : ℕ) : ℕ :=
  mixCell c.table (6*R) (6*i-9) (min (8*R/g) (6*i+15)) (max (8*R/g) (8*R/g+6*j-18))
    (min (12*R) (8*R/g+6*j+6)) - c.floor

/-- The entry of *continuous* in grids.cpp for mesh 1/R and one column. -/
def mixContinuous (c : MixColumn) (R : ℕ) : ℕ :=
  mixSum (fun g => mixSum (fun i => mixSum (fun j => mixSquare c R (g+1) i j)
    ((12*R+23-8*R/(g+1))/6)) ((8*R/(g+1)+14)/6)) c.rects

/-- The comparison of *continuous* with mesh 1/R, after the factor 2/3 of the transport. -/
def MixedContinuousAt (R : ℕ) : Prop := ∀ c ∈ mixColumns, 2*mixContinuous c R ≤ 3*R^2*c.goal

instance (R : ℕ) : Decidable (MixedContinuousAt R) := by unfold MixedContinuousAt; infer_instance

/-- The comparison checked by grids.cpp, R₀ = 2100. -/
def MixedContinuous : Prop := MixedContinuousAt 2100

instance : Decidable MixedContinuous := by unfold MixedContinuous; infer_instance

end LonelyRunner.Gain55
