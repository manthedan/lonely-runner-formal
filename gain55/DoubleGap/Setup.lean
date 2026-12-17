module

public import LonelyRunner.Overlap
public import LonelyRunner.TwoRadius

@[expose] public section

/-! Definitions for the two-percent bound. -/

open MeasureTheory
noncomputable section
namespace LonelyRunner.DoubleGap

def rad (n : ℝ) : ℝ := 1/(2*(n:ℝ))

def holes (n : ℝ) (V : Finset ℕ) : ℝ :=
  volume.real (uncovered V (rad n))

def excess (n : ℝ) (V : Finset ℕ) : ℝ := excessMass V (rad n) 1

def posSpeeds (V : Finset ℕ) : Prop := ∀ v ∈ V, 0 < v

def fracN (n : ℝ) (V : Finset ℕ) : ℝ := (V.card:ℝ) / n

def avgSp (S : Finset ℕ) : ℝ := (∑ v ∈ S, (v : ℝ)) / S.card

def alpha (n : ℝ) (S : Finset ℕ) : ℝ := 1 - fracN n S

def costC (n : ℝ) (S : Finset ℕ) : ℝ := alpha n S + 2 * excess n S

def posP (n : ℝ) (S : Finset ℕ) (m : ℝ) : ℝ :=
  (∑ v ∈ S, max (1 - m/v) 0) / n

def negJ (n : ℝ) (S : Finset ℕ) (m : ℝ) : ℝ :=
  (∑ v ∈ S, max (1 - (v:ℝ)/m) 0) / n

def costK (n : ℝ) (S : Finset ℕ) (m : ℝ) : ℝ :=
  2 * costC n S + (1 - alpha n S) / 2 * (negJ n S m - posP n S m)
    - alpha n S * (1 - alpha n S - negJ n S m)

def wt (m : ℝ) (v : ℕ) : ℝ := min 1 ((v:ℝ) / m)

def parX (n : ℝ) (v u : ℕ) : ℝ := (u:ℝ) / (Nat.gcd v u) * rad n
def parY (n : ℝ) (v u : ℕ) : ℝ := (v:ℝ) / (Nat.gcd v u) * rad n
def parA (n : ℝ) (v u : ℕ) : ℝ := parX n v u + parY n v u

/-- A lower estimate for the narrow tent deficit, tailored to the closing count. -/
def gap (A : ℝ) : ℝ :=
  if 3/4 ≤ A ∧ A ≤ 5/4 then max (1-A) (2*(A-1)) else if 16 ≤ A then 0.498 else 4/9

def err (v u : ℕ) : ℝ := ((v:ℝ)-u)^2 / (4*(v:ℝ)*u)

def bump (s : ℕ) (x z : ℝ) : ℝ := max 0 (min (1+z/x) (1-z/(((s:ℝ)-1)*x)))

def shellSum (n : ℝ) (s v u : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (4*v+4*u+1), bump s (parX n v u) ((j:ℝ) - parA n v u)

def shellLoss (n : ℝ) (s v u : ℕ) : ℝ :=
  (parA n v u - shellSum n s v u) / parY n v u

def eps (n : ℝ) (s v u : ℕ) : ℝ :=
  if s = 2 then
    max 0 ((distZ (parY n v u - parX n v u) ^ 2 - distZ (parA n v u) ^ 2) /
      (4 * parX n v u * parY n v u))
  else min (1/2) (err v u)

def upper (F U : Finset ℕ) : Prop := ∀ v ∈ F, ∀ u ∈ U, u < v

/-- The two pair bounds used in the real-variable estimates. -/
structure PairBounds (n : ℝ) : Prop where
  loss : ∀ s v u : ℕ, (s = 2 ∨ s = 3) → 0 < u → u < v → 0 ≤ shellLoss n s v u
  eps_le : ∀ s v u : ℕ, (s = 2 ∨ s = 3) → 0 < v → 0 < u →
    eps n s v u ≤ min (1/((s:ℝ)-1)) (err v u)
  eps_symm : ∀ s v u : ℕ, (s = 2 ∨ s = 3) → 0 < v → 0 < u →
    eps n s v u = eps n s u v
  mixed : ∀ v u : ℕ, 0 < u → u < v → eps n 2 v u ≤ 1/3 + shellLoss n 2 v u

def shellBound (n : ℝ) (V : Finset ℕ) : Prop :=
  ∀ (F U : Finset ℕ), F ∪ U = V → upper F U → U.Nonempty →
    (∑ v ∈ F, ∑ u ∈ U, (1 - (u:ℝ)/v + shellLoss n 2 v u)) / n^2 ≤
      2 * (fracN n V - 1) * (1 + fracN n F) + 4 * holes n V - 2 * excess n U +
      2 * (∑ v ∈ F, ∑ u ∈ F, eps n 2 v u) / n^2

def rowBound (n : ℝ) (V : Finset ℕ) : Prop :=
  ∀ S ⊆ V, S.Nonempty → ∀ m : ℝ, m = avgSp S →
    (∑ v ∈ S.filter (fun (v : ℕ) => m < (v:ℝ)), (alpha n S + (1 - alpha n S)/2 * (1 - m/v))) / n ≤ costC n S

def pairCost (n : ℝ) (S : Finset ℕ) (m : ℝ) : ℝ :=
  (∑ v ∈ S, ∑ u ∈ S, wt m v * wt m u * gap (parA n v u)) / (n:ℝ)^2

structure Bulk (n : ℝ) (V S : Finset ℕ) (m : ℝ) : Prop where
  sub : S ⊆ V
  ne : S.Nonempty
  mean : m = avgSp S
  pos : 0 < m
  cap : ∀ v ∈ S, (v:ℝ) ≤ 5*m/2
  total : alpha n S + negJ n S m < 0.158
  cost : costK n S m < 0.094
  j : negJ n S m < 0.15
  a : alpha n S < 0.06

def primeCap (p : ℕ) : ℝ :=
  if p = 2 then 0.1001 else if p = 3 then 0.108 else if p = 5 then 0.156 else 1/(p:ℝ) + 0.041

structure Common (n : ℝ) (V : Finset ℕ) (G : ℕ) : Prop where
  pos : 0 < G
  few : ((V.filter fun v => ¬ G ∣ v).card : ℝ) ≤ 0.042*n
  sparse : ∀ p : ℕ, p.Prime →
    ((V.filter fun v => p*G ∣ v).card : ℝ) ≤ primeCap p * n


def unitSet (p h : ℕ) := (Finset.range (p^h)).filter (fun j => ¬ p ∣ j)

def move (p h j : ℕ) (t : UnitAddCircle) : UnitAddCircle :=
  t + (((j : ℝ) / (p:ℝ)^h : ℝ) : UnitAddCircle)

def ShiftBound (n : ℝ) : Prop :=
  ∀ p h v u : ℕ, p.Prime → 0 < h → 0 < v → 0 < u → ¬ p^h ∣ v → ¬ p^h ∣ u →
    (∑ j ∈ unitSet p h, volume.real
      (badArc v (rad n) ∩ (move p h j ⁻¹' badArc u (rad n)))) ≤
        ((unitSet p h).card:ℝ) * (1 + min (1/((p:ℝ)-1)) (err v u)) / (n:ℝ)^2

def GainBound (n : ℝ) (V : Finset ℕ) : Prop :=
  ∀ (s : ℕ) (F U : Finset ℕ), (s = 2 ∨ s = 3) → F ∪ U = V → upper F U → U.Nonempty →
    (holes n F - volume.real (uncovered F ((s:ℝ)*rad n))) / ((s:ℝ)-1) ≤
      holes n V / ((s:ℝ)-1) + (excess n V - excess n F - excess n U)
      + (∑ v ∈ F, ∑ u ∈ U, (1 + (u:ℝ)/v - shellLoss n s v u)) / (2*(n:ℝ)^2)

def tent (k A j : ℝ) := max 0 (1 - k * |j/A - 1|)

def TentBound : Prop :=
  ∀ (A : ℝ), 0 < A → ∀ (I : Finset ℕ), (∀ j ∈ I, 0 < j) →
    (∑ j ∈ I, tent 1 A j) ≤ A ∧ (∑ j ∈ I, tent 2 A j) ≤ A * (1 - gap A)

end LonelyRunner.DoubleGap
