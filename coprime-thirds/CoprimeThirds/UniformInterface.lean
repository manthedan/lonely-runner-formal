module

public import CoprimeThirds.UniformParts

@[expose] public section
namespace CoprimeThirds.Removal
open Finset SimpleGraph

variable {m : ℕ} [NeZero m]

def Joint (p : ℕ) (x y z : ZMod m) : Prop :=
  x.val % p = y.val % p ∧ y.val % p = z.val % p

def Primes (d : ℕ) : Finset ℕ := d.primeFactors

noncomputable def load (B d : ℕ) (x y : ZMod m) : ℝ :=
  ∑ p ∈ (Primes d).filter (fun p => B < p ∧ x.val % p = y.val % p), weight p

def Avoid (B d : ℕ) (x y z : ZMod m) : Prop :=
  ∀ p ∈ Primes d, p ≤ B → ¬ Joint p x y z

def Primitive (d : ℕ) (x y z : ZMod m) : Prop :=
  ∀ p ∈ Primes d, ¬ Joint p x y z

noncomputable def primTriangles (d : ℕ) (G : SimpleGraph (ZMod m)) : Finset (ZMod m × ZMod m × ZMod m) := by
  classical
  exact univ.filter fun (x,y,z) => G.Adj x y ∧ G.Adj x z ∧ G.Adj y z ∧ Primitive d x y z

/-- The primitive analogue of the triangle removal conclusion for cyclic groups. -/
def GraphRemoval : Prop :=
  ∀ e : ℝ, 0 < e → ∃ B : ℕ, ∃ η : ℝ, 0 < η ∧
    ∀ (m : ℕ) [NeZero m], ∀ d : ℕ, d ∣ m → ∀ G : SimpleGraph (ZMod m),
      (#(primTriangles d G) : ℝ) < η * (m : ℝ)^3 →
      ∃ E : Finset (ZMod m × ZMod m), (#E : ℝ) ≤ e * (m : ℝ)^2 ∧
        ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → Avoid B d x y z →
          (x,y) ∈ E ∨ (x,z) ∈ E ∨ (y,z) ∈ E

end CoprimeThirds.Removal
