module

public import Gain55.SelectionProfile

@[expose] public section

/-! Shared statements for the finite selection and prime-cost arguments of §§6–7.
Each proposition must be proved in its own module. -/
noncomputable section
namespace LonelyRunner.Gain55

/-- (26), first inequality, and (29). Here D denotes the normalized loss 𝓓/κ. -/
def GraphTarget : Prop :=
  ∀ (V : Finset ℕ) (N lam D b : ℝ) (w pen : ℕ → ℝ) (f : ℕ → ℕ → ℝ),
    0 < N → (∀ u ∈ V, w u ∈ Set.Icc (0:ℝ) 1) →
    (∀ u ∈ V, 0 ≤ pen u) → (∀ u ∈ V, ∀ v ∈ V, f u v ≤ 1) →
    selMass N (fun _ => 1) V ^ 2 - D ≤
      selEdge N (fun _ => 1) f V - selPenalty N (fun _ => 1) pen V →
    selMass N w V ^ 2 - D - lam * selMass N w V ≥ b →
    selMass N w V ^ 2 - D ≤ selEdge N w f V - selPenalty N w pen V ∧
    ∃ S ⊆ V, (∀ U ⊆ V, selObjective N lam w pen f U ≤ selObjective N lam w pen f S) ∧
      b ≤ selObjective N lam w pen f S ∧ b ≤ selMass N w S ^ 2 - lam * selMass N w S ∧
      selMass N w S ≤ selMass N w V

/-- The arithmetic step in (31), with the endpoint minimum supplied as c.
The single-prime case needs the stronger position-sensitive price. -/
def PairTarget : Prop :=
  ∀ (g : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (T b γ z : ℝ),
    2 ≤ g → g.primeFactors ⊆ P → 0 ≤ b → (∀ p ∈ P, 0 ≤ c p) →
    z ≤ max T (b + γ * Real.log g) →
    (∀ p ∈ g.primeFactors, T/2 ≤ c p ∧
      γ * (g.factorization p : ℝ) * Real.log p + b/2 ≤ c p) →
    (∀ p, g.primeFactors = {p} → z ≤ c p) → z ≤ ∑ p ∈ P, c p

/-- The small-prime bound feeding (32), restricted to the vertices divisible by p.
C is F at the vertex, A is the base price, and e is the low-speed mass. -/
def SmallPrimeTarget : Prop :=
  ∀ (U : Finset ℕ) (w C : ℕ → ℝ) (N A T a e θ : ℝ),
    0 < N → 0 ≤ T → T/2 ≤ A → 0 ≤ e →
    (∀ u ∈ U, 0 ≤ w u) → (∀ u ∈ U, A ≤ C u) → selMass N w U + e ≤ a →
    selEdge N w (fun u v => min (C u) (C v)) U + 0.4*T*selMass N w U*e ≤
      selMass N (fun u => w u * (θ + a * (C u - A))) U + max 0 (A*a^2 - θ*a)

/-- The finite final step of (33) from the counting estimate on the selected set. -/
def LogTarget : Prop :=
  ∀ (S P : Finset ℕ) (w h V : ℕ → ℝ) (N Z : ℝ),
    0 < N → 0 < Z → 0 < selMass N w S → (∀ p ∈ P, 0 < V p) →
    (∀ u ∈ S, w u ∈ Set.Icc (0:ℝ) 1) →
    (∑ u ∈ S, Real.exp (h u)) ≤ N * Z * ∏ p ∈ P, V p →
    selMass N (fun u => w u * h u) S ≤
      selMass N w S * Real.log (Z / selMass N w S) +
      selMass N w S * ∑ p ∈ P, Real.log (V p)

end LonelyRunner.Gain55
