module

public import Mathlib.Algebra.Group.Subgroup.Ker

/-! Three disjoint pools and their lifts. Pair identities identify all
three choices of lift in the target group. The triple identity then gives
additivity, so comparison on generators extends to their whole subgroup. -/

public section
namespace UniformCount

variable {G V H : Type} [AddCommGroup G] [AddCommGroup V] [AddCommGroup H]

/-- Opposite pairs and zero triples determine a common additive section. -/
theorem common_section (f g h : V → H)
    (hp : ∀ v, f v + g (-v) = 0 ∧ f v + h (-v) = 0 ∧ g v + h (-v) = 0)
    (ht : ∀ v w, f v + g w + h (-(v+w)) = 0) :
    ∃ F : V →+ H, f = F ∧ g = F ∧ h = F := by
  have hfg : f = g := funext fun v =>
    add_right_cancel ((hp v).2.1.trans (hp v).2.2.symm)
  have hgh : g = h := by
    funext v
    simpa only [neg_neg] using add_left_cancel ((hp (-v)).1.trans (hp (-v)).2.1.symm)
  have hadd (v w : V) : f (v+w) = f v + f w := by
    rw [congrFun hfg w]
    exact add_right_cancel ((hp (v+w)).2.1.trans (ht v w).symm)
  exact ⟨AddMonoidHom.mk' f hadd, rfl, hfg.symm, (hfg.trans hgh).symm⟩

/-- Every remaining exchange can be tested against any one of the pools.
The homomorphism ρ can in particular be the quotient map modulo torsion. -/
theorem section_factor (π : G →+ V) (ρ : G →+ H) (S : Set G) (f g h : V → H)
    (hp : ∀ v, f v + g (-v) = 0 ∧ f v + h (-v) = 0 ∧ g v + h (-v) = 0)
    (ht : ∀ v w, f v + g w + h (-(v+w)) = 0)
    (hs : ∀ x ∈ S, ρ x + f (-π x) = 0 ∨ ρ x + g (-π x) = 0 ∨ ρ x + h (-π x) = 0) :
    ∃ F : V →+ H, ∀ x ∈ AddSubgroup.closure S, ρ x = F (π x) := by
  obtain ⟨F, rfl, rfl, rfl⟩ := common_section f g h hp ht
  have he : Set.EqOn ρ (F.comp π) S := by
    intro x hx
    have hzero : ρ x + F (-π x) = 0 := by simpa only [or_self] using hs x hx
    exact add_right_cancel (hzero.trans (hp (π x)).1.symm)
  exact ⟨F, fun _ hx => AddMonoidHom.eqOn_closure he hx⟩

theorem section_kernel (π : G →+ V) (ρ : G →+ H) (S : Set G) (f g h : V → H)
    (hp : ∀ v, f v + g (-v) = 0 ∧ f v + h (-v) = 0 ∧ g v + h (-v) = 0)
    (ht : ∀ v w, f v + g w + h (-(v+w)) = 0)
    (hs : ∀ x ∈ S, ρ x + f (-π x) = 0 ∨ ρ x + g (-π x) = 0 ∨ ρ x + h (-π x) = 0) :
    ∀ x ∈ AddSubgroup.closure S, π x = 0 → ρ x = 0 := by
  obtain ⟨F, hF⟩ := section_factor π ρ S f g h hp ht hs
  intro x hx hz
  rw [hF x hx, hz, map_zero]

/-- The projected kernel is killed by b. If the projection has exponent
dividing n, the whole generated subgroup is killed by bn. -/
theorem section_exponent (π : G →+ V) (S : Set G) (f g h : V → G) (b n : ℕ)
    (hp : ∀ v, f v + g (-v) = 0 ∧ f v + h (-v) = 0 ∧ g v + h (-v) = 0)
    (ht : ∀ v w, f v + g w + h (-(v+w)) = 0)
    (hs : ∀ x ∈ S, b • x + f (-π x) = 0 ∨ b • x + g (-π x) = 0 ∨ b • x + h (-π x) = 0)
    (hn : ∀ v : V, n • v = 0) :
    ∀ x ∈ AddSubgroup.closure S, (π x = 0 → b • x = 0) ∧ (b*n) • x = 0 := by
  have hk : ∀ x ∈ AddSubgroup.closure S, π x = 0 → b • x = 0 :=
    section_kernel π (b • AddMonoidHom.id G) S f g h hp ht hs
  intro x hx
  refine ⟨hk x hx, ?_⟩
  rw [Nat.mul_comm, mul_nsmul]
  exact hk _ ((AddSubgroup.closure S).nsmul_mem hx n) (by rw [map_nsmul, hn])

end UniformCount
