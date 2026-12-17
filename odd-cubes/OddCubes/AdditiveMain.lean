module

public import OddCubes.PrimitiveRemoval
public import OddCubes.Rows
public import OddCubes.Order
public import OddCubes.Earlier
public import OddCubes.Matching
public import OddCubes.ProfileAssembly
public import OddCubes.Prefix

/-! # Reduction to the profile construction and uniform removal

The threshold for bad links is fixed before choosing the lower bound on cubes.
-/

@[expose] public section
namespace OddCubes
open Finset Marking

variable {M n : ℕ} [NeZero M] {F : Finset (ZMod M)} {τ : ZMod M → ℕ}

/-- Required output at a marking. Membership in D only needs to be
verified for earlier unit classes. -/
def HasProfile (F : Finset (ZMod M)) (τ : ZMod M → ℕ) (r : ZMod M) (κ : ℝ) : Prop :=
  ∃ (g : ℕ) (_ : NeZero g), g ∣ M ∧ g ∣ r.val ∧
    ∃ (S : Finset (ZMod g)) (f : ZMod g → ℝ), Profile S f ∧
      (1/3 + κ) * (g : ℝ) < ∑ i, f i ∧
      ∀ y ∈ F, τ y ≤ τ r → IsUnit (y.cast : ZMod g) → y.cast ∈ shifts f κ

theorem profiles_unmarked (ho : Odd M) (hf : F ⊆ eligibleClasses M)
    {κ : ℝ} (hk : 0 ≤ κ)
    (step : ∀ r ∈ F, M < 3 * (eligibleClasses M \ F.filter (fun y => τ y < τ r)).card →
      HasProfile F τ r κ) :
    M < 3 * (eligibleClasses M \ F).card := by
  apply stopping τ (hf.trans eligibleClasses_subset_initial) eligibleClasses_density
  intro t ht r hr
  obtain ⟨hr,hr'⟩ := mem_filter.mp hr
  have hpre : M < 3 * (eligibleClasses M \ F.filter (fun y => τ y < τ r)).card := by
    apply lt_of_lt_of_le ht
    gcongr
  obtain ⟨g,hg,hgm,hgr,S,f,p,hm,hy⟩ := step r hr hpre
  obtain ⟨hcop,hu⟩ := eligible_row_bound ho (hf hr) hgm hgr
  have hne := p.order_ne_one (by nlinarith [Nat.cast_nonneg (α := ℝ) g])
  have hg0 := NeZero.pos g
  refine ⟨g,hgm,hgr,by omega,nonunitRows g,shifts f κ,hu,p.shifts_card hcop hm,
    fun _ h => (mem_shifts.mp h).1,?_⟩
  intro y hyt hle
  by_cases h : IsUnit (y.cast : ZMod g)
  · exact Or.inr (mem_lift.mpr (hy y (mem_filter.mp hyt).1 hle h))
  · exact Or.inl (mem_lift.mpr (mem_nonunitRows.mpr h))

/-- The conclusion of §§4–5 for cleaned links.
The bound on bad links can be made arbitrarily small for each fixed cutoff. -/
def ProfileConstruction : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ n ≥ N, Odd n → ∀ A : Finset ℕ,
      Symmetric n A → (2/3 + ε) * (n : ℝ) ≤ A.card →
      ∀ η : ℝ, 0 < η → ((bad n A η).card : ℝ) ≤ ρ * n →
      (∀ x ∈ good n A η, CleanLink n (modulus n L) x A (ε/100)) →
      let M := modulus n L
      letI : NeZero M := ⟨(modulus_pos n L).ne'⟩
      let F := marked (eligibleClasses M) (good n A η)
      let τ : ZMod M → ℕ := time (good n A η)
      ∀ r ∈ F, M < 3 * (eligibleClasses M \ F.filter (fun y => τ y < τ r)).card →
        HasProfile F τ r (4 * (ε/100))

theorem density_of_profiles (hr : UniformRemoval) (hp : ProfileConstruction)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Odd n →
      ∀ A : Finset ℕ, Symmetric n A → (2/3 + ε) * (n : ℝ) ≤ A.card →
        δ * (n : ℝ)^3 ≤ (cubes n A).card := by
  obtain ⟨B,η,hη,hclean⟩ := hr.clean (show 0 < ε/100 by positivity)
  obtain ⟨L₀,hL⟩ := hp ε hε
  let L := max L₀ B
  obtain ⟨ρ,hρ,N,hN⟩ := hL L (le_max_left ..)
  let r := min ρ (ε / 2)
  have hr' : 0 < r := lt_min hρ (by positivity)
  refine ⟨r * η / 8,by positivity,N,?_⟩
  intro n hn ho A hA hd
  by_contra! hsmall
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr ho.pos
  have hb : ((bad n A η).card : ℝ) < r * n := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ η * (n : ℝ)^2)
    apply lt_of_le_of_lt (few_bad hA hη.le)
    linarith
  have hstep := hN n hn ho A hA hd η hη (hb.le.trans
    (mul_le_mul_of_nonneg_right (min_le_left ..) hn0.le))
    (hclean L (le_max_right ..) n ho A hA)
  let : NeZero n := ⟨ho.pos.ne'⟩
  let : NeZero (modulus n L) := ⟨(modulus_pos n L).ne'⟩
  have hu := profiles_unmarked (Odd.of_dvd_nat ho (modulus_dvd n L))
    (F := marked (eligibleClasses (modulus n L)) (good n A η)) (filter_subset ..)
    (κ := 4 * (ε/100)) (by positivity) hstep
  have hc := (Nat.cast_le (α := ℝ)).mpr (unmarked_cost hA (modulus_dvd n L) η hu)
  push_cast at hc
  have := hb.trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) hn0.le)
  linarith

end OddCubes
