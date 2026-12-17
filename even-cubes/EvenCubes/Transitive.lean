module

public import EvenCubes.Imprimitive
public import EvenCubes.PrimitiveTypes

/-! # The residual group-theoretic input

The rectangular types of Eberhard–Mellon, Lemma 3.2 case 9, already
have numerical cell partitions. Thus the counting argument needs only a
single covering assertion for the remaining transitive types.
-/

@[expose] public section
open Equiv Filter
namespace EvenCubes

/-- Case 9 has two cells with block size m and parameters u and m-u. -/
theorem rectangular_cells {m u v : ℕ} (hu : 0 < u) (hu' : u < m)
    (hv : 0 < v) (hv' : v < m) (π : Perm (Fin 4)) :
    let s := ![u*v,u*(m-v),(m-u)*v,(m-u)*(m-v)]
    HasCellPartition (m^2) (s (π 0),s (π 1),s (π 2)) := by
  have hm : 0 < m := by omega
  have hmu := Nat.sub_pos_of_lt hu'
  have hmv := Nat.sub_pos_of_lt hv'
  refine ⟨m,Nat.mem_divisors.mpr ⟨dvd_pow_self _ (by decide),by positivity⟩,
    u*v,u*(m-v),(m-u)*v,(m-u)*(m-v),?_,π,rfl⟩
  refine ⟨by positivity, by positivity, by positivity, by positivity,
    Or.inr (Or.inl ⟨u,m-u,hu,hmu,?_,dvd_mul_right ..,dvd_mul_right ..,?_,
      dvd_mul_right ..,dvd_mul_right ..,?_⟩)⟩
  · rw [sq,Nat.mul_div_cancel _ hm,Nat.add_sub_of_le hu'.le]
  · rw [← mul_add,Nat.add_sub_of_le hv'.le]
  · rw [← mul_add,Nat.add_sub_of_le hv'.le]

/-- The structural conclusion used in the count. Cases 6–8 and 10 are
absent because a part is one or two parts coincide. -/
def TransitiveTypes : Prop :=
  ∀ n : ℕ, 36 < n → ∀ t ∈ exceptional n \ oneOrRepeated n, HasCellPartition n t

theorem TransitiveTypes.count (h : TransitiveTypes) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      ((exceptional n \ oneOrRepeated n).card : ℝ) ≤ C * (n : ℝ)^2 * n.divisors.card := by
  refine ⟨72,?_⟩
  filter_upwards [eventually_gt_atTop 36] with n hn
  exact_mod_cast card_le_of_cell_partitions (h n hn)

/-- The imprimitive case is elementary. Only the primitive branch uses
the published classification of four-cycle types. -/
theorem transitiveTypes (classification : PrimitiveFourCycleTypes) : TransitiveTypes := by
  classical
  rintro n hn ⟨x,y,z⟩ h
  obtain ⟨h,hex⟩ := Finset.mem_sdiff.mp h
  simp only [exceptional,Finset.mem_filter] at h
  obtain ⟨hr,hx,hy,hz,hl,hcop,σ,ht,_,H,hH,htr,hm⟩ := h
  by_cases hp : MulAction.IsPreprimitive H (Fin n)
  · have hne : ¬(x = 1 ∨ y = 1 ∨ z = 1 ∨ n-x-y-z = 1 ∨
        x = y ∨ x = z ∨ y = z ∨ x = n-x-y-z ∨ y = n-x-y-z ∨ z = n-x-y-z) := by
      intro he
      exact hex (Finset.mem_filter.mpr ⟨hr,hx,hy,hz,hl,he⟩)
    have hone : 1 ∉ σ.partition.parts := by
      rw [ht]
      simp
      omega
    have hnd : σ.partition.parts.Nodup := by
      rw [ht]
      simp
      omega
    have hproper : H ≠ ⊤ := fun h => hH (by rw [h]; exact le_top)
    rcases classification n hn H hproper hp hH
      σ hm x y z _ ht hcop with
      ⟨_,_,he⟩ | ⟨a,b,_,_,_,he⟩ | ⟨d,_,_,he⟩ |
      ⟨m,u,v,hn',hu,hu',hv,hv',_,he⟩ | ⟨q,a,b,_,_,_,_,_,_,he⟩
    · simp [he] at hone
    · simp [he] at hone
    · simp [he] at hone
    · obtain ⟨π,hπ⟩ := perm_four_of_parts (ht.symm.trans he)
      rw [hn',← hπ]
      exact rectangular_cells hu hu' hv hv' π
    · simp [he] at hnd
  exact imprimitive_cells htr hp hm ht hcop

/-- The group lower bound uses only cube density and the primitive
four-cycle classification. -/
theorem lower_of_density (classification : PrimitiveFourCycleTypes)
    (hdensity : ∀ ε : ℝ, 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ A.card →
          δ * (n : ℝ)^3 ≤ (cubes n A).card) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, Even n →
      (1 / 6 - ε) * (n : ℝ) ≤ gamma (alternatingGroup (Fin n)) :=
  even_alternating_lower hdensity
    (exceptional_small_of_sdiff_bound (transitiveTypes classification).count)

end EvenCubes
