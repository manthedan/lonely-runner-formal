module
import Challenge
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.SetTheory.Cardinal.Finite

/- Fresh statement-only process. No project proof modules. -/
namespace Audit
open UniformCount Finset
abbrev Cube (n : ℕ) := ZMod n × ZMod n × ZMod n

example (n m : ℕ) (ε : ℝ) : CountAt n m ε ↔
    ∀ q : ℕ, 1 ≤ q → m ≤ q → ∀ (G : Type) [AddCommGroup G] [Finite G]
      (j : ZMod q →+ G) (p : G →+ Cube n),
      Function.Injective j → Function.Surjective p → p.ker = j.range →
      ∀ (r : ℕ) (g : Fin r → G), ((m : ℝ)+2+ε)*n < r →
        (∃ T : Finset (Fin r), T.Nonempty ∧ ∑ i ∈ T, g i = 0) ∨
        ∃ M : Finset (ZMod q), m ≤ M.card ∧ ∀ y ∈ M,
          ∃ T : Finset (Fin r), T.Nonempty ∧ ∑ i ∈ T, g i = j y := Iff.rfl

example (G : Type) [AddCommGroup G] : davenport G =
    sInf {l : ℕ | ∀ g : Fin l → G, ∃ T : Finset (Fin l), T.Nonempty ∧ ∑ i ∈ T, g i = 0} := rfl

-- For every finite group this infimum is a genuine least forcing length.
-- Two of the |G|+1 prefix sums coincide, including the empty prefix.
example (G : Type) [AddCommGroup G] [Finite G] :
    IsLeast {l : ℕ | ∀ g : Fin l → G, ∃ T : Finset (Fin l), T.Nonempty ∧ ∑ i ∈ T, g i = 0}
      (davenport G) := by
  classical
  let _ := Fintype.ofFinite G
  let r := Fintype.card G
  have force (g : Fin r → G) : HasNonemptyZeroSum g := by
    let S (j : Fin (r+1)) := univ.filter fun i : Fin r => i.val < j.val
    let f (j) := ∑ i ∈ S j, g i
    obtain ⟨x,y,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [r])
    obtain ⟨x,y,hxy,he⟩ : ∃ x y : Fin (r+1), x < y ∧ f x = f y := by
      rcases lt_or_gt_of_ne hne with h|h
      · exact ⟨x,y,h,he⟩
      exact ⟨y,x,h,he.symm⟩
    have hsub : S x ⊆ S y := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hi).2 hxy⟩
    refine ⟨S y \ S x,⟨⟨x.val,by omega⟩,by simp [S,show x.val < y.val from hxy]⟩,?_⟩
    exact add_right_cancel ((sum_sdiff hsub).trans (he.symm.trans (zero_add _).symm))
  exact ⟨Nat.sInf_mem (s := {n : ℕ | ∀ a : Fin n → G, HasNonemptyZeroSum a}) ⟨r,force⟩,
    fun _ h => Nat.sInf_le h⟩

-- Check the full types, including the order of all quantifiers and the
-- strict real threshold. No selection or projection hypothesis precedes ε.
#check (kernel_sums_exact_sequence : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ m : ℕ, 1 ≤ m → ∀ q : ℕ, 1 ≤ q → m ≤ q →
    ∀ (G : Type) [AddCommGroup G] [Finite G] (j : ZMod q →+ G) (p : G →+ Cube n),
      Function.Injective j → Function.Surjective p → p.ker = j.range →
      ∀ (r : ℕ) (a : Fin r → G), ((m:ℝ)+2+ε)*n < r →
        (∃ S : Finset (Fin r), S.Nonempty ∧ ∑ i ∈ S, a i = 0) ∨
        ∃ M : Finset (ZMod q), m ≤ M.card ∧ ∀ y ∈ M,
          ∃ S : Finset (Fin r), S.Nonempty ∧ ∑ i ∈ S, a i = j y)
#check (davenport_uniform_asymptotic : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ q : ℕ, 1 ≤ q →
      let d := davenport (ZMod n × ZMod n × ZMod (n*q))
      (n:ℝ)*q+2*n-2 ≤ d ∧ (d:ℝ) ≤ (n:ℝ)*q+2*n-2+ε*n)

-- Compare to the actual set of attained residues. Here the extension
-- comes before m and a direct cardinality bound replaces the witnesses.
private noncomputable def attained {q r : ℕ} [NeZero q] {G : Type} [AddCommGroup G]
    (j : ZMod q →+ G) (a : Fin r → G) : Finset (ZMod q) := by
  classical
  exact univ.filter fun c => ∃ S : Finset (Fin r), S.Nonempty ∧ ∑ i ∈ S, a i = j c

private theorem mem_attained {q r : ℕ} [NeZero q] {G : Type} [AddCommGroup G]
    {j : ZMod q →+ G} {a : Fin r → G} {c : ZMod q} :
    c ∈ attained j a ↔ ∃ S : Finset (Fin r), S.Nonempty ∧ ∑ i ∈ S, a i = j c := by
  classical
  simp [attained]

example (n : ℕ) (ε : ℝ) :
    (∀ m : ℕ, 1 ≤ m → CountAt n m ε) ↔
    ∀ (q : ℕ) [NeZero q] (G : Type) [AddCommGroup G] [Finite G]
      (j : ZMod q →+ G) (p : G →+ Cube n),
      Function.Injective j → Function.Surjective p → p.ker = j.range →
      ∀ m : ℕ, 1 ≤ m → m ≤ q → ∀ (r : ℕ) (a : Fin r → G),
      ((m:ℝ)+2+ε)*n < r → 0 ∈ attained j a ∨ m ≤ (attained j a).card := by
  constructor
  · intro h q _ G _ _ j p hi hs he m hm hq r a hr
    rcases h m hm q (hm.trans hq) hq G j p hi hs he r a hr with ⟨S,hS,hz⟩|⟨A,hA,ha⟩
    · exact Or.inl (mem_attained.mpr ⟨S,hS,hz.trans (map_zero j).symm⟩)
    exact Or.inr (hA.trans (card_le_card (fun c hc => mem_attained.mpr (ha c hc))))
  intro h m hm q hp hq G _ _ j p hi hs he r a hr
  let _ : NeZero q := ⟨Nat.ne_of_gt hp⟩
  rcases h q G j p hi hs he m hm hq r a hr with hz|hc
  · obtain ⟨S,hS,hz⟩ := mem_attained.mp hz
    exact Or.inl ⟨S,hS,hz.trans (map_zero j)⟩
  exact Or.inr ⟨_,hc,fun _ hx => mem_attained.mp hx⟩

-- The additive inequalities imply the uniform little-o formulation.
example (bounds : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 1 ≤ q →
      let d := davenport (ZMod n × ZMod n × ZMod (n*q))
      (n:ℝ)*q+2*n-2 ≤ d ∧ (d:ℝ) ≤ (n:ℝ)*q+2*n-2+ε*n)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 1 ≤ q →
      |(davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) - (n*q+2*n-2 : ℝ)| / n < ε := by
  obtain ⟨N,hN⟩ := bounds (ε/2) (half_pos hε)
  refine ⟨N+1,fun n hn q hq => ?_⟩
  have pos : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hl,hu⟩ := hN n (by omega) q hq
  rw [abs_of_nonneg (sub_nonneg.mpr hl),div_lt_iff₀ pos]
  linarith [mul_pos hε pos]

-- Nonvacuity for arbitrary positive parameters.
example (n q : ℕ) [NeZero n] [NeZero q] :
    ∃ (G : Type) (_ : AddCommGroup G) (_ : Finite G) (j : ZMod q →+ G) (p : G →+ Cube n),
      Function.Injective j ∧ Function.Surjective p ∧ p.ker = j.range := by
  let G := ZMod q × Cube n
  let j := (AddMonoidHom.id (ZMod q)).prod (0 : ZMod q →+ Cube n)
  let p := AddMonoidHom.snd (ZMod q) (Cube n)
  refine ⟨G,inferInstance,inferInstance,j,p,fun _ _ h => congrArg Prod.fst h,
    fun x => ⟨(0,x),rfl⟩,?_⟩
  ext x
  constructor
  · intro hx
    exact ⟨x.1,Prod.ext rfl (AddMonoidHom.mem_ker.mp hx).symm⟩
  · rintro ⟨y,rfl⟩; rfl

example (m n : ℕ) (ε : ℝ) : ∃ r : ℕ, ((m:ℝ)+2+ε)*n < r := exists_nat_gt _

#print UniformCount.PlaneCase

-- Two coordinate rows have exactly n elements in the common kernel.
-- Even on arbitrarily long tuples their signed height condition can hold.
example (n r : ℕ) [NeZero n] :
    ∃ (v : Fin r → Cube n) (f g : Cube n →+ ZMod n),
      Nat.card (f.prod g).ker = n ∧ ∀ i, f (v i) = 0 ∧ g (v i) = 0 := by
  let f := AddMonoidHom.fst (ZMod n) (ZMod n × ZMod n)
  let g := (AddMonoidHom.fst (ZMod n) (ZMod n)).comp
    (AddMonoidHom.snd (ZMod n) (ZMod n × ZMod n))
  let e : ZMod n ≃ (f.prod g).ker :=
    { toFun := fun x => ⟨(0,0,x),rfl⟩
      invFun := fun x => x.val.2.2
      left_inv := fun _ => rfl
      right_inv := fun x => by
        have h : (x.val.1,x.val.2.1) = (0,0) := x.property
        have h₁ := congrArg Prod.fst h.symm
        have h₂ := congrArg Prod.snd h.symm
        exact Subtype.ext (Prod.ext h₁ (Prod.ext h₂ rfl)) }
  exact ⟨fun _ => 0,f,g,(Nat.card_congr e.symm).trans (Nat.card_zmod n),fun _ => ⟨rfl,rfl⟩⟩

#check (second_vector_projection : ∀ (m L : ℕ), 1 ≤ m → ∀ ε : ℝ, 0 < ε →
  ∃ B : ℕ, 2 ≤ B ∧ ∀ p e : ℕ, p.Prime → B ≤ p^e →
    let n := p^e
    ∀ r : ℕ, ((m:ℝ)+2+ε)*n < r → ∀ v : Fin r → Cube n,
    (∀ t : Finset (Fin r), t.Nonempty → ∑ i ∈ t, v i = 0 → (1+ε/2)*n < (t.card:ℝ)) →
    ¬ Packs v Finset.univ m → ∃ S : Finset (Fin r), L*(r-S.card) ≤ n ∧
      ∃ f g : Cube n →+ ZMod n, Nat.card (f.prod g).ker ≤ B*n ∧
        ∀ i ∈ S, ∃ x y : ℤ, f (v i) = x ∧ g (v i) = y ∧ x.natAbs ≤ B ∧ y.natAbs ≤ B)
#print UniformCount.Columns.Selection
#check full_rank
#check horizontal_packets
#print UniformCount.PlanarData
#print UniformCount.PlanarCase
#check third_projection_split
#check supported_moment_separation
#check (supported_selection_one : Columns.Selection 1)
#check seven_parities
#check translated_planar_short_runs
#check moving_lattice_bound

-- The planar predicate accepts a genuine nonempty class in a split
-- extension. One copy of the first basis column has no integral site
-- in its contracted interval, so the allowed set can even be empty.
example (n q : ℕ) [NeZero n] [NeZero q] :
    let j := (AddMonoidHom.id (ZMod q)).prod (0 : ZMod q →+ Cube n)
    let p := AddMonoidHom.snd (ZMod q) (Cube n)
    let f := AddMonoidHom.fst (ZMod n) (ZMod n × ZMod n)
    let g := (AddMonoidHom.fst (ZMod n) (ZMod n)).comp
      (AddMonoidHom.snd (ZMod n) (ZMod n × ZMod n))
    PlanarData 4 2 (fun _ : Unit => ((0,1,0,0) : ZMod q × Cube n))
      j p ∅ Finset.univ (f.prod g) := by
  intro j p f g
  let a : ZMod q × Cube n := (0,1,0,0)
  let v (_ : Unit) (i : Fin 2) : ℤ := if i = 0 then 1 else 0
  refine ⟨Unit,inferInstance,inferInstance,id,v,fun _ _ _ => Subsingleton.elim ..,
    fun _ i => ?_,fun _ _ => ?_,⊥,fun _ => QuotientAddGroup.mk' ⊥ a,?_,fun _ _ => rfl,
    fun z hz => ?_,fun i => ?_,?_⟩
  · unfold v; split <;> decide
  · change ((1,0) : ZMod n × ZMod n) = _
    simp [v]
  · simp
  · have h : z () = 0 := by simpa [v] using congrFun hz 0
    simp [h]
  · cases i; simp
  intro z t ht he b _
  have h := ht ()
  have e := he 0
  simp [v] at h e
  have hl : (0:ℝ) < z () := by linarith
  have hu : (z () : ℝ) < 1 := by linarith
  have : 0 < z () := by exact_mod_cast hl
  have : z () < 1 := by exact_mod_cast hu
  omega

#check (planar_exclusion : ∀ {m : ℕ}, 2 ≤ m → PlanarCase m)
#check global_selection_prime
#check (supported_selection_two : Columns.Selection 2)
#check (plane_case_two : PlaneCase 2)
#check (kernel_sums_two : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, CountAt n 2 ε)
#check (davenport_cofactor_two : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    let d := davenport (ZMod n × ZMod n × ZMod (n*2))
    4*(n:ℝ)-2 ≤ d ∧ (d:ℝ) ≤ 4*n-2+ε*n)
#check (plane_case_large : ∀ {m : ℕ}, 6 ≤ m → PlaneCase m)
#check (supported_selection : ∀ {m : ℕ}, 1 ≤ m → Columns.Selection m)
#check (plane_case : ∀ {m : ℕ}, 1 ≤ m → PlaneCase m)
#check supported_selection_plane
#check supported_short_site

end Audit
