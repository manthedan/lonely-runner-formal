module

public import EvenCubes.FirstClasses
public import EvenCubes.StageProfile
public import EvenCubes.UniformRemovalProof

/-! # The profile at the first eligible odd step (§5)

Use the uniform removal theorem at the first good step in the chosen
residue classes. Every earlier occupied step in those classes belongs to
the exceptional set. This gives the prefix hypothesis for the matching
argument at all the refinements of the first step.
-/

@[expose] public section

namespace EvenCubes

open Finset Counts

namespace First

variable {n M L x g : ℕ} [NeZero M] [NeZero g] {E : Finset (ZMod M)}
  {A : Finset ℕ} {κ η : ℝ}

private theorem first_step [NeZero n] (ha : Symmetric n A)
    (hk : 0 < κ) (hd : (2 / 3 + 100 * κ) * n ≤ #A) (hb : (#(bad n A η) : ℝ) ≤ κ * n)
    (hm : M ∣ n) (he : M < 3 * #E) (hn : ∀ u ∈ E, -u ∈ E) :
    ∃ x ∈ good n A η, (x : ZMod M) ∈ E ∧ Stage n x A κ η E := by
  let S := (good n A η).filter fun x : ℕ => (x : ZMod M) ∈ E
  have hS : S.Nonempty := by
    by_contra h
    have hmark : marked E (good n A η) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro u hu
      obtain ⟨hu,x,hx,hr⟩ := mem_filter.mp hu
      apply h
      refine ⟨x, mem_filter.mpr ⟨hx,?_⟩⟩
      rcases hr with hr|hr
      · rwa [hr]
      · rw [← hr] at hu
        simpa using hn _ hu
    have hc := Nat.cast_le (α := ℝ) |>.mpr
      (unmarked_cost (E := E) ha hm η (by rwa [hmark,sdiff_empty]))
    push_cast at hc
    linarith [mul_pos hk (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n)]
  let x := S.min' hS
  obtain ⟨hx,hxe⟩ := mem_filter.mp (S.min'_mem hS)
  obtain ⟨hxa,hh,_⟩ := mem_filter.mp hx
  refine ⟨x,hx,hxe,ha,hh,(ha _ hxa).2.1,hk,hm,hn,he,?_⟩
  intro v hv hva hve
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hva,by omega⟩, fun hvg =>
    (not_le.mpr hv) (S.min'_le _ (mem_filter.mpr ⟨hvg,hve⟩))⟩

/-- Apply the matching lemma at the first step, keeping the rowwise
overlap estimate in addition to the profile inequalities. -/
private theorem profile_at (hM : M = modulus n L) (hl : 1 ≤ κ * L)
    (hd : (2 / 3 + 100 * κ) * n ≤ #A) (s : Stage n x A κ η E)
    (ho : Odd x) (he : Eligible.eligible M x) (hg : g = x.gcd M)
    (hbudget : ∀ k ≤ M * (L+1), Budget k M n x A η κ)
    (hclean : CleanLink n M x A κ) :
    ∃ Z ⊆ link (n-x) A, Symmetric (n-x) Z ∧ ∃ f : ZMod g → ℝ,
      Profile (Z.image (Nat.cast : ℕ → ZMod g)) f ∧
      (g : ℝ) / 3 < ∑ i, f i ∧ ∀ i, f i * (((n-x)/g : ℕ) : ℝ) ≤ count Z i := by
  obtain ⟨Z,hz,hs,hdz,ht⟩ := hclean
  rw [← hg] at ht
  have hgm : g ∣ M := hg ▸ Nat.gcd_dvd_right _ _
  have hgx : g ∣ x := hg ▸ Nat.gcd_dvd_left _ _
  have hle := Nat.le_of_dvd (NeZero.pos M) hgm
  have hb := hbudget g (hle.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hp := s.profile hgm hgx hb (fun q hq hqd => by
    have hL : q ≤ L := by exact_mod_cast le_of_mul_le_mul_left (hq.trans hl) s.pos
    have hg' := hg
    rw [hM] at he hg'
    rw [hg'] at hqd
    have hv := eligible_gcd_mul ho s.lt he hqd hL
    rw [← hg'] at hv
    exact ⟨hv.1,hM.symm ▸ hv.2,hbudget _ (Nat.mul_le_mul hle (by omega))⟩) hz hs ht
  refine ⟨Z,hz,hs,_,hp,lt_of_le_of_lt ?_ (s.mean hdz hd),?_⟩
  · linarith [mul_nonneg s.pos.le (Nat.cast_nonneg g)]
  · intro i
    unfold linkProfile
    rw [max_mul_of_nonneg _ _ (by positivity), zero_mul]
    refine max_le (le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      (s.overlap hb hgm hgx hz i)) ?_
    · linarith [s.pos, s.del_nonneg (link (n-x) A \ Z) i]
    · unfold count
      positivity

/-- The cutoff is fixed before the bound on the number of bad links.
Every permitted refinement then shares the same error budget. -/
private theorem budget (hk : 0 < κ) (L : ℕ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ κ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (A : Finset ℕ) (η : ℝ),
      (#(bad n A η) : ℝ) ≤ ρ * n → ∀ x, 2*x ≤ n →
        ∀ k ≤ modulus n L * (L+1), Budget k (modulus n L) n x A η κ := by
  let F := L.factorial ^ 5
  let K := F * (L+1)
  have hK : 0 < (K : ℝ) := by unfold K F; positivity
  let ρ := κ / (8 * K)
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 + (F : ℝ))/ρ)
  refine ⟨ρ,hr,?_,N,?_⟩
  · have hk1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 0 < K by unfold K F; positivity)
    exact div_le_self hk.le (by linarith)
  intro n hn A η hb x hx k hkl
  have hM : modulus n L ≤ F := modulus_le n L
  have hx' : 2 * (x : ℝ) ≤ n := by exact_mod_cast hx
  have hm : (modulus n L : ℝ) ≤ F := Nat.cast_le.mpr hM
  have ht := (div_le_iff₀ hr).mp (hN.le.trans (Nat.cast_le.mpr hn))
  have hj : (k : ℝ) ≤ K := Nat.cast_le.mpr (hkl.trans (Nat.mul_le_mul_right _ hM))
  have he : (K : ℝ) * (2 * ρ * n) * 2 = κ * n / 2 := by
    unfold ρ
    field_simp
    ring
  unfold Budget
  calc
    _ ≤ (K : ℝ) * (2 * ρ * n) * 2 := by
      gcongr
      linarith
    _ ≤ _ := by rw [he]; linarith [mul_le_mul_of_nonneg_left hx' hk.le]

end First

/-- The first eligible step for even orders prime to three. The bound
`G` depends only on the density excess, and the witness `m` is the
reflection of the step. -/
theorem first_profile (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G N : ℕ, ∀ n ≥ N, Even n → ¬ 3 ∣ n →
      ∀ A : Finset ℕ, Symmetric n A → (2 / 3 + ε) * (n : ℝ) ≤ #A →
      (#(cubes n A) : ℝ) ≤ δ * (n : ℝ)^3 →
      ∃ m ∈ A, n ≤ 2 * m ∧ Odd m ∧ ∃ (g : ℕ) (_ : NeZero g),
        g ≤ G ∧ g ∣ m ∧ g ∣ n ∧ g.Coprime 30 ∧ Eligible.mass g.primeFactors ≤ 1 / 6 ∧
        ∃ Z ⊆ link m A, Symmetric m Z ∧ ∃ f : ZMod g → ℝ,
          Profile (Z.image (Nat.cast : ℕ → ZMod g)) f ∧
          (g : ℝ) / 3 < ∑ i, f i ∧ ∀ i, f i * ((m/g : ℕ) : ℝ) ≤ count Z i := by
  let κ := ε / 100
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨B,η,hη,hclean⟩ := uniformRemoval.clean hk
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (1/κ)
  let L := max L₀ (max B 2)
  have h2 : 2 ≤ L := by unfold L; omega
  have hl : 1 ≤ κ * L := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp (hL₀.le.trans (Nat.cast_le.mpr (le_max_left ..)))
  obtain ⟨ρ,hρ,hr,N,hbudget⟩ := First.budget hk L
  refine ⟨ρ * η / 8,by positivity,L.factorial ^ 5,N+1,?_⟩
  intro n hn hen h3 A hA hd hs
  have hn0 : 0 < n := by omega
  let : NeZero n := ⟨hn0.ne'⟩
  have hb : (#(bad n A η) : ℝ) ≤ ρ * n := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < η * (n : ℝ)^2)
    exact (few_bad hA hη.le).trans (by linarith only [hs])
  let M := modulus n L
  let : NeZero M := ⟨(modulus_pos n L).ne'⟩
  have hm : M ∣ n := modulus_dvd n L
  have hm2 : 2 ∣ M := by
    simpa [M] using prime_pow_dvd_modulus hn0.ne' Nat.prime_two h2 (k := 1)
      (by decide) (by simpa using hen.two_dvd)
  obtain ⟨E,he,hneg,hel⟩ := First.classes hm2 (fun h => h3 (h.trans hm))
  rw [show ε = 100 * κ by unfold κ; ring] at hd
  obtain ⟨x,hx,hxe,s⟩ := First.first_step hA hk hd
    (hb.trans (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _))) hm he hneg
  obtain ⟨ho,hel',hcop,hmass⟩ := hel x hxe
  let g := x.gcd M
  let : NeZero g := ⟨(Nat.gcd_pos_of_pos_right x (NeZero.pos M)).ne'⟩
  have hgm : g ∣ M := Nat.gcd_dvd_right x M
  have hgn := hgm.trans hm
  have hm' : Odd (n - x) :=
    Nat.not_even_iff_odd.mp fun h => (Nat.not_even_iff_odd.mpr ho)
      (((Nat.even_sub s.lt.le).mp h).mp hen)
  refine ⟨n-x,(hA _ (mem_filter.mp hx).1).2.2,by have := s.half; omega,hm',g,inferInstance,
    (Nat.le_of_dvd (NeZero.pos M) hgm).trans (modulus_le n L),
    Nat.dvd_sub hgn (Nat.gcd_dvd_left x M), hgn, hcop, hmass,?_⟩
  exact First.profile_at rfl hl hd s ho hel' rfl
    (hbudget n (by omega) A η hb x s.half)
    (hclean L (by unfold L; omega) n hn0 A hA x hx)

end EvenCubes
