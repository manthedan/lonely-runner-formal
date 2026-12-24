module

public import Paper2UniformShift.Classify
public import Paper2UniformShift.Noncollinear
public import Paper2UniformShift.Kronecker
public import Paper2UniformShift.RealSpeeds
public import Paper2UniformShift.GridLower
import Mathlib.Tactic

/-! # Theorem 1.3, six runners

`a_6 = 48/35`, with equality exactly for six-term arithmetic progressions, for integers, for integer
vectors of any length and for real speeds; and the complete list of the sets of six integers with
`6 Γ(V) < 24/17`. -/

@[expose] public section
noncomputable section

namespace Paper2

/-! ### Affine images -/

/-- A family is separated at most as well as another one if every shift and time of the first
corresponds to a shift and time of the second. -/
theorem freeSep_le_of_sim {ι κ T S : Type*} [Nonempty κ] [Nonempty T] {φ : ι → T → Circ}
    {ψ : κ → S → Circ} (e : κ ≃ ι) (θ : Circ → T → Circ × S)
    (h : ∀ s t u, s + φ (e u) t = (θ s t).1 + ψ u (θ s t).2) : freeSep φ ≤ freeSep ψ := by
  refine le_ciInf fun α => (ciInf_le ⟨0, ?_⟩ (α ∘ e.symm)).trans (ciSup_le fun p => ?_)
  · rintro _ ⟨β, rfl⟩
    exact Real.iSup_nonneg fun p => Real.iInf_nonneg fun i => norm_nonneg _
  · refine le_trans (le_ciInf fun u => ?_) (le_ciSup (bddAbove_sep α) (θ p.1 p.2))
    refine (ciInf_le (bddBelow_norm _) (e u)).trans (le_of_eq ?_)
    rw [Function.comp_apply, Equiv.symm_apply_apply, add_right_comm, h, add_right_comm]

/-- The bijection of a finite set with its image. -/
def imageEquiv {α β : Type*} [DecidableEq β] (V : Finset α) (f : α → β)
    (hf : Set.InjOn f (V : Set α)) : V ≃ V.image f :=
  Equiv.ofBijective (fun u => ⟨f u.1, Finset.mem_image_of_mem _ u.2⟩)
    ⟨fun a b h => Subtype.ext (hf a.2 b.2 (congrArg Subtype.val h)), fun ⟨x, hx⟩ => by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx; exact ⟨⟨u, hu⟩, rfl⟩⟩

theorem imageEquiv_val {α β : Type*} [DecidableEq β] (V : Finset α) (f : α → β)
    (hf : Set.InjOn f (V : Set α)) (u : V) : (imageEquiv V f hf u).1 = f u.1 := rfl

/-- `Γ` is invariant under translations and nonzero dilations. -/
theorem Gamma_image (V : Finset ℤ) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    Gamma (V.image fun x => a + b * x) = Gamma V := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.image_empty]
  have : Nonempty V := hne.to_subtype
  have hf : Set.InjOn (fun x => a + b * x) (V : Set ℤ) := fun x _ y _ h =>
    mul_left_cancel₀ hb (add_left_cancel h)
  have : Nonempty (V.image fun x => a + b * x) := (hne.image _).to_subtype
  let e := imageEquiv V _ hf
  refine le_antisymm (freeSep_le_of_sim e (fun s t => (s + a • t, b • t)) fun s t u => ?_)
    (freeSep_le_of_sim e.symm (fun s t => (s - a • (exists_zsmul_eq hb t).choose,
      (exists_zsmul_eq hb t).choose)) fun s t u => ?_)
  · change s + (a + b * u.1) • t = s + a • t + u.1 • b • t
    rw [add_smul, mul_comm, mul_smul, add_assoc]
  · obtain ⟨u, rfl⟩ := e.surjective u
    rw [Equiv.symm_apply_apply]
    have h := (exists_zsmul_eq hb t).choose_spec
    set t' := (exists_zsmul_eq hb t).choose
    change s + u.1 • t = s - a • t' + (a + b * u.1) • t'
    rw [← h, add_smul, mul_comm, mul_smul]; abel

/-! ### The exact values -/

theorem Gathers.le_Gamma_image {v : Fin 6 → ℤ} (hv : Function.Injective v) {ρ : ℝ}
    (h : Gathers v ρ) : 1 / 2 - ρ ≤ Gamma (Finset.univ.image v) := by
  let e : Fin 6 ≃ Finset.univ.image v := Equiv.ofBijective
    (fun i => ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun a b h => hv (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact ⟨i, rfl⟩⟩
  exact Gathers.le_Gamma e (by norm_num) h

/-- A lower bound from a certificate for the speeds themselves. -/
theorem le_Gamma_of_chk {M L : ℕ} {x : List ℕ} {c : Cert} (hc : chk M L x c = true)
    (v : Fin 6 → ℤ) (hv : Function.Injective v) (hx : ∀ i : Fin 6, v i = nth x i) :
    1 / 2 - (L : ℝ) / (2 * M) ≤ Gamma (Finset.univ.image v) := by
  refine Gathers.le_Gamma_image hv (gathers_of_ext ?_)
  refine gathered_of_chk hc (ext_inj hv) ⟨1, 0, isCoprime_one_left, fun l hl => ?_⟩
  have h : ext v l = nth x l := (ext_val v ⟨l, hl⟩).trans (hx ⟨l, hl⟩)
  rw [h]; simp

theorem lower_012345 : 8 / 35 ≤ Gamma {0, 1, 2, 3, 4, 5} := by
  have h := le_Gamma_of_chk (M := 35) (L := 19) (x := [0, 1, 2, 3, 4, 5])
    (c := ⟨[0, 5], [(4, 28, 7)],
      444603016042485813258276872095858331695486469269892057038357157441553035535904868391456530686886285130023708847545566285598142919359641299524804278057666162425632003953614137543245804216605298578273100563749344263940723270552328084507692219847927901084283040378633240⟩)
    (by decide +kernel) ![0, 1, 2, 3, 4, 5] (by decide) (by decide)
  rw [show Finset.univ.image (![0, 1, 2, 3, 4, 5] : Fin 6 → ℤ) = {0, 1, 2, 3, 4, 5} by decide] at h
  norm_num at h ⊢; exact h

theorem lower_012456 : 3 / 13 ≤ Gamma {0, 1, 2, 4, 5, 6} := by
  have h := le_Gamma_of_chk (M := 26) (L := 14) (x := [0, 1, 2, 4, 5, 6])
    (c := ⟨[3, 5], [(0, 0, 26), (1, 13, 13)],
      8549178202478120130658890384695451472247140985850101844630780859792049140624837125186495230742893344386418021752536256684146499479120212574448958653176741619218750553184309799111384489634655819155574707951⟩)
    (by decide +kernel) ![0, 1, 2, 4, 5, 6] (by decide) (by decide)
  rw [show Finset.univ.image (![0, 1, 2, 4, 5, 6] : Fin 6 → ℤ) = {0, 1, 2, 4, 5, 6} by decide] at h
  norm_num at h ⊢; exact h

theorem lower_012346 : 7 / 30 ≤ Gamma {0, 1, 2, 3, 4, 6} := by
  have h := le_Gamma_of_chk (M := 30) (L := 16) (x := [0, 1, 2, 3, 4, 6])
    (c := ⟨[0, 5], [(3, 5, 15), (1, 10, 10)],
      931898730429416831194031055044584974930879059976741702274429083233107197449423030957224460101919544525151255573140⟩)
    (by decide +kernel) ![0, 1, 2, 3, 4, 6] (by decide) (by decide)
  rw [show Finset.univ.image (![0, 1, 2, 3, 4, 6] : Fin 6 → ℤ) = {0, 1, 2, 3, 4, 6} by decide] at h
  norm_num at h ⊢; exact h

theorem lower_012347 : 7 / 30 ≤ Gamma {0, 1, 2, 3, 4, 7} := by
  have h := le_Gamma_of_chk (M := 180) (L := 96) (x := [0, 1, 2, 3, 4, 7])
    (c := ⟨[3, 5], [(1, 45, 90), (4, 90, 90)],
      299933748455094731714599637927723270865061037817444324467287268023434909274734565459277866612826264273521662159911426410914942916904123584034701732924219970049035557310955648381595225844587367747556630144214201620372614690823597519102448038421167582553513803⟩)
    (by decide +kernel) ![0, 1, 2, 3, 4, 7] (by decide) (by decide)
  rw [show Finset.univ.image (![0, 1, 2, 3, 4, 7] : Fin 6 → ℤ) = {0, 1, 2, 3, 4, 7} by decide] at h
  norm_num at h ⊢; exact h

/-- **Theorem 1.3.** `6 Γ({0,1,2,3,4,5}) = 48/35`. -/
theorem six_012345 : 6 * Gamma {0, 1, 2, 3, 4, 5} = 48 / 35 :=
  le_antisymm six_upper (by linarith [lower_012345])

/-- Phases for `012456`. -/
def phase_012456 (i : ℤ) : ℝ :=
  if i = 1 then 2 / 13 else if i = 2 then 3 / 13
    else if i = 4 then 10 / 13 else if i = 5 then 9 / 26 else 0

theorem upper_012456 : Gamma {0, 1, 2, 4, 5, 6} ≤ 3 / 13 := by
  have p : phase_012456 0 = 0 ∧ phase_012456 1 = 2 / 13 ∧ phase_012456 2 = 3 / 13 ∧
      phase_012456 4 = 10 / 13 ∧ phase_012456 5 = 9 / 26 ∧ phase_012456 6 = 0 := by
    simp [phase_012456]
  refine Gamma_le_of_witness phase_012456 fun s t => ?_
  have h := Gamma_le_of_chains (V := {0, 1, 2, 4, 5, 6}) phase_012456 (w := 6 / 13)
    (by norm_num) (fun x ⟨h0, h1⟩ => ?_) s t
  · obtain ⟨i, hi, h⟩ := h; exact ⟨i, hi, by linarith⟩
  rcases le_total x (3 / 26) with c1 | c1
  · exact ⟨6, 0, [(5, 0), (4, 0)], by decide, by chain_check p⟩
  rcases le_total x (9 / 52) with c2 | c2
  · exact ⟨0, 0, [(1, 0), (2, 0), (6, 0)], by decide, by chain_check p⟩
  rcases le_total x (4 / 13) with c3 | c3
  · exact ⟨0, 0, [(1, 0), (2, 0)], by decide, by chain_check p⟩
  rcases le_total x (5 / 13) with c4 | c4
  · exact ⟨4, -2, [(1, 0), (2, 0)], by decide, by chain_check p⟩
  rcases le_total x (35 / 78) with c5 | c5
  · exact ⟨0, 0, [(2, -1), (5, -2), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (6 / 13) with c6 | c6
  · exact ⟨0, 0, [(2, -1), (4, -2)], by decide, by chain_check p⟩
  rcases le_total x (8 / 13) with c7 | c7
  · exact ⟨0, 0, [(2, -1), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (35 / 52) with c8 | c8
  · exact ⟨0, 0, [(4, -3), (2, -1), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (47 / 65) with c9 | c9
  · exact ⟨6, -4, [(4, -3), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (29 / 39) with c10 | c10
  · exact ⟨0, 0, [(6, -4), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (21 / 26) with c11 | c11
  · exact ⟨5, -4, [(6, -4), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (23 / 26) with c12 | c12
  · exact ⟨4, -4, [(5, -4), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (12 / 13) with c13 | c13
  · exact ⟨2, -2, [(6, -5), (5, -4)], by decide, by chain_check p⟩
  rcases le_total x (25 / 26) with c14 | c14
  · exact ⟨0, 0, [(2, -2), (4, -4), (6, -5)], by decide, by chain_check p⟩
  · exact ⟨0, 0, [(5, -5), (4, -4)], by decide, by chain_check p⟩

/-- **Theorem 1.3.** `6 Γ({0,1,2,4,5,6}) = 18/13`. -/
theorem six_012456 : 6 * Gamma {0, 1, 2, 4, 5, 6} = 18 / 13 :=
  le_antisymm (by linarith [upper_012456]) (by linarith [lower_012456])

/-- Phases for `012346`. -/
def phase_012346 (i : ℤ) : ℝ :=
  if i = 1 then 2 / 15 else if i = 2 then 1 / 5 else if i = 3 then 13 / 15
    else if i = 4 then 7 / 15 else 0

theorem upper_012346 : Gamma {0, 1, 2, 3, 4, 6} ≤ 7 / 30 := by
  have p : phase_012346 0 = 0 ∧ phase_012346 1 = 2 / 15 ∧ phase_012346 2 = 1 / 5 ∧
      phase_012346 3 = 13 / 15 ∧ phase_012346 4 = 7 / 15 ∧ phase_012346 6 = 0 := by
    simp [phase_012346]
  refine Gamma_le_of_witness phase_012346 fun s t => ?_
  have h := Gamma_le_of_chains (V := {0, 1, 2, 3, 4, 6}) phase_012346 (w := 7 / 15)
    (by norm_num) (fun x ⟨h0, h1⟩ => ?_) s t
  · obtain ⟨i, hi, h⟩ := h; exact ⟨i, hi, by linarith⟩
  rcases le_total x (1 / 9) with c1 | c1
  · exact ⟨6, 0, [(4, 0), (3, 0)], by decide, by chain_check p⟩
  rcases le_total x (2 / 15) with c2 | c2
  · exact ⟨0, 0, [(2, 0), (6, 0)], by decide, by chain_check p⟩
  rcases le_total x (1 / 6) with c3 | c3
  · exact ⟨4, -1, [(2, 0), (6, 0)], by decide, by chain_check p⟩
  rcases le_total x (1 / 3) with c4 | c4
  · exact ⟨0, 0, [(1, 0), (2, 0)], by decide, by chain_check p⟩
  rcases le_total x (2 / 5) with c5 | c5
  · exact ⟨6, -2, [(1, 0), (2, 0)], by decide, by chain_check p⟩
  rcases le_total x (8 / 15) with c6 | c6
  · exact ⟨0, 0, [(3, -2), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (19 / 30) with c7 | c7
  · exact ⟨0, 0, [(2, -1), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (2 / 3) with c8 | c8
  · exact ⟨4, -3, [(2, -1), (6, -3)], by decide, by chain_check p⟩
  rcases le_total x (3 / 4) with c9 | c9
  · exact ⟨0, 0, [(4, -3), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (7 / 9) with c10 | c10
  · exact ⟨3, -3, [(6, -4), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (13 / 15) with c11 | c11
  · exact ⟨0, 0, [(3, -3), (4, -3)], by decide, by chain_check p⟩
  rcases le_total x (11 / 12) with c12 | c12
  · exact ⟨6, -5, [(3, -3), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (29 / 30) with c13 | c13
  · exact ⟨0, 0, [(4, -4), (6, -5), (3, -3)], by decide, by chain_check p⟩
  · exact ⟨0, 0, [(4, -4), (3, -3)], by decide, by chain_check p⟩

/-- **Theorem 1.3.** `6 Γ({0,1,2,3,4,6}) = 7/5`. -/
theorem six_012346 : 6 * Gamma {0, 1, 2, 3, 4, 6} = 7 / 5 :=
  le_antisymm (by linarith [upper_012346]) (by linarith [lower_012346])

/-- Phases for `012347`. -/
def phase_012347 (i : ℤ) : ℝ :=
  if i = 1 then 7 / 15 else if i = 2 then 5 / 6 else if i = 3 then 4 / 5
    else if i = 4 then 23 / 30 else 0

theorem upper_012347 : Gamma {0, 1, 2, 3, 4, 7} ≤ 7 / 30 := by
  have p : phase_012347 0 = 0 ∧ phase_012347 1 = 7 / 15 ∧ phase_012347 2 = 5 / 6 ∧
      phase_012347 3 = 4 / 5 ∧ phase_012347 4 = 23 / 30 ∧ phase_012347 7 = 0 := by
    simp [phase_012347]
  refine Gamma_le_of_witness phase_012347 fun s t => ?_
  have h := Gamma_le_of_chains (V := {0, 1, 2, 3, 4, 7}) phase_012347 (w := 7 / 15)
    (by norm_num) (fun x ⟨h0, h1⟩ => ?_) s t
  · obtain ⟨i, hi, h⟩ := h; exact ⟨i, hi, by linarith⟩
  rcases le_total x (1 / 15) with c1 | c1
  · exact ⟨7, 0, [(1, 0), (3, 0)], by decide, by chain_check p⟩
  rcases le_total x (7 / 90) with c2 | c2
  · exact ⟨0, 0, [(4, -1), (7, 0), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (7 / 40) with c3 | c3
  · exact ⟨0, 0, [(4, -1), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (19 / 60) with c4 | c4
  · exact ⟨0, 0, [(2, -1), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (7 / 18) with c5 | c5
  · exact ⟨4, -2, [(2, -1), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (17 / 40) with c6 | c6
  · exact ⟨0, 0, [(4, -2), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (1 / 2) with c7 | c7
  · exact ⟨3, -2, [(4, -2), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (17 / 30) with c8 | c8
  · exact ⟨3, -2, [(7, -3), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (23 / 30) with c9 | c9
  · exact ⟨4, -3, [(3, -2), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (49 / 60) with c10 | c10
  · exact ⟨3, -3, [(7, -5), (4, -3)], by decide, by chain_check p⟩
  rcases le_total x (43 / 50) with c11 | c11
  · exact ⟨4, -4, [(2, -2), (7, -5)], by decide, by chain_check p⟩
  · exact ⟨0, 0, [(1, -1), (2, -2)], by decide, by chain_check p⟩

/-- **Theorem 1.3.** `6 Γ({0,1,2,3,4,7}) = 7/5`. -/
theorem six_012347 : 6 * Gamma {0, 1, 2, 3, 4, 7} = 7 / 5 :=
  le_antisymm (by linarith [upper_012347]) (by linarith [lower_012347])

/-- Phases for `012567`. -/
def phase_012567 (i : ℤ) : ℝ :=
  if i = 1 then 4 / 17 else if i = 2 then 9 / 17
    else if i = 5 then 9 / 17 else if i = 6 then 4 / 17 else 0

theorem upper_012567 : Gamma {0, 1, 2, 5, 6, 7} ≤ 4 / 17 := by
  have p : phase_012567 0 = 0 ∧ phase_012567 1 = 4 / 17 ∧ phase_012567 2 = 9 / 17 ∧
      phase_012567 5 = 9 / 17 ∧ phase_012567 6 = 4 / 17 ∧ phase_012567 7 = 0 := by
    simp [phase_012567]
  refine Gamma_le_of_witness phase_012567 fun s t => ?_
  have h := Gamma_le_of_chains (V := {0, 1, 2, 5, 6, 7}) phase_012567 (w := 8 / 17)
    (by norm_num) (fun x ⟨h0, h1⟩ => ?_) s t
  · obtain ⟨i, hi, h⟩ := h; exact ⟨i, hi, by linarith⟩
  rcases le_total x (3 / 17) with c1 | c1
  · exact ⟨0, 0, [(1, 0), (2, 0)], by decide, by chain_check p⟩
  rcases le_total x (1 / 5) with c2 | c2
  · exact ⟨7, -1, [(5, -1), (2, 0)], by decide, by chain_check p⟩
  rcases le_total x (4 / 17) with c3 | c3
  · exact ⟨0, 0, [(1, 0), (5, -1)], by decide, by chain_check p⟩
  rcases le_total x (5 / 17) with c4 | c4
  · exact ⟨2, -1, [(1, 0), (5, -1)], by decide, by chain_check p⟩
  rcases le_total x (8 / 17) with c5 | c5
  · exact ⟨0, 0, [(2, -1), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (1 / 2) with c6 | c6
  · exact ⟨5, -3, [(7, -3), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (55 / 102) with c7 | c7
  · exact ⟨0, 0, [(6, -3), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (10 / 17) with c8 | c8
  · exact ⟨0, 0, [(5, -3), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (21 / 34) with c9 | c9
  · exact ⟨7, -4, [(5, -3), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (76 / 119) with c10 | c10
  · exact ⟨0, 0, [(7, -4), (5, -3)], by decide, by chain_check p⟩
  rcases le_total x (59 / 85) with c11 | c11
  · exact ⟨6, -4, [(7, -4), (1, 0)], by decide, by chain_check p⟩
  rcases le_total x (12 / 17) with c12 | c12
  · exact ⟨0, 0, [(6, -4), (7, -4)], by decide, by chain_check p⟩
  rcases le_total x (13 / 17) with c13 | c13
  · exact ⟨5, -4, [(6, -4), (2, -1)], by decide, by chain_check p⟩
  rcases le_total x (4 / 5) with c14 | c14
  · exact ⟨2, -2, [(7, -5), (6, -4)], by decide, by chain_check p⟩
  rcases le_total x (14 / 17) with c15 | c15
  · exact ⟨0, 0, [(2, -2), (5, -4)], by decide, by chain_check p⟩
  rcases le_total x (76 / 85) with c16 | c16
  · exact ⟨1, -1, [(6, -5), (5, -4)], by decide, by chain_check p⟩
  rcases le_total x (16 / 17) with c17 | c17
  · exact ⟨0, 0, [(2, -2), (6, -5)], by decide, by chain_check p⟩
  rcases le_total x (84 / 85) with c18 | c18
  · exact ⟨0, 0, [(5, -5), (7, -6)], by decide, by chain_check p⟩
  · exact ⟨6, -6, [(2, -2), (7, -6)], by decide, by chain_check p⟩

/-! ### The classification -/

/-- An affine image of a set of integers. -/
def IsImage (P V : Finset ℤ) : Prop := ∃ a b : ℤ, b ≠ 0 ∧ V = P.image fun x => a + b * x

theorem IsImage.Gamma_eq {P V : Finset ℤ} (h : IsImage P V) : Gamma V = Gamma P := by
  obtain ⟨a, b, hb, rfl⟩ := h
  exact Gamma_image P a hb

theorem six_dichotomy {V : Finset ℤ} (hV : V.card = 6) : 24 / 17 ≤ 6 * Gamma V ∨
    IsImage {0, 1, 2, 3, 4, 5} V ∨ IsImage {0, 1, 2, 4, 5, 6} V ∨ IsImage {0, 1, 2, 3, 4, 6} V ∨
      IsImage {0, 1, 2, 3, 4, 7} V := by
  let e : Fin 6 ≃ V := (V.equivFinOfCardEq hV).symm
  have he : Function.Injective fun i => (e i).1 := fun i j h => e.injective (Subtype.ext h)
  rcases classify he with h | ⟨P, hP, σ, a, b, h⟩
  · left; linarith [Gathers.le_Gamma e (by norm_num) h]
  right
  have hb : b ≠ 0 := by
    rintro rfl
    simp only [zero_mul, add_zero] at h
    exact absurd (σ.injective (he ((h 0).trans (h 1).symm))) (by decide)
  have hVP : V = (Finset.univ.image fun i : Fin 6 => (nth P i : ℤ)).image fun x => a + b * x := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
    constructor
    · intro hx
      refine ⟨σ.symm (e.symm ⟨x, hx⟩), ?_⟩
      rw [← h, Equiv.apply_symm_apply]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    · rintro ⟨i, rfl⟩
      rw [← h]; exact (e (σ i)).2
  simp only [specials, List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨a, b, hb, hVP.trans (congrArg _ (by decide))⟩
  · exact Or.inr (Or.inl ⟨a, b, hb, hVP.trans (congrArg _ (by decide))⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, b, hb, hVP.trans (congrArg _ (by decide))⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, hb, hVP.trans (congrArg _ (by decide))⟩))

/-- **Theorem 1.3, the complete list below `24/17`.** Six integers satisfy `6 Γ(V) < 24/17` exactly
if they are, up to translation and nonzero dilation, one of `012345`, `012456`, `012346`, `012347`.
The values are given by `six_012345`, `six_012456`, `six_012346` and `six_012347`. -/
theorem six_lt_iff {V : Finset ℤ} (hV : V.card = 6) : 6 * Gamma V < 24 / 17 ↔
    IsImage {0, 1, 2, 3, 4, 5} V ∨ IsImage {0, 1, 2, 4, 5, 6} V ∨ IsImage {0, 1, 2, 3, 4, 6} V ∨
      IsImage {0, 1, 2, 3, 4, 7} V := by
  constructor
  · intro h
    exact (six_dichotomy hV).resolve_left (not_le.2 h)
  · rintro (h | h | h | h) <;> rw [h.Gamma_eq]
    · rw [six_012345]; norm_num
    · rw [six_012456]; norm_num
    · rw [six_012346]; norm_num
    · rw [six_012347]; norm_num

/-- **Theorem 1.3, integers.** `6 Γ(V) ≥ 48/35` for six different integers. -/
theorem six_le {V : Finset ℤ} (hV : V.card = 6) : 48 / 35 ≤ 6 * Gamma V := by
  rcases six_dichotomy hV with h | h | h | h | h
  · exact le_trans (by norm_num) h
  · rw [h.Gamma_eq, six_012345]
  · rw [h.Gamma_eq, six_012456]; norm_num
  · rw [h.Gamma_eq, six_012346]; norm_num
  · rw [h.Gamma_eq, six_012347]; norm_num

/-- **Theorem 1.3, integers.** Equality holds exactly for six-term arithmetic progressions. -/
theorem six_eq_iff {V : Finset ℤ} (hV : V.card = 6) :
    6 * Gamma V = 48 / 35 ↔ IsImage {0, 1, 2, 3, 4, 5} V := by
  constructor
  · intro h
    rcases six_dichotomy hV with h' | h' | h' | h' | h'
    · rw [h] at h'; norm_num at h'
    · exact h'
    · rw [h'.Gamma_eq, six_012456] at h; norm_num at h
    · rw [h'.Gamma_eq, six_012346] at h; norm_num at h
    · rw [h'.Gamma_eq, six_012347] at h; norm_num at h
  · intro h; rw [h.Gamma_eq, six_012345]

/-- **Theorem 1.3.** `a_6 = 48/35`. -/
theorem aConst_six_eq : aConst 6 = 48 / 35 := by
  refine le_antisymm aConst_six.2 ?_
  have : Nonempty {V : Finset ℤ // V.card = 6} := ⟨⟨{0, 1, 2, 3, 4, 5}, by decide⟩⟩
  refine le_ciInf fun ⟨V, hV⟩ => ?_
  have := six_le hV
  push_cast; exact this

/-- **Theorem 1.3, the boundary.** `6 Γ({0,1,2,5,6,7}) = 24/17`. -/
theorem six_012567 : 6 * Gamma {0, 1, 2, 5, 6, 7} = 24 / 17 := by
  refine le_antisymm (by linarith [upper_012567]) (not_lt.1 fun h => ?_)
  have key : ∀ P : Finset ℤ, IsImage P {0, 1, 2, 5, 6, 7} → ∃ a b : ℤ, b ≠ 0 ∧
      (∀ x ∈ P, a + b * x ∈ ({0, 1, 2, 5, 6, 7} : Finset ℤ)) := by
    rintro P ⟨a, b, hb, h⟩
    exact ⟨a, b, hb, fun x hx => by rw [h]; exact Finset.mem_image_of_mem _ hx⟩
  rcases (six_lt_iff (by decide)).1 h with h | h | h | h <;> obtain ⟨a, b, hb, h⟩ := key _ h <;>
  · simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h
    omega

/-- **After Theorem 1.3.** Six different positive integer speeds with midpoint `m` and diameter `D`,
without a free shift: `max_t min_i ‖α_i + v_i t‖ ≥ 8/35 - D/(4m)` for all phases. -/
theorem shifted_six {V : Finset ℤ} (hV : V.card = 6) (hne : V.Nonempty) (hpos : ∀ u ∈ V, 0 < u)
    (α : V → Circ) : 8 / 35 - ((V.max' hne - V.min' hne : ℤ) : ℝ) /
        (4 * (((V.min' hne + V.max' hne : ℤ) : ℝ) / 2))
      ≤ ⨆ t : Circ, ⨅ u : V, ‖α u + u.1 • t‖ := by
  have h := shifted_lower_bound V hne hpos α
  rw [hV, aConst_six_eq, mul_div_assoc] at h
  push_cast at h ⊢; linarith

/-! ### Integer vectors -/

section
variable {r : ℕ}

/-- A six-term arithmetic progression of vectors. -/
def IsVectorAP (V : Finset (Fin r → ℤ)) : Prop := ∃ a d : Fin r → ℤ, d ≠ 0 ∧
  V = ({0, 1, 2, 3, 4, 5} : Finset ℤ).image fun i => a + i • d

theorem IsVectorAP.le {V : Finset (Fin r → ℤ)} (h : IsVectorAP V) :
    6 * GammaRank V ≤ 48 / 35 := by
  obtain ⟨a, d, hd, rfl⟩ := h
  have hf : Set.InjOn (fun i : ℤ => a + i • d) (({0, 1, 2, 3, 4, 5} : Finset ℤ) : Set ℤ) :=
    fun x _ y _ h => smul_left_injective ℤ hd (add_left_cancel h)
  have : Nonempty ({0, 1, 2, 3, 4, 5} : Finset ℤ) := ⟨⟨0, by decide⟩⟩
  have h1 : GammaRank (({0, 1, 2, 3, 4, 5} : Finset ℤ).image fun i => a + i • d)
      ≤ Gamma {0, 1, 2, 3, 4, 5} := by
    refine freeSep_le_of_sim (imageEquiv _ _ hf)
      (fun s t => (s + ∑ j, a j • t j, ∑ j, d j • t j)) fun s t u => ?_
    rw [imageEquiv_val]
    simp only [Pi.add_apply, Pi.smul_apply, add_smul, smul_assoc, Finset.sum_add_distrib,
      Finset.smul_sum, add_assoc]
  linarith [six_upper]

/-- A collinear set of six vectors has a coordinate that takes different values on it, and this
coordinate alone separates the runners. -/
theorem collinear_six {V : Finset (Fin r → ℤ)} (hV : V.card = 6)
    (hc : Collinear ℝ (realVec '' (V : Set (Fin r → ℤ)))) : ∃ W : Finset ℤ, W.card = 6 ∧
      Gamma W ≤ GammaRank V ∧ (IsImage {0, 1, 2, 3, 4, 5} W → IsVectorAP V) := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by omega : 1 < V.card)
  rw [collinear_iff_minors ha hb hab] at hc
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hab
  have hD : a j - b j ≠ 0 := sub_ne_zero.2 hj
  have key : ∀ u ∈ V, ∀ w ∈ V, ∀ i, (a j - b j) * (u i - w i) = (a i - b i) * (u j - w j) := by
    intro u hu w hw i
    linear_combination hc w hw i j - hc u hu i j
  have hf : Set.InjOn (fun u : Fin r → ℤ => u j) (V : Set (Fin r → ℤ)) := by
    intro u hu w hw h
    ext i
    have h1 := key u hu w hw i
    simp only at h
    rw [h, sub_self, mul_zero, mul_eq_zero] at h1
    exact sub_eq_zero.1 (h1.resolve_left hD)
  have hne : Nonempty V := ⟨⟨a, ha⟩⟩
  refine ⟨V.image fun u => u j, by rw [Finset.card_image_of_injOn hf, hV], ?_, ?_⟩
  · refine freeSep_le_of_restrict (imageEquiv _ _ hf) (fun t => Pi.single j t) fun u t => ?_
    rw [imageEquiv_val, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro i _ hij; rw [Pi.single_eq_of_ne hij, smul_zero]
    · simp
  · rintro ⟨p, q, hq, hW⟩
    have hmem : ∀ i ∈ ({0, 1, 2, 3, 4, 5} : Finset ℤ), ∃ u ∈ V, u j = p + q * i := by
      intro i hi
      have : p + q * i ∈ V.image fun u => u j := by rw [hW]; exact Finset.mem_image_of_mem _ hi
      simpa using this
    obtain ⟨u₀, hu₀, h0⟩ := hmem 0 (by decide)
    obtain ⟨u₁, hu₁, h1⟩ := hmem 1 (by decide)
    have hline : ∀ i : ℤ, ∀ u ∈ V, u j = p + q * i → u = u₀ + i • (u₁ - u₀) := by
      intro i u hu h
      ext l
      have e1 := key u hu u₀ hu₀ l; have e2 := key u₁ hu₁ u₀ hu₀ l
      rw [h, h0] at e1; rw [h1, h0] at e2
      have e3 : (a j - b j) * (u l - (u₀ l + i * (u₁ l - u₀ l))) = 0 := by
        linear_combination e1 - i * e2
      simpa using sub_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left hD)
    refine ⟨u₀, u₁ - u₀, ?_, ?_⟩
    · intro h
      rw [sub_eq_zero.1 h, h0] at h1
      apply hq; linarith
    · ext u
      rw [Finset.mem_image]
      constructor
      · intro hu
        have h2 : u j ∈ V.image fun u => u j := Finset.mem_image_of_mem _ hu
        rw [hW, Finset.mem_image] at h2
        obtain ⟨i, hi, h2⟩ := h2
        exact ⟨i, hi, (hline i u hu h2.symm).symm⟩
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨u, hu, h2⟩ := hmem i hi
        rwa [← hline i u hu h2]

/-- **Theorem 1.3, vectors.** `6 Γ(V) ≥ 48/35` for six different integer vectors of any length. -/
theorem six_le_rank {V : Finset (Fin r → ℤ)} (hV : V.card = 6) : 48 / 35 ≤ 6 * GammaRank V := by
  have h := aConst_le_rank V
  rw [hV, aConst_six_eq] at h
  exact_mod_cast h

/-- **Theorem 1.3, vectors.** Equality holds exactly for six-term arithmetic progressions. -/
theorem six_eq_iff_rank {V : Finset (Fin r → ℤ)} (hV : V.card = 6) :
    6 * GammaRank V = 48 / 35 ↔ IsVectorAP V := by
  refine ⟨fun h => ?_, fun h => le_antisymm h.le (six_le_rank hV)⟩
  by_cases hc : Collinear ℝ (realVec '' (V : Set (Fin r → ℤ)))
  · obtain ⟨W, hW, hle, hAP⟩ := collinear_six hV hc
    exact hAP ((six_eq_iff hW).1 (le_antisymm (by linarith) (six_le hW)))
  · have := noncollinear_six hV hc
    rw [h] at this; norm_num at this

end

/-! ### Real speeds -/

/-- Real speeds with real time are separated at least as well as the vectors of their coordinates in
an integral basis. -/
theorem exists_GammaRank_le_real {v : Fin 6 → ℝ} (hv : Function.Injective v) :
    ∃ (r : ℕ) (β : Fin r → ℝ) (V : Finset (Fin r → ℤ)), V.card = 6 ∧
      Finset.univ.image v = V.image (fun u => ∑ j, u j * β j) ∧
      GammaRank V ≤ freeSep fun (i : Fin 6) (t : ℝ) => ((v i * t : ℝ) : Circ) := by
  classical
  obtain ⟨r, β, A, hβ, hA⟩ := exists_integral_basis v
  have hinj : Function.Injective A := fun i j h => hv (by rw [hA, hA, h])
  let e : Fin 6 ≃ Finset.univ.image A := Equiv.ofBijective
    (fun i => ⟨A i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact ⟨i, rfl⟩⟩
  refine ⟨r, β, Finset.univ.image A, by rw [Finset.card_image_of_injective _ hinj]; rfl, ?_, ?_⟩
  · rw [Finset.image_image]; exact Finset.image_congr fun i _ => hA i
  refine le_ciInf fun α => (ciInf_le ⟨0, ?_⟩ (α ∘ e.symm)).trans (ciSup_le fun ⟨s, t⟩ => ?_)
  · rintro _ ⟨β, rfl⟩
    exact Real.iSup_nonneg fun p => Real.iInf_nonneg fun i => norm_nonneg _
  by_contra hc
  push Not at hc
  set S := ⨆ p : Circ × ℝ, ⨅ i, ‖p.1 + α i + ((v i * p.2 : ℝ) : Circ)‖ with hS
  let U : Set (UnitAddTorus (Fin r)) := {x | S < ⨅ i, ‖(∑ j, A i j • x j) + (s + α i)‖}
  have hU : IsOpen U := by
    refine isOpen_lt continuous_const ((continuous_iInf_norm fun i => s + α i).comp
      (g := fun x : Fin 6 → Circ => ⨅ i, ‖x i + (s + α i)‖)
      (f := fun (x : UnitAddTorus (Fin r)) i => ∑ j, A i j • x j) ?_)
    fun_prop
  have ht : t ∈ U := by
    refine hc.trans_le (le_ciInf fun i => (ciInf_le (bddBelow_norm _) (e i)).trans (le_of_eq ?_))
    rw [Function.comp_apply, Equiv.symm_apply_apply, add_comm]; rfl
  obtain ⟨τ, -, h⟩ := exists_orbit_mem hβ hU ⟨t, ht⟩
  refine absurd (le_ciSup (bddAbove_sep (φ := fun (i : Fin 6) (t : ℝ) => ((v i * t : ℝ) : Circ)) α)
    (s, τ)) (not_le.2 ?_)
  refine lt_of_lt_of_eq h (iInf_congr fun i => ?_)
  rw [add_comm]
  congr 2
  have : ∀ j, A i j • orbit β τ j = ((A i j * (τ * β j) : ℝ) : Circ) := fun j => by
    rw [orbit, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  simp only [this]
  rw [hA, Finset.sum_mul]
  have e2 := map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
    (fun j => A i j * (τ * β j)) Finset.univ
  refine e2.symm.trans (congrArg _ (Finset.sum_congr rfl fun j _ => by ring))

/-- The real speeds form a six-term arithmetic progression. -/
def IsRealAP (v : Fin 6 → ℝ) : Prop := ∃ a d : ℝ, d ≠ 0 ∧
  Finset.univ.image v = ({0, 1, 2, 3, 4, 5} : Finset ℤ).image fun i : ℤ => a + i * d

/-- **Theorem 1.3, real speeds.** `6 Γ ≥ 48/35` for six different real speeds and real time. -/
theorem six_le_real {v : Fin 6 → ℝ} (hv : Function.Injective v) :
    48 / 35 ≤ 6 * freeSep fun (i : Fin 6) (t : ℝ) => ((v i * t : ℝ) : Circ) := by
  obtain ⟨r, β, V, hV, -, hle⟩ := exists_GammaRank_le_real hv
  linarith [six_le_rank hV]

/-- **Theorem 1.3, real speeds.** Equality holds exactly for six-term arithmetic progressions. -/
theorem six_eq_iff_real {v : Fin 6 → ℝ} (hv : Function.Injective v) :
    6 * (freeSep fun (i : Fin 6) (t : ℝ) => ((v i * t : ℝ) : Circ)) = 48 / 35 ↔ IsRealAP v := by
  constructor
  · intro h
    obtain ⟨r, β, V, hV, him, hle⟩ := exists_GammaRank_le_real hv
    obtain ⟨a, d, -, rfl⟩ := (six_eq_iff_rank hV).1 (le_antisymm (by linarith) (six_le_rank hV))
    have h1 : Finset.univ.image v = ({0, 1, 2, 3, 4, 5} : Finset ℤ).image fun i : ℤ =>
        (∑ j, a j * β j) + i * ∑ j, d j * β j := by
      rw [him, Finset.image_image]
      refine Finset.image_congr fun i _ => ?_
      simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    refine ⟨_, _, fun h0 => ?_, h1⟩
    have h2 := congrArg Finset.card h1
    rw [h0, Finset.card_image_of_injective _ hv] at h2
    simp at h2
  · rintro ⟨a, d, hd, him⟩
    refine le_antisymm ?_ (six_le_real hv)
    have hf : Set.InjOn (fun i : ℤ => a + i * d) (({0, 1, 2, 3, 4, 5} : Finset ℤ) : Set ℤ) :=
      fun x _ y _ h => Int.cast_injective (mul_right_cancel₀ hd (add_left_cancel h))
    let e₁ := imageEquiv ({0, 1, 2, 3, 4, 5} : Finset ℤ) (fun i : ℤ => a + i * d) hf
    let e₂ : Fin 6 ≃ Finset.univ.image v := Equiv.ofBijective
      (fun i => ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun a b h => hv (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact ⟨i, rfl⟩⟩
    let e : ({0, 1, 2, 3, 4, 5} : Finset ℤ) ≃ Fin 6 :=
      (e₁.trans (Equiv.subtypeEquivRight fun x => by rw [him])).trans e₂.symm
    have he : ∀ u, v (e u) = a + u.1 * d := fun u =>
      congrArg Subtype.val (e₂.apply_symm_apply
        ((Equiv.subtypeEquivRight fun x => by rw [him]) (e₁ u)))
    have : Nonempty ({0, 1, 2, 3, 4, 5} : Finset ℤ) := ⟨⟨0, by decide⟩⟩
    have h1 : (freeSep fun (i : Fin 6) (t : ℝ) => ((v i * t : ℝ) : Circ))
        ≤ Gamma {0, 1, 2, 3, 4, 5} := by
      refine freeSep_le_of_sim e
        (fun s t => (s + ((a * t : ℝ) : Circ), ((d * t : ℝ) : Circ))) fun s t u => ?_
      rw [he, ← AddCircle.coe_zsmul, zsmul_eq_mul, add_assoc, ← AddCircle.coe_add]
      congr 2; ring
    linarith [six_upper]

end Paper2
