module

public import Gain55.HighDefs
public import Gain55.TableTests

@[expose] public section

/-!
Section 6, the mass of the high speeds: (21), (22) and the cutoffs h > 1/2 and ℓ < 0.46. The
profile bounds (7) and the lattice estimates (20a), (20b) are hypotheses.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n c : ℝ} {V A W : Finset ℕ} {G : ℕ} {F : ℝ → ℝ} {K : ℝ → ℝ → ℝ}

/-! ### Double sums over sets of speeds -/

private theorem highMass_fracN_nonneg (hn : 0 < n) (A : Finset ℕ) : 0 ≤ fracN n A :=
  div_nonneg (Nat.cast_nonneg _) hn.le

private theorem highMass_fracN_union (n : ℝ) (h : Disjoint A W) :
    fracN n (A ∪ W) = fracN n A + fracN n W := by
  unfold fracN
  rw [card_union_of_disjoint h, Nat.cast_add, add_div]

private theorem highMass_image_inj (hG : 0 < G) (A : Finset ℕ) :
    Set.InjOn (fun u => G*u) (↑A : Set ℕ) :=
  fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hG h

private theorem highMass_fracN_image (n : ℝ) (hG : 0 < G) (A : Finset ℕ) :
    fracN n (A.image (G * ·)) = fracN n A := by
  rw [fracN, card_image_of_injOn (highMass_image_inj hG A), fracN]

/-- Multiplying all speeds by G does not change a double sum. -/
theorem highMass_sum_image (n : ℝ) (K : ℝ → ℝ → ℝ) (hG : 0 < G) (A W : Finset ℕ) :
    kernelSum n K (A.image (G * ·)) (W.image (G * ·)) = kernelSum n K A W := by
  unfold kernelSum
  rw [sum_image (highMass_image_inj hG A)]
  refine congrArg (· / n^2) (sum_congr rfl fun u _ => ?_)
  rw [sum_image (highMass_image_inj hG W)]
  exact sum_congr rfl fun w _ => by rw [(pairing_scale hG u w).1, (pairing_scale hG u w).2]

/-- A bound on the entries bounds the double sum by a product of masses. -/
private theorem highMass_sum_le (hn : 0 < n) (h : ∀ v ∈ A, ∀ w ∈ W,
    K (pairingX n v w) (pairingY n v w) ≤ c) : kernelSum n K A W ≤ c*fracN n A*fracN n W := by
  unfold kernelSum fracN
  refine (div_le_div_of_nonneg_right (sum_le_sum fun v hv => sum_le_sum (h v hv))
    (sq_nonneg n)).trans_eq ?_
  simp only [sum_const, nsmul_eq_mul]
  field_simp

/-- The diagonal entries vanish, which saves c/N per unit of mass. -/
private theorem highMass_sum_diag (hn : 0 < n)
    (h0 : ∀ v, K (pairingX n v v) (pairingY n v v) = 0)
    (h : ∀ v ∈ A, ∀ w ∈ A, K (pairingX n v w) (pairingY n v w) ≤ c) :
    kernelSum n K A A ≤ c*(fracN n A^2 - fracN n A/n) := by
  have hrow (v) (hv : v ∈ A) :
      ∑ w ∈ A, K (pairingX n v w) (pairingY n v w) ≤ c*(A.card - 1) := by
    rw [← sum_erase_add _ _ hv, h0 v, add_zero]
    refine (sum_le_sum fun w hw => h v hv w (mem_of_mem_erase hw)).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_erase_of_mem hv, Nat.cast_sub (card_pos.mpr ⟨v,hv⟩),
      Nat.cast_one, mul_comm]
  unfold kernelSum fracN
  refine (div_le_div_of_nonneg_right (sum_le_sum hrow) (sq_nonneg n)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  field_simp

private theorem highMass_slower {v w : ℕ} (hn : 0 < n) (h : w ≤ v) :
    pairingX n v w ≤ pairingY n v w :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-! ### The auxiliary profile -/

private theorem highMass_aux_steep : TableSteep auxTable 1 1 := by decide +kernel

theorem highMass_aux_pairing : PairingProfile auxF 1 := by
  have h := tableProfile_pairing auxTable_valid
  rwa [auxTable_mass] at h

/-- The second test of (4) for the auxiliary profile, with its error inside Δ. -/
theorem Almost.highMass_aux_slower (H : Almost n V) {S : Finset ℕ} (hS : S ⊆ V) :
    fracN n S ≤ charge n V S + kernelSum n (rowSlower auxF) S V + 0.000005 ∧
      fracN n S ≤ 0.055 + kernelSum n (rowSlower auxF) S V + 0.000005 := by
  have h := H.test_slower hS highMass_aux_pairing
  have he := H.pairing_error_slower (L := 9) (Λ := 9) hS highMass_aux_pairing
    (fun s t => by
      simpa [auxF] using tableProfile_steep auxTable_valid one_pos highMass_aux_steep s t)
    le_rfl
  have h₁ := min_le_left (charge n V S) (0.055 + holes n V)
  have h₂ := min_le_right (charge n V S) (0.055 + holes n V)
  constructor <;> linarith [H.loss]

private theorem AuxBounds.kernel_all (hA : AuxBounds F) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    kernelKPlus F x y ≤ 1.001 := by
  rcases le_or_gt x y with h|h
  · exact hA.kernel x y hx h
  · rw [kernelKPlus_symm F h.ne']; exact hA.kernel y x hy h.le

private theorem AuxBounds.slower_all (hA : AuxBounds F) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rowSlower F x y ≤ 1.38 := by
  unfold rowSlower
  split_ifs with h
  · linarith [hA.row x y hx h]
  · exact hA.reverse y x hy (not_le.mp h).le

private theorem AuxBounds.slower_le (hA : AuxBounds F) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    rowSlower F x y ≤ 1.001 := by
  rw [rowSlower, ite_eq_left h]; exact hA.row x y hx h

/-- Internal pairs of the second test, by symmetry. -/
private theorem highMass_internal (hA : AuxBounds auxF) (hn : 2 ≤ n) (hp : posSpeeds A) :
    kernelSum n (rowSlower auxF) A A ≤ 1.001*(fracN n A^2 - fracN n A/n) := by
  have hn' : 0 < n := by linarith
  rw [kernelSum_kernelKPlus highMass_aux_pairing hn]
  refine highMass_sum_diag hn' (kernelKPlus_diag highMass_aux_pairing hn) fun v hv w hw => ?_
  obtain ⟨hx, hy⟩ := pairing_xy_pos hn' (hp v hv) (hp w hw)
  exact hA.kernel_all hx hy

/-! ### The classes of speeds -/

private def highSpeeds (n : ℝ) (V : Finset ℕ) (G : ℕ) : Finset ℕ :=
  (highQuotients n V G).image (G * ·)

private def lowSpeeds (n : ℝ) (V : Finset ℕ) (G : ℕ) : Finset ℕ :=
  (lowQuotients n V G).image (G * ·)

private theorem mem_highSpeeds (hG : 0 < G) {v : ℕ} :
    v ∈ highSpeeds n V G ↔ (v ∈ V ∧ G ∣ v) ∧ 4*G*n/3 < v := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  simp only [highSpeeds, highQuotients, mem_image, mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    refine ⟨⟨regularQuotients_mem hu, dvd_mul_right _ _⟩, ?_⟩
    push_cast
    nlinarith [mul_lt_mul_of_pos_left h hG']
  · rintro ⟨⟨hv, u, rfl⟩, h⟩
    refine ⟨u, ⟨mem_image.mpr ⟨G*u, mem_filter.mpr ⟨hv, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left u hG⟩, ?_⟩, rfl⟩
    push_cast at h
    exact lt_of_mul_lt_mul_left (by linarith) hG'.le

private theorem mem_lowSpeeds (hG : 0 < G) {v : ℕ} :
    v ∈ lowSpeeds n V G ↔ (v ∈ V ∧ G ∣ v) ∧ (v:ℝ) ≤ 4*G*n/3 := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  simp only [lowSpeeds, lowQuotients, mem_image, mem_filter]
  constructor
  · rintro ⟨u, ⟨hu, h⟩, rfl⟩
    refine ⟨⟨regularQuotients_mem hu, dvd_mul_right _ _⟩, ?_⟩
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hG'.le]
  · rintro ⟨⟨hv, u, rfl⟩, h⟩
    refine ⟨u, ⟨mem_image.mpr ⟨G*u, mem_filter.mpr ⟨hv, dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left u hG⟩, ?_⟩, rfl⟩
    push_cast at h
    exact le_of_mul_le_mul_left (by linarith) hG'

private theorem highSpeeds_mass (n : ℝ) (V : Finset ℕ) (hG : 0 < G) :
    fracN n (highSpeeds n V G) = highMass n V G := highMass_fracN_image n hG _

private theorem lowSpeeds_mass (n : ℝ) (V : Finset ℕ) (hG : 0 < G) :
    fracN n (lowSpeeds n V G) = lowMass n V G := highMass_fracN_image n hG _

theorem Almost.highMass_nonneg (H : Almost n V) (G : ℕ) :
    0 ≤ highMass n V G ∧ 0 ≤ lowMass n V G ∧ 0 ≤ excMass n V G :=
  ⟨highMass_fracN_nonneg H.nz _, highMass_fracN_nonneg H.nz _, highMass_fracN_nonneg H.nz _⟩

/-! ### (21) -/

/-- The low part of (5): scale the weights down to the mass 0.72 of (20a). -/
private theorem Almost.low_internal (H : Almost n V) (hA : AuxBounds auxF)
    (hL : LatticeBounds F auxF) (h : 0.72 ≤ lowMass n V G) :
    kernelSum n (kernelKPlus auxF) (lowQuotients n V G) (lowQuotients n V G) ≤
      0.403 + 1.001*(lowMass n V G^2 - 0.72^2) := by
  set L := lowQuotients n V G with hLdef
  set l := lowMass n V G with hl
  have hl0 : 0 < l := by linarith
  have hpos (u) (hu : u ∈ L) : 0 < u := (H.quotient_pos (mem_filter.mp hu).1).1
  have ht0 : 0 ≤ 0.72/l := by positivity
  have ht1 : 0.72/l ≤ 1 := (div_le_one hl0).mpr h
  have hle : kernelSum n (kernelKPlus auxF) L L ≤ 1.001*l*l :=
    highMass_sum_le H.nz fun v hv w hw => by
      obtain ⟨hx, hy⟩ := pairing_xy_pos H.nz (hpos v hv) (hpos w hw)
      exact hA.kernel_all hx hy
  have hs := hL.low V.card n L (fun _ => 0.72/l) H.card_scale.1 H.card_scale.2
    (fun u hu => ⟨hpos u hu, (mem_filter.mp hu).2, ht0, ht1⟩) (by
      rw [sum_const, nsmul_eq_mul, mul_div_right_comm]
      change l*(0.72/l) = 0.72
      field_simp)
  have hs' : (0.72/l)^2*kernelSum n (kernelKPlus auxF) L L ≤ 0.403 := by
    refine le_trans (le_of_eq ?_) hs
    simp only [kernelSum, ← mul_sum]
    ring
  have ht2 : 0 ≤ 1 - (0.72/l)^2 := by nlinarith
  have hr := mul_le_mul_of_nonneg_left hle ht2
  have he : (0.72/l)^2*(1.001*l*l) = 1.001*0.72^2 := by field_simp
  nlinarith

/-- (21): the low mass is below 0.72. -/
theorem Almost.highMass_low_lt (H : Almost n V) (HG : Core n V G) (hA : AuxBounds auxF)
    (hL : LatticeBounds F auxF) : lowMass n V G < 0.72 := by
  by_contra! h
  set Q := lowSpeeds n V G with hQ
  have hQV : Q ⊆ V := fun v hv => ((mem_lowSpeeds HG.pos).mp hv).1.1
  have hb {A W : Finset ℕ} (hA' : A ⊆ V) (hW : W ⊆ V) :
      kernelSum n (kernelKPlus auxF) A W ≤ 1.001*fracN n A*fracN n W :=
    highMass_sum_le H.nz fun v hv w hw => by
      obtain ⟨hx, hy⟩ := pairing_xy_pos H.nz (H.pos v (hA' hv)) (H.pos w (hW hw))
      exact hA.kernel_all hx hy
  have hd : Disjoint Q (V \ Q) := disjoint_sdiff
  have hu : Q ∪ V \ Q = V := union_sdiff_of_subset hQV
  have hm := highMass_fracN_union n hd
  have hs := kernelSum_union n (kernelKPlus auxF) hd
  have hm' : fracN n Q = lowMass n V G := lowSpeeds_mass n V HG.pos
  rw [hu, H.mass, hm'] at hm
  rw [hu] at hs
  have hR : V \ Q ⊆ V := sdiff_subset
  have h₁ := hb hQV hR
  have h₂ := hb hR hQV
  have h₃ := hb hR hR
  have h₄ : kernelSum n (kernelKPlus auxF) Q Q ≤ _ :=
    (highMass_sum_image n _ HG.pos _ _).trans_le (H.low_internal hA hL h)
  have h₅ := H.aux_symmetric
  change 1 - pairingAllowance ≤ kernelSum n (kernelKPlus auxF) V V at h₅
  rw [pairingAllowance] at h₅
  rw [hm'] at h₁ h₂
  have hr : fracN n (V \ Q) = 1.055 - lowMass n V G := by linarith
  rw [hr] at h₁ h₂ h₃
  nlinarith

/-- The high mass exceeds 0.2. -/
theorem Almost.highMass_gt (H : Almost n V) (HG : Core n V G) (hA : AuxBounds auxF)
    (hL : LatticeBounds F auxF) : 0.2 < highMass n V G := by
  have hz : excMass n V G < 0.126 := HG.small
  linarith [H.highMass_low_lt HG hA hL, H.high_low G]

/-! ### (22) -/

/-- The second line of (20b) for the rows of the second test. -/
private theorem Almost.high_low_pairs (H : Almost n V) (HG : Core n V G)
    (hL : LatticeBounds F auxF) :
    kernelSum n (rowSlower auxF) (highSpeeds n V G) (lowSpeeds n V G) ≤
      0.58*highMass n V G*lowMass n V G + 0.0075 + 0.05/n := by
  rw [highSpeeds, lowSpeeds, highMass_sum_image n _ HG.pos]
  set U := highQuotients n V G with hU
  set L := lowQuotients n V G with hLdef
  have hs := hL.auxMixed V.card n U L H.card_scale.1 H.card_scale.2
    (fun u hu => (mem_filter.mp hu).2)
    (fun w hw => ⟨(H.quotient_pos (mem_filter.mp hw).1).1, (mem_filter.mp hw).2⟩)
  have hk : kernelSum n (rowSlower auxF) U L ≤
      kernelSum n (fun x y => 0.58 + max 0 (pairingR auxF 1 1 x y - 0.58)) U L := by
    refine kernelSum_mono fun u hu w hw => ?_
    have h : (w:ℝ) ≤ u := (mem_filter.mp hw).2.trans (mem_filter.mp hu).2.le
    rw [rowSlower, ite_eq_left (highMass_slower H.nz (by exact_mod_cast h))]
    linarith [le_max_right 0 (pairingR auxF 1 1 (pairingX n u w) (pairingY n u w) - 0.58)]
  rw [kernelSum_add n (fun _ _ => 0.58) fun x y => max 0 (pairingR auxF 1 1 x y - 0.58)] at hk
  have hc : kernelSum n (fun _ _ => 0.58) U L ≤ 0.58*fracN n U*fracN n L :=
    highMass_sum_le H.nz fun _ _ _ _ => le_rfl
  change _ ≤ 0.58*fracN n U*fracN n L + 0.0075 + 0.05/n
  have hs' : kernelSum n (fun x y => max 0 (pairingR auxF 1 1 x y - 0.58)) U L ≤
      0.0075 + 0.05/n := hs
  linarith

/-- The diagonal saving absorbs the error 0.05/N of (20b). -/
private theorem highMass_diag {h : ℝ} (hn : 0 < n) (hh : 0.2 < h) : 0.05/n ≤ 1.001*(h/n) := by
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith) hn.le

/-- The second bound of (22), from the second test of (4) on the regular high rows. -/
theorem Almost.high_mass_second (H : Almost n V) (HG : Core n V G) (hA : AuxBounds auxF)
    (hL : LatticeBounds F auxF) :
    0.421*highMass n V G*lowMass n V G - 0.0075 ≤
      0.000005 + (highMass n V G*(0.056055 + 0.379*excMass n V G) + coreCost n V G) := by
  set P := highSpeeds n V G with hP
  set Q := lowSpeeds n V G with hQ
  have hmP (v) : v ∈ P ↔ _ := mem_highSpeeds HG.pos
  have hmQ (v) : v ∈ Q ↔ _ := mem_lowSpeeds HG.pos
  have hPV : P ⊆ V := fun v hv => ((hmP v).mp hv).1.1
  have hd₁ : Disjoint Q (exc G V) := disjoint_left.mpr fun v hv hv' =>
    (mem_filter.mp hv').2 ((hmQ v).mp hv).1.2
  have hd₂ : Disjoint P (Q ∪ exc G V) := disjoint_left.mpr fun v hv hv' => by
    have h := (hmP v).mp hv
    rcases mem_union.mp hv' with h'|h'
    · exact absurd ((hmQ v).mp h').2 (not_le.mpr h.2)
    · exact (mem_filter.mp h').2 h.1.2
  have hu : P ∪ (Q ∪ exc G V) = V := by
    ext v
    rw [mem_union, mem_union, hmP, hmQ, exc, mem_filter]
    have := lt_or_ge (4*G*n/3) (v:ℝ)
    tauto
  have ht := (H.highMass_aux_slower hPV).1
  have hs := kernelSum_union_right n (rowSlower auxF) P hd₂
  rw [hu, kernelSum_union_right n _ P hd₁] at hs
  have h₁ := highMass_internal (n := n) hA (by linarith [H.large]) (fun v hv => H.pos v (hPV hv))
  have h₂ := H.high_low_pairs HG hL
  have h₃ : kernelSum n (rowSlower auxF) P (exc G V) ≤ 1.38*fracN n P*fracN n (exc G V) :=
    highMass_sum_le H.nz fun v hv w hw => by
      obtain ⟨hx, hy⟩ := pairing_xy_pos H.nz (H.pos v (hPV hv))
        (H.pos w (mem_filter.mp hw).1)
      exact hA.slower_all hx hy
  have hc : charge n V P ≤ coreCost n V G :=
    (charge_mono n V fun v hv => mem_filter.mpr ((hmP v).mp hv).1).trans HG.cost
  have hm : fracN n P = highMass n V G := highSpeeds_mass n V HG.pos
  have hD := highMass_diag H.nz (H.highMass_gt HG hA hL)
  change kernelSum n (rowSlower auxF) P Q ≤ _ at h₂
  rw [hs, hm] at ht
  rw [hm] at h₁ h₃
  change _ ≤ 1.38*highMass n V G*excMass n V G at h₃
  have he : highMass n V G = 1.055 - excMass n V G - lowMass n V G := by
    linarith [H.high_low G]
  have he' := congrArg (highMass n V G * ·) he
  nlinarith

/-- The first bound of (22), from the second test of (4) on all rows above 4GN/3. -/
theorem Almost.high_mass_first (H : Almost n V) (HG : Core n V G) (hA : AuxBounds auxF)
    (hL : LatticeBounds F auxF) :
    0.421*highMass n V G*lowMass n V G - 0.0075 ≤
      0.000005 + (0.056055*(highMass n V G + excMass n V G) + 0.055) := by
  set P := highSpeeds n V G with hP
  set Q := lowSpeeds n V G with hQ
  set E₁ := (exc G V).filter fun v : ℕ => 4*G*n/3 < (v:ℝ) with hE₁
  set E₂ := (exc G V).filter fun v : ℕ => ¬ 4*G*n/3 < (v:ℝ) with hE₂
  have hmP (v) : v ∈ P ↔ _ := mem_highSpeeds HG.pos
  have hmQ (v) : v ∈ Q ↔ _ := mem_lowSpeeds HG.pos
  have hm₁ (v : ℕ) : v ∈ E₁ ↔ (v ∈ V ∧ ¬ G ∣ v) ∧ 4*G*n/3 < (v:ℝ) := by
    rw [hE₁, mem_filter, exc, mem_filter]
  have hm₂ (v : ℕ) : v ∈ E₂ ↔ (v ∈ V ∧ ¬ G ∣ v) ∧ (v:ℝ) ≤ 4*G*n/3 := by
    rw [hE₂, mem_filter, exc, mem_filter, not_lt]
  have hdP : Disjoint P E₁ := disjoint_left.mpr fun v hv hv' =>
    ((hm₁ v).mp hv').1.2 ((hmP v).mp hv).1.2
  have hdQ : Disjoint Q E₂ := disjoint_left.mpr fun v hv hv' =>
    ((hm₂ v).mp hv').1.2 ((hmQ v).mp hv).1.2
  have hhi (v) (hv : v ∈ P ∪ E₁) : v ∈ V ∧ 4*G*n/3 < (v:ℝ) := by
    rcases mem_union.mp hv with h|h
    · exact ⟨((hmP v).mp h).1.1, ((hmP v).mp h).2⟩
    · exact ⟨((hm₁ v).mp h).1.1, ((hm₁ v).mp h).2⟩
  have hlo (v) (hv : v ∈ Q ∪ E₂) : v ∈ V ∧ (v:ℝ) ≤ 4*G*n/3 := by
    rcases mem_union.mp hv with h|h
    · exact ⟨((hmQ v).mp h).1.1, ((hmQ v).mp h).2⟩
    · exact ⟨((hm₂ v).mp h).1.1, ((hm₂ v).mp h).2⟩
  have hd : Disjoint (P ∪ E₁) (Q ∪ E₂) := disjoint_left.mpr fun v hv hv' =>
    absurd (hlo v hv').2 (not_le.mpr (hhi v hv).2)
  have hu : (P ∪ E₁) ∪ (Q ∪ E₂) = V := by
    ext v
    rw [mem_union, mem_union, mem_union, hmP, hmQ, hm₁, hm₂]
    have := lt_or_ge (4*G*n/3) (v:ℝ)
    tauto
  have hSV : P ∪ E₁ ⊆ V := fun v hv => (hhi v hv).1
  have ht := (H.highMass_aux_slower hSV).2
  have hs := kernelSum_union_right n (rowSlower auxF) (P ∪ E₁) hd
  rw [hu, kernelSum_union_left n _ hdP (Q ∪ E₂), kernelSum_union_right n _ P hdQ] at hs
  have hb {A W : Finset ℕ} (hA' : A ⊆ P ∪ E₁) (hW : W ⊆ Q ∪ E₂) :
      kernelSum n (rowSlower auxF) A W ≤ 1.001*fracN n A*fracN n W :=
    highMass_sum_le H.nz fun v hv w hw => by
      obtain ⟨hv, hv'⟩ := hhi v (hA' hv)
      obtain ⟨hw, hw'⟩ := hlo w (hW hw)
      exact hA.slower_le (pairing_xy_pos H.nz (H.pos v hv) (H.pos w hw)).1
        (highMass_slower H.nz (by exact_mod_cast hw'.trans hv'.le))
  have h₁ := highMass_internal (n := n) hA (by linarith [H.large]) (fun v hv => H.pos v (hSV hv))
  have h₂ := H.high_low_pairs HG hL
  have h₃ := hb (A := P) (W := E₂) subset_union_left subset_union_right
  have h₄ := hb (A := E₁) (W := Q ∪ E₂) subset_union_right subset_rfl
  have hm : fracN n P = highMass n V G := highSpeeds_mass n V HG.pos
  have hm' : fracN n Q = lowMass n V G := lowSpeeds_mass n V HG.pos
  have hz : fracN n E₁ + fracN n E₂ = excMass n V G := by
    unfold fracN excMass
    rw [← add_div, ← Nat.cast_add, hE₁, hE₂, card_filter_add_card_filter_not, fracN]
  have hgt := H.highMass_gt HG hA hL
  have he₁ : 0 ≤ fracN n E₁ := highMass_fracN_nonneg H.nz _
  have he₂ : 0 ≤ fracN n E₂ := highMass_fracN_nonneg H.nz _
  change kernelSum n (rowSlower auxF) P Q ≤ _ at h₂
  rw [hs, highMass_fracN_union n hdP, hm] at ht
  rw [highMass_fracN_union n hdP, hm] at h₁
  rw [hm] at h₃
  rw [highMass_fracN_union n hdQ, hm'] at h₄
  have hD := highMass_diag H.nz (show 0.2 < highMass n V G + fracN n E₁ by linarith)
  have he : fracN n E₂ = 1.055 - highMass n V G - lowMass n V G - fracN n E₁ := by
    linarith [H.high_low G]
  rw [he] at h₃ h₄
  nlinarith

/-! ### The cutoffs -/

/-- The scalar argument: both bounds of (22) fail for h in [μ - z - 0.72, 1/2]. -/
private theorem highMass_scalar {h l z J : ℝ} (hs : h + l = 1.055 - z) (hl : l < 0.72)
    (hz0 : 0 ≤ z) (hJ : 0 ≤ J)
    (h₁ : 0.421*h*l - 0.0075 ≤ 0.000005 + (0.056055*(h+z) + 0.055))
    (h₂ : 0.421*h*l - 0.0075 ≤
      0.000005 + (h*(0.056055 + 0.379*z) + (0.110001 - J - 0.874*z))) : 0.5 < h := by
  by_contra! hh
  obtain rfl : l = 1.055 - z - h := by linarith
  have hp := mul_nonneg (show 0 ≤ h - (0.335 - z) by linarith) (sub_nonneg.mpr hh)
  rcases le_total z 0.0664 with hc|hc
  · nlinarith
  · rcases le_total (0.036565 - 0.379*z) 0 with hk|hk
    · nlinarith [mul_nonneg (neg_nonneg.mpr hk) (sub_nonneg.mpr hh)]
    · nlinarith [mul_nonneg hk (show 0 ≤ h - (0.335 - z) by linarith), sq_nonneg z,
        mul_nonneg (sub_nonneg.mpr hc) hz0]

/-- The cutoffs h > 1/2 and ℓ < 0.46. -/
theorem Almost.high_cutoffs (H : Almost n V) (HG : Core n V G) (hA : AuxBounds auxF)
    (hL : LatticeBounds F auxF) : 0.5 < highMass n V G ∧ lowMass n V G < 0.46 := by
  have h₁ := H.high_mass_first HG hA hL
  have hs := H.high_low G
  obtain ⟨_, hl, hz⟩ := H.highMass_nonneg G
  have h := highMass_scalar hs (H.highMass_low_lt HG hA hL) hz H.J_bounds.1 h₁
    (H.high_mass_second HG hA hL)
  refine ⟨h, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr h.le) hl]

/-- The first bound of (22), solved for z as in Section 8. -/
theorem Almost.exc_lower (H : Almost n V) (HG : Core n V G) (hA : AuxBounds auxF)
    (hL : LatticeBounds F auxF) (hl : 0 < lowMass n V G) :
    1.055 - lowMass n V G - (0.056055*(1.055 - lowMass n V G) + 0.055 + 0.0075 + 0.000005)/
      (0.421*lowMass n V G) ≤ excMass n V G := by
  have h₁ := H.high_mass_first HG hA hL
  have hs := H.high_low G
  have h : highMass n V G ≤ (0.056055*(1.055 - lowMass n V G) + 0.055 + 0.0075 + 0.000005)/
      (0.421*lowMass n V G) := by
    rw [le_div_iff₀ (by positivity)]
    rw [show highMass n V G + excMass n V G = 1.055 - lowMass n V G by linarith] at h₁
    linarith
  linarith

end LonelyRunner.Gain55
