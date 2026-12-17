module

public import Gain55.LatticeMixedDefs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

/-!
The transport of §10 for mixed pairs. In each 6 by 6 block of positive integers the 24 points with
gcd(i,j,6) = 1 receive three squares each, and every square is used at most twice. A square of side
1/N assigned to a point lies within 1.5/N of it in both coordinates. The sum over coprime pairs,
divided by N², is therefore at most 2/3 of the integral of any function which dominates each summand
within that distance. Giving a square to two points replaces the half squares of the paper.
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55

/-! ### The assignment in a block -/

/-- The array *transport* of grids.cpp in row-major order, with zeros at the 12 excluded points.
The entry 10i+j stands for the square (i,j), 1 ≤ i,j ≤ 6. -/
def mixAssign : List ℕ :=
  [22, 11, 12, 22, 23, 21, 12, 23, 13, 25, 13, 24, 14, 24, 15, 26, 16, 16,
   32, 21, 11, 0, 0, 0, 34, 32, 34, 0, 0, 0, 15, 36, 14, 0, 0, 0,
   42, 31, 41, 33, 33, 43, 0, 0, 0, 45, 44, 35, 44, 25, 26, 0, 0, 0,
   31, 41, 51, 0, 0, 0, 42, 52, 54, 0, 0, 0, 54, 36, 35, 0, 0, 0,
   52, 62, 61, 53, 63, 63, 53, 43, 64, 65, 65, 64, 66, 66, 55, 45, 46, 46,
   61, 62, 51, 0, 0, 0, 0, 0, 0, 0, 0, 0, 55, 56, 56, 0, 0, 0]

/-- The square number s < 3 of the point (i+1,j+1) of a block, with coordinates from 0 to 5. -/
def mixTarget (i j s : ℕ) : ℕ × ℕ :=
  (mixAssign.getD (3*(6*i+j)+s) 0/10 - 1, mixAssign.getD (3*(6*i+j)+s) 0 % 10 - 1)

/-- The square number s of (i+1,j+1) is in the block, at distance at most one. -/
def MixNear (i j s : ℕ) : Prop :=
  (mixTarget i j s).1 < 6 ∧ (mixTarget i j s).2 < 6 ∧
    (mixTarget i j s).1 ≤ i+1 ∧ i ≤ (mixTarget i j s).1+1 ∧
    (mixTarget i j s).2 ≤ j+1 ∧ j ≤ (mixTarget i j s).2+1

instance (i j s : ℕ) : Decidable (MixNear i j s) := by unfold MixNear; infer_instance

/-- Each recipient is next to its three squares, within the block. -/
theorem mixTarget_near : ∀ i < 6, ∀ j < 6, ∀ s < 3, ((i+1).gcd (j+1)).gcd 6 = 1 →
    MixNear i j s := by decide +kernel

/-- Every square of a block is used exactly twice. -/
theorem mixTarget_count : ∀ k < 6, ∀ l < 6,
    ((range 6 ×ˢ range 6 ×ˢ range 3).filter fun t =>
      ((t.1+1).gcd (t.2.1+1)).gcd 6 = 1 ∧ mixTarget t.1 t.2.1 t.2.2 = (k,l)).card = 2 := by
  decide +kernel

/-! ### The assignment on the positive integers -/

/-- The square number s of the positive integer point p, again with coordinates from 0. -/
def mixMap (t : (ℕ × ℕ) × ℕ) : ℕ × ℕ :=
  (6*((t.1.1-1)/6) + (mixTarget ((t.1.1-1)%6) ((t.1.2-1)%6) t.2).1,
    6*((t.1.2-1)/6) + (mixTarget ((t.1.1-1)%6) ((t.1.2-1)%6) t.2).2)

/-- The residues of a pair of coprime positive integers have no common factor with 6. -/
private theorem residue_coprime {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : x.Coprime y) :
    (((x-1)%6+1).gcd ((y-1)%6+1)).gcd 6 = 1 := by
  set d := (((x-1)%6+1).gcd ((y-1)%6+1)).gcd 6 with hd
  have h6 : d ∣ 6 := Nat.gcd_dvd_right _ _
  have h' : d ∣ ((x-1)%6+1).gcd ((y-1)%6+1) := Nat.gcd_dvd_left _ _
  have key {z : ℕ} (hz : 0 < z) (hd : d ∣ (z-1)%6+1) : d ∣ z := by
    have e : z = 6*((z-1)/6) + ((z-1)%6+1) := by omega
    rw [e]
    exact dvd_add (h6.mul_right _) hd
  exact Nat.dvd_one.mp (h ▸ Nat.dvd_gcd (key hx (h'.trans (Nat.gcd_dvd_left _ _)))
    (key hy (h'.trans (Nat.gcd_dvd_right _ _))))

private theorem mixMap_near {p : ℕ × ℕ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) (h : p.1.Coprime p.2) {s : ℕ}
    (hs : s < 3) : (mixMap (p,s)).1 ≤ p.1 ∧ p.1 ≤ (mixMap (p,s)).1+2 ∧
      (mixMap (p,s)).2 ≤ p.2 ∧ p.2 ≤ (mixMap (p,s)).2+2 := by
  have := mixTarget_near _ (Nat.mod_lt (p.1-1) (by norm_num)) _
    (Nat.mod_lt (p.2-1) (by norm_num)) s hs (residue_coprime h₁ h₂ h)
  unfold MixNear at this
  unfold mixMap
  dsimp only
  omega

private theorem mixMap_fiber {P : Finset (ℕ × ℕ)} (hP : ∀ p ∈ P, 0 < p.1 ∧ 0 < p.2 ∧
    p.1.Coprime p.2) (t : ℕ × ℕ) : ((P ×ˢ range 3).filter fun q => mixMap q = t).card ≤ 2 := by
  rw [← mixTarget_count (t.1%6) (Nat.mod_lt _ (by norm_num)) (t.2%6) (Nat.mod_lt _ (by norm_num))]
  refine card_le_card_of_injOn (fun q => ((q.1.1-1)%6, (q.1.2-1)%6, q.2)) ?_ ?_
  · rintro ⟨p,s⟩ hq
    obtain ⟨hq,he⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨hp,hs⟩ := mem_product.mp hq
    obtain ⟨h₁,h₂,h₃⟩ := hP p hp
    have hc := residue_coprime h₁ h₂ h₃
    have hn := mixTarget_near _ (Nat.mod_lt (p.1-1) (by norm_num)) _
      (Nat.mod_lt (p.2-1) (by norm_num)) s (mem_range.mp hs) hc
    unfold MixNear at hn
    refine mem_coe.mpr (mem_filter.mpr ⟨?_, hc, ?_⟩)
    · simp only [mem_product, mem_range] at hs ⊢
      exact ⟨Nat.mod_lt _ (by norm_num), Nat.mod_lt _ (by norm_num), hs⟩
    · rw [← he]
      unfold mixMap
      ext <;> simp only <;> omega
  · rintro ⟨p,s⟩ hq ⟨p',s'⟩ hq' he
    obtain ⟨hq,e⟩ := mem_filter.mp (mem_coe.mp hq)
    obtain ⟨hq',e'⟩ := mem_filter.mp (mem_coe.mp hq')
    obtain ⟨hp,hs⟩ := mem_product.mp hq
    obtain ⟨hp',hs'⟩ := mem_product.mp hq'
    obtain ⟨h₁,h₂,h₃⟩ := hP p hp
    obtain ⟨h₁',h₂',h₃'⟩ := hP p' hp'
    simp only [Prod.mk.injEq] at he
    obtain ⟨r₁,r₂,rfl⟩ := he
    have hn := mixTarget_near _ (Nat.mod_lt (p.1-1) (by norm_num)) _
      (Nat.mod_lt (p.2-1) (by norm_num)) s (mem_range.mp hs) (residue_coprime h₁ h₂ h₃)
    unfold MixNear at hn
    rw [← e'] at e
    unfold mixMap at e
    simp only [Prod.mk.injEq] at e
    rw [← r₁, ← r₂] at e
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> dsimp only <;> omega

/-! ### Integration -/

/-- The half open square of side 1/N centered at ((t₁+1)/N,(t₂+1)/N). -/
def mixSq (N : ℝ) (t : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Set.Ico ((t.1+1/2)/N) ((t.1+3/2)/N) ×ˢ Set.Ico ((t.2+1/2)/N) ((t.2+3/2)/N)

private theorem mixSq_volume {N : ℝ} (hN : 0 < N) (t : ℕ × ℕ) :
    volume.real (mixSq N t) = 1/N^2 := by
  have e (c : ℝ) : volume.real (Set.Ico ((c+1/2)/N) ((c+3/2)/N)) = 1/N := by
    rw [measureReal_def, Real.volume_Ico, ENNReal.toReal_ofReal]
    · field_simp; ring
    · rw [← sub_div]; exact div_nonneg (by linarith) hN.le
  rw [mixSq, Measure.volume_eq_prod, measureReal_prod_prod, e, e]
  field_simp

private theorem Ico_unique {N z : ℝ} (hN : 0 < N) {k l : ℕ}
    (hk : z ∈ Set.Ico ((k+1/2)/N) ((k+3/2)/N)) (hl : z ∈ Set.Ico ((l+1/2)/N) ((l+3/2)/N)) :
    k = l := by
  have h₁ := (div_lt_div_iff_of_pos_right hN).mp (hk.1.trans_lt hl.2)
  have h₂ := (div_lt_div_iff_of_pos_right hN).mp (hl.1.trans_lt hk.2)
  have h₁' : (k:ℝ) < l+1 := by linarith
  have h₂' : (l:ℝ) < k+1 := by linarith
  have : k < l+1 := by exact_mod_cast h₁'
  have : l < k+1 := by exact_mod_cast h₂'
  omega

/-- The transport. Here Ψ dominates φ(p) on the points of the positive quadrant which lie within
1.5/N of p/N in both coordinates. -/
theorem mixed_transport {N : ℝ} (hN : 0 < N) {P : Finset (ℕ × ℕ)} (hP : ∀ p ∈ P, 0 < p.1 ∧ 0 < p.2 ∧
    p.1.Coprime p.2) {φ : ℕ × ℕ → ℝ} {Ψ : ℝ × ℝ → ℝ} (hΨ : Integrable Ψ) (hΨ0 : ∀ z, 0 ≤ Ψ z)
    (h : ∀ p ∈ P, ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 →
      z.1 ∈ Set.Ico ((p.1-3/2)/N) ((p.1+3/2)/N) → z.2 ∈ Set.Ico ((p.2-3/2)/N) ((p.2+3/2)/N) →
      φ p ≤ Ψ z) :
    (∑ p ∈ P, φ p)/N^2 ≤ 2/3*∫ z, Ψ z := by
  have hm (t : ℕ × ℕ) : MeasurableSet (mixSq N t) := measurableSet_Ico.prod measurableSet_Ico
  have h₁ : ∀ q ∈ P ×ˢ range 3, φ q.1/N^2 ≤ ∫ z in mixSq N (mixMap q), Ψ z := by
    rintro ⟨p,s⟩ hq
    obtain ⟨hp,hs⟩ := mem_product.mp hq
    obtain ⟨hp₁,hp₂,hp₃⟩ := hP p hp
    obtain ⟨n₁,n₂,n₃,n₄⟩ := mixMap_near hp₁ hp₂ hp₃ (mem_range.mp hs)
    set t := mixMap (p,s)
    have n₁' : (t.1:ℝ) ≤ p.1 := by exact_mod_cast n₁
    have n₂' : (p.1:ℝ) ≤ t.1+2 := by exact_mod_cast n₂
    have n₃' : (t.2:ℝ) ≤ p.2 := by exact_mod_cast n₃
    have n₄' : (p.2:ℝ) ≤ t.2+2 := by exact_mod_cast n₄
    have hv : volume (mixSq N t) ≠ ⊤ := by
      have := mixSq_volume hN t
      intro h'
      rw [measureReal_def, h', ENNReal.toReal_top] at this
      have h'' : 0 < 1/N^2 := by positivity
      linarith
    have := setIntegral_ge_of_const_le (f := Ψ) (c := φ p) (hm t) hv (fun z hz => ?_)
      hΨ.integrableOn
    · rw [mixSq_volume hN, smul_eq_mul, one_div_mul_eq_div] at this
      exact this
    · obtain ⟨hz₁,hz₂⟩ := hz
      refine h p hp z (lt_of_lt_of_le (by positivity) hz₁.1) (lt_of_lt_of_le (by positivity) hz₂.1)
        ⟨le_trans ?_ hz₁.1, hz₁.2.trans_le ?_⟩ ⟨le_trans ?_ hz₂.1, hz₂.2.trans_le ?_⟩ <;>
      · exact (div_le_div_iff_of_pos_right hN).mpr (by linarith)
  have hsum := sum_le_sum h₁
  rw [sum_product, sum_comp (fun t => ∫ z in mixSq N t, Ψ z) mixMap] at hsum
  have h₂ : ∑ t ∈ (P ×ˢ range 3).image mixMap,
      ((P ×ˢ range 3).filter fun q => mixMap q = t).card • ∫ z in mixSq N t, Ψ z ≤
      2*∑ t ∈ (P ×ˢ range 3).image mixMap, ∫ z in mixSq N t, Ψ z := by
    rw [mul_sum]
    refine sum_le_sum fun t _ => ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast mixMap_fiber hP t)
      (setIntegral_nonneg (hm t) fun z _ => hΨ0 z)
  have h₃ : ∑ t ∈ (P ×ˢ range 3).image mixMap, ∫ z in mixSq N t, Ψ z ≤ ∫ z, Ψ z := by
    rw [← integral_biUnion_finset _ (fun t _ => hm t) _ fun t _ => hΨ.integrableOn]
    · exact setIntegral_le_integral hΨ (Filter.Eventually.of_forall hΨ0)
    · intro t _ t' _ hne
      refine Set.disjoint_left.mpr fun z hz hz' => hne ?_
      exact Prod.ext (Ico_unique hN hz.1 hz'.1) (Ico_unique hN hz.2 hz'.2)
  have h₄ : ∑ p ∈ P, ∑ _s ∈ range 3, φ p/N^2 = 3*((∑ p ∈ P, φ p)/N^2) := by
    rw [sum_div, mul_sum]
    exact sum_congr rfl fun p _ => by rw [sum_const, card_range, nsmul_eq_mul]; norm_num
  simp only [h₄] at hsum
  linarith

end LonelyRunner.Gain55
