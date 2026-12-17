module

public import DoubleGap.ShiftCore

@[expose] public section

/-! A complete set of residues in the product of two coprime grids. -/
open MeasureTheory Set
noncomputable section
namespace LonelyRunner.DoubleGap

theorem grid_mod {k : ℕ} (hk : 0 < k) (m : ℕ) (z : ℝ) :
    ((((m:ℝ)+z)/k : ℝ) : UnitAddCircle) = (((((m%k:ℕ):ℝ)+z)/k : ℝ) : UnitAddCircle) := by
  apply sub_eq_zero.mp
  rw [← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  refine ⟨((m/k:ℕ):ℤ), ?_⟩
  rw [zsmul_eq_mul, mul_one]
  rw [Int.cast_natCast]
  have hh : ((m%k:ℕ):ℝ) + k * ((m/k:ℕ):ℝ) = m := by exact_mod_cast Nat.mod_add_div m k
  field_simp; linarith

private theorem residue_permute {k c : ℕ} (hk : 0 < k) (hc : k.Coprime c)
    (f : UnitAddCircle → ℝ) :
    ∑ j ∈ Finset.range k, f ((c*(j:ℝ)/k : ℝ) : UnitAddCircle) =
      ∑ j ∈ Finset.range k, f (((j:ℝ)/k : ℝ) : UnitAddCircle) := by
  let e (j : ℕ) := c*j%k
  have h₁ : MapsTo e (Finset.range k) (Finset.range k) :=
    fun j _ => Finset.mem_range.mpr (Nat.mod_lt _ hk)
  have h₂ : InjOn e (Finset.range k) := by
    intro j hj r hr h
    exact (Nat.ModEq.cancel_left_of_coprime hc (show c*j ≡ c*r [MOD k] from h)).eq_of_lt_of_lt
      (Finset.mem_range.mp hj) (Finset.mem_range.mp hr)
  refine Finset.sum_nbij e (fun _ h => h₁ h) h₂ (Finset.surjOn_of_injOn_of_card_le e h₁ h₂ le_rfl) ?_
  intro j _
  exact congrArg f (by simpa only [e,add_zero,Nat.cast_mul] using grid_mod hk (c*j) 0)

theorem residue_repeated {k c : ℕ} (hk : 0 < k) (hc : k.Coprime c)
    (f : UnitAddCircle → ℝ) (r : ℕ) :
    ∑ j ∈ Finset.range (r*k), f ((c*(j:ℝ)/k : ℝ) : UnitAddCircle) =
      (r:ℝ) * ∑ j ∈ Finset.range k, f (((j:ℝ)/k : ℝ) : UnitAddCircle) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul,
      ← residue_permute hk hc f]
    congr 1
    refine Finset.sum_congr rfl fun j _ => congrArg f ?_
    rw [← Nat.cast_mul, ← Nat.cast_mul]
    have hm : c*(r*k+j)%k = c*j%k := by
      rw [mul_add, ← mul_assoc, add_comm, Nat.add_mul_mod_self_right]
    have h₁ := grid_mod hk (c*(r*k+j)) 0
    have h₂ := grid_mod hk (c*j) 0
    rw [hm] at h₁
    simpa only [add_zero] using h₁.trans h₂.symm

private def crt (a b k : ℕ) (w : ℕ × ℕ) := (k*a*w.1 + b*w.2) % (b*k)

private theorem crt_inj {a b k : ℕ} (hc : b.Coprime a) (hb : b.Coprime k) :
    InjOn (crt a b k) ↑((Finset.range b) ×ˢ (Finset.range k)) := by
  rintro ⟨i,j⟩ hw ⟨l,r⟩ ht h
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hw ht
  change k*a*i+b*j ≡ k*a*l+b*r [MOD b*k] at h
  have h₁ := h.of_dvd (dvd_mul_right b k)
  unfold Nat.ModEq at h₁
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left] at h₁
  have h₂ : i = l := (Nat.ModEq.cancel_left_of_coprime (hb.mul_right hc)
    (show k*a*i ≡ k*a*l [MOD b] from h₁)).eq_of_lt_of_lt hw.1 ht.1
  subst l
  have h₃ := (h.of_dvd (dvd_mul_left k b)).add_left_cancel' (k*a*i)
  have h₄ : j = r := (Nat.ModEq.cancel_left_of_coprime hb.symm h₃).eq_of_lt_of_lt hw.2 ht.2
  simp [h₄]

def shifted (a : ℕ) (d : ℝ) (z : UnitAddCircle) := {x : UnitAddCircle | ‖a • x + z‖ ≤ d}

theorem shifted_meas (a : ℕ) (d : ℝ) (z : UnitAddCircle) : MeasurableSet (shifted a d z) :=
  (isClosed_le ((continuous_id.nsmul a).add continuous_const).norm continuous_const).measurableSet

def cell (a b k : ℕ) (d : ℝ) (j r : ℕ) (z : ℝ) :=
  (shifted a d (((r:ℝ)/k : ℝ) : UnitAddCircle)).indicator (fun _ => (1:ℝ))
    ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle)

private theorem cell_eq {b k : ℕ} (hb : 0 < b) (hk : 0 < k) (a : ℕ) (d : ℝ) (j r : ℕ) (z : ℝ) :
    cell a b k d j r z = stripe d (((((crt a b k (j,r)):ℝ)+k*a*z)/(b*k) : ℝ) : UnitAddCircle) := by
  have hp : 0 < b*k := by positivity
  have he : a • ((((j:ℝ)+z)/b : ℝ) : UnitAddCircle) + (((r:ℝ)/k : ℝ) : UnitAddCircle) =
      (((((crt a b k (j,r)):ℝ)+k*a*z)/(b*k) : ℝ) : UnitAddCircle) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, ← AddCircle.coe_add]
    have ht := grid_mod hp (k*a*j+b*r) (k*a*z)
    dsimp only [crt]
    rw [← Nat.cast_mul b k, ← ht]
    congr 1
    push_cast
    field_simp; ring
  classical
  simp [cell, stripe, shifted, badArc, Set.indicator, he]

theorem cell_count {a b k : ℕ} (hb : 0 < b) (hk : 0 < k) (hc : b.Coprime a) (hbk : b.Coprime k)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1/2) (z : ℝ) :
    ∑ j ∈ Finset.range b, ∑ r ∈ Finset.range k, cell a b k d j r z =
      floorFn (b*k*d - k*a*z) + floorFn (b*k*d + k*a*z) + 1 := by
  have h₁ : MapsTo (crt a b k) ↑((Finset.range b) ×ˢ (Finset.range k)) (Finset.range (b*k)) :=
    fun w _ => Finset.mem_range.mpr (Nat.mod_lt _ (by positivity))
  have h₂ := crt_inj hc hbk
  have h₃ := Finset.surjOn_of_injOn_of_card_le _ h₁ h₂ (by simp)
  rw [← Finset.sum_product']
  have hg := grid_count (b := b*k) (by positivity) hd hd' (k*a*z)
  unfold floorFn
  push_cast at hg
  rw [← hg]
  apply Finset.sum_nbij (crt a b k) (fun _ h => h₁ h) h₂ h₃
  rintro ⟨j,r⟩ _
  exact cell_eq hb hk a d j r z

end LonelyRunner.DoubleGap
