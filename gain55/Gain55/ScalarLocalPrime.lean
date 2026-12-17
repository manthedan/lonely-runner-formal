module

public import Gain55.EulerProductCover
public import Gain55.ScalarLocalSound

@[expose] public section

/-!
From the data of a block to a bound on Ω_p(s) at each of its primes. The cap, G_{p1}, B_p and
log V_p are at most the integers of ScalarLocalSpec, which depend only on the first prime of the
block and on an upper bound for the logarithm of the last one.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55.ScalarLocal

/-- What a block of the table must satisfy. -/
structure BlockOK (b : Block) : Prop where
  P_eq : b.P = b.p*1000000000
  p_ge : 53 ≤ b.p
  mem : ∀ q ∈ b.ps, b.p ≤ q ∧ q ≤ b.q
  card : b.ps.length ≤ b.n
  log_q : Real.log b.q ≤ b.lg/1000000000
  end₁ : (0.1136+1/b.p)-0.055 ≤ (b.e1:ℝ)/1000000000
  end₂ : (0.1136+1/b.p)-2*0.055+b.p/(4*((b.p:ℝ)-1))*(0.1136+1/b.p) ≤ (b.e2:ℝ)/1000000000
  exp₀ : Real.exp (b.i0/16)*1000000000 ≤ b.f0
  exps : ∀ t ∈ b.pre, Real.exp (t.1/16)*1000000000 ≤ t.2
  tilts : Tilts b.J b.i0 b.pre
  J_gt : 65 < b.J
  J_lt : b.J < 128

/-- The packed table X bounds 10⁹ exp(i/16) for i < 128. -/
def ExpOK (X : ℕ) : Prop := ∀ i : ℕ, i < 128 → Real.exp (i/16)*1000000000 ≤ digitE X i

private theorem le_div_add_one' (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (a:ℝ)/b ≤ ((a/b+1 : ℕ):ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb), mul_comm]
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem sub_le_cast_sub' (a b : ℕ) : (a:ℝ) - b ≤ ((a-b : ℕ):ℝ) := by
  have : a ≤ a-b+b := by omega
  have : (a:ℝ) ≤ ((a-b : ℕ):ℝ) + b := by exact_mod_cast this
  linarith

section row
variable {r : BoxRow} {X g p : ℕ} {b : Block}

/-- The parameters of the row r for the checker. -/
def rowPar (X g : ℕ) (r : BoxRow) : Par := parN X g r.T r.jHi r.logY r.Ps

theorem cap_le_capB (hb : BlockOK b) (hbp : b.p ≤ p) :
    r.cap p ≤ capB (rowPar X g r) b/1000000000 := by
  have h53 := hb.p_ge
  unfold BoxRow.cap stripCap
  rw [ite_eq_right (by omega)]
  refine (largeCap_anti h53 hbp _).trans ?_
  unfold largeCap capB rowPar parN
  rw [largeEnd_far h53, Nat.cast_min, ← min_div_div_right (by norm_num)]
  have h₁ := hb.end₁
  have h₂ := hb.end₂
  refine min_le_min ?_ ?_ <;> push_cast <;> linarith

theorem rpow_cap_le (hr : r ∈ boxRows) (hb : BlockOK b) (hX : ExpOK X)
    (hg : r.params.gam ≤ g/1000000000) (hp : p.Prime) (hbp : b.p ≤ p) (hpq : p ≤ b.q)
    (hi : idxB (rowPar X g r) b ≤ 127) :
    (p:ℝ)^(r.params.gam*r.cap p) ≤ rootB (rowPar X g r) b/1000000000 := by
  have hV := BoxRow.valid hr
  have hc0 := hV.cap_nonneg p hp
  have hc := cap_le_capB (r := r) (X := X) (g := g) hb hbp
  have hg0 : 0 ≤ r.params.gam := (EulerProduct.gam_pos hV).le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hl0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hl : Real.log p ≤ b.lg/1000000000 :=
    (Real.log_le_log hp0 (by exact_mod_cast hpq)).trans hb.log_q
  have hy : Real.log p*(r.params.gam*r.cap p) ≤ powB (rowPar X g r) b/1000000000 := by
    have h := le_div_add_one' (g*capB (rowPar X g r) b*b.lg) (b := 1000000000000000000)
      (by norm_num)
    have h₁ := mul_le_mul hl (mul_le_mul hg hc hc0 (by positivity)) (mul_nonneg hg0 hc0)
      (by positivity)
    refine h₁.trans ?_
    rw [le_div_iff₀ (by norm_num)]
    refine le_trans (le_of_eq ?_) h
    push_cast
    ring
  rw [Real.rpow_def_of_pos hp0]
  refine (Real.exp_le_exp.2 hy).trans ?_
  have he := hX (idxB (rowPar X g r) b) (by omega)
  unfold rootB
  have h₁ : idxB (rowPar X g r) b*62500000 ≤ powB (rowPar X g r) b ∧
      powB (rowPar X g r) b < idxB (rowPar X g r) b*62500000 + 62500000 := by
    unfold idxB; omega
  change _ ≤ ((digitE X (idxB (rowPar X g r) b)*1000000000/_+1 : ℕ):ℝ)/_
  generalize powB (rowPar X g r) b = y at *
  generalize idxB (rowPar X g r) b = i at *
  generalize digitE X i = e at *
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h₁.1
  have hd : d < 62500000 := by omega
  rw [Nat.add_sub_cancel_left]
  have hd' : (d:ℝ) < 62500000 := by exact_mod_cast hd
  have h₂ : ((1000000000-d : ℕ):ℝ) = 1000000000-d := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h₃ := le_div_add_one' (e*1000000000) (b := 1000000000-d) (by omega)
  rw [h₂] at h₃
  have h₄ : Real.exp (d/1000000000) ≤ 1000000000/(1000000000-d) := by
    have h := Real.one_sub_le_exp_neg ((d:ℝ)/1000000000)
    rw [Real.exp_neg] at h
    have h₅ : 0 < 1-(d:ℝ)/1000000000 := by linarith
    have h₆ := (le_inv_comm₀ h₅ (Real.exp_pos _)).1 h
    refine h₆.trans (le_of_eq ?_)
    have : (1000000000:ℝ)-d ≠ 0 := by linarith
    field_simp
  have h₅ : (0:ℝ) < 1000000000-d := by linarith
  calc Real.exp (((i*62500000+d : ℕ):ℝ)/1000000000)
      = Real.exp (i/16)*Real.exp (d/1000000000) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
    _ ≤ (e/1000000000)*(1000000000/(1000000000-d)) :=
        mul_le_mul (by linarith) h₄ (Real.exp_pos _).le (by positivity)
    _ = ((e*1000000000 : ℕ):ℝ)/(1000000000-d)/1000000000 := by
        push_cast; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right h₃ (by norm_num)

theorem largeBase_le_baseB (hr : r ∈ boxRows) (hb : BlockOK b) (hX : ExpOK X)
    (hg : r.params.gam ≤ g/1000000000) (hp : p.Prime) (hbp : b.p ≤ p) (hpq : p ≤ b.q)
    (hi : idxB (rowPar X g r) b ≤ 127) (hR : rootB (rowPar X g r) b < b.P) :
    r.params.largeBase (r.cap p) p ≤ baseB (rowPar X g r) b/1000000000 := by
  have hV := BoxRow.valid hr
  have h := rpow_cap_le hr hb hX hg hp hbp hpq hi
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h1 : 1 ≤ (rootB (rowPar X g r) b:ℝ)/1000000000 :=
    (Real.one_le_rpow hp1 (mul_nonneg (EulerProduct.gam_pos hV).le
      (hV.cap_nonneg p hp))).trans h
  rw [hb.P_eq] at hR
  unfold baseB
  rw [hb.P_eq]
  generalize rootB (rowPar X g r) b = R at *
  have hR1 : 1000000000 ≤ R := by
    rw [le_div_iff₀ (by norm_num)] at h1
    exact_mod_cast (by linarith : (1000000000:ℝ) ≤ R)
  have hR' : (R:ℝ) < b.p*1000000000 := by exact_mod_cast hR
  have hbp' : (b.p:ℝ) ≤ p := by exact_mod_cast hbp
  have hd : 0 < (b.p:ℝ)-R/1000000000 := by linarith
  refine (EulerParams.largeBase_le hp h h1 (by linarith)).trans ?_
  have h₁ := le_div_add_one' ((R-1000000000)*1000000000) (b := b.p*1000000000-R) (by omega)
  have h₂ : (((R-1000000000)*1000000000 : ℕ):ℝ)/((b.p*1000000000-R : ℕ):ℝ) =
      ((R:ℝ)/1000000000-1)/(b.p-R/1000000000)*1000000000 := by
    rw [Nat.cast_sub hR.le, Nat.cast_mul, Nat.cast_sub hR1]
    push_cast
    have : (b.p:ℝ)*1000000000-R ≠ 0 := by linarith
    field_simp
  rw [h₂] at h₁
  have h₃ : (b.p:ℝ)-R/1000000000 ≤ (p:ℝ)^(r.params.level p-1)*(p-R/1000000000) := by
    have := one_le_pow₀ (n := r.params.level p-1) hp1
    have := mul_le_mul_of_nonneg_right this (show 0 ≤ (p:ℝ)-R/1000000000 by linarith)
    linarith
  have h₄ := div_le_div_of_nonneg_left (show 0 ≤ (R:ℝ)/1000000000-1 by linarith) hd h₃
  rw [Nat.cast_add (1000000000:ℕ), add_div]
  push_cast at h₁ ⊢
  linarith

/-- The bound on log V_p at the tilt i/16. -/
theorem log_factor_le_lineN (hr : r ∈ boxRows) (hb : BlockOK b) (hX : ExpOK X)
    (hg : r.params.gam ≤ g/1000000000) (hp : p.Prime) (hbp : b.p ≤ p) (hpq : p ≤ b.q)
    (hi : idxB (rowPar X g r) b ≤ 127) (hR : rootB (rowPar X g r) b < b.P) (i e : ℕ)
    (he : Real.exp (i/16)*1000000000 ≤ e) :
    Real.log (r.params.largeFactor (i/16) (r.cap p) p) ≤
      lineN b.P (baseB (rowPar X g r) b) e/1000000000 := by
  have hV := BoxRow.valid hr
  have hB := largeBase_le_baseB hr hb hX hg hp hbp hpq hi hR
  have hB1 : 1000000000 ≤ baseB (rowPar X g r) b := Nat.le_add_right _ _
  generalize baseB (rowPar X g r) b = B at *
  have hB1' : (1000000000:ℝ) ≤ B := by exact_mod_cast hB1
  have h1 : 1 ≤ r.params.largeFactor (i/16) (r.cap p) p :=
    EulerProduct.one_le_largeFactor (EulerProduct.gam_pos hV).le hp (by positivity)
      (hV.cap_nonneg p hp) (hV.cap_lt p hp)
  have he1 : (1000000000:ℝ) ≤ e := by
    have := Real.one_le_exp (show (0:ℝ) ≤ i/16 by positivity)
    linarith
  refine EulerParams.log_largeFactor_le hp (by linarith) hB (by positivity)
    (e := e/1000000000) (by linarith) ?_
  unfold lineN
  rw [hb.P_eq]
  have hbp0 : (0:ℝ) < b.p := by
    have : (53:ℝ) ≤ b.p := by exact_mod_cast hb.p_ge
    linarith
  have hbp' : (b.p:ℝ) ≤ p := by exact_mod_cast hbp
  have h₁ := le_div_add_one' (B*e-1000000000000000000) (b := b.p*1000000000)
    (by have := hb.p_ge; omega)
  have h₂ := sub_le_cast_sub' (B*e) 1000000000000000000
  generalize ((B*e-1000000000000000000)/(b.p*1000000000)+1) = x at *
  have h₃ : 0 ≤ (B:ℝ)/1000000000*(e/1000000000)-1 := by
    have := mul_le_mul hB1' he1 (by norm_num) (by positivity)
    linarith
  have h₄ : ((B:ℝ)/1000000000*(e/1000000000)-1)/p ≤ x/1000000000 := by
    refine (div_le_div_of_nonneg_left h₃ hbp0 hbp').trans ?_
    push_cast at h₁ h₂
    have h₅ := (div_le_div_of_nonneg_right h₂
      (show (0:ℝ) ≤ b.p*1000000000 by positivity)).trans h₁
    rw [div_le_iff₀ (by positivity)] at h₅ ⊢
    linarith
  have h₅ : 0 ≤ ((B:ℝ)/1000000000*(e/1000000000)-1)/p := div_nonneg h₃ (by linarith)
  refine (Real.log_le_log (by linarith) (add_le_add le_rfl h₄)).trans
    ((log_one_add_le (div_nonneg (Nat.cast_nonneg x) (by norm_num))).trans ?_)
  have h₆ : ((x*(6000000000+x) : ℕ):ℝ)/((6000000000+4*x : ℕ):ℝ) ≤
      ((x*(6000000000+x)/(6000000000+4*x)+1 : ℕ):ℝ) := le_div_add_one' _ (by positivity)
  have h₇ := div_le_div_of_nonneg_right h₆ (show (0:ℝ) ≤ 1000000000 by norm_num)
  refine le_trans (le_of_eq ?_) h₇
  push_cast
  field_simp
  ring

theorem full_le_priceB (hr : r ∈ boxRows) (hb : BlockOK b) (hg : r.params.gam ≤ g/1000000000)
    (hp : p.Prime) (hpq : p ≤ b.q) : r.params.full p 1 ≤ priceB (rowPar X g r) b/1000000000 := by
  have hV := BoxRow.valid hr
  have hg0 : 0 ≤ r.params.gam := (EulerProduct.gam_pos hV).le
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hl : Real.log p ≤ b.lg/1000000000 :=
    (Real.log_le_log hp0 (by exact_mod_cast hpq)).trans hb.log_q
  have hY : ((r.logY*6931471803/640 : ℕ):ℝ)/1000000000 ≤ Real.log r.Y := by
    have h := rows_le_log (m := 64) (by norm_num)
      (show (2:ℝ)^r.logY ≤ (r.Y:ℝ)^64 by exact_mod_cast (boxRows_valid r hr).2.2.1.1)
    refine le_trans ?_ h
    have h' := Nat.div_mul_le_self (r.logY*6931471803) 640
    generalize r.logY*6931471803/640 = y at h' ⊢
    have h' : (y:ℝ)*640 ≤ r.logY*6931471803 := by exact_mod_cast h'
    push_cast
    linarith
  change _ ≤ ((r.T*1000000000+(g*(b.lg-r.logY*6931471803/640)/1000000000+1) : ℕ):ℝ)/_
  generalize r.logY*6931471803/640 = y at *
  have h₁ := le_div_add_one' (g*(b.lg-y)) (b := 1000000000) (by norm_num)
  have h₂ := sub_le_cast_sub' b.lg y
  generalize g*(b.lg-y)/1000000000+1 = z at *
  push_cast at h₁ ⊢
  have h₃ : r.params.gam*(Real.log p-Real.log r.Y) ≤ z/1000000000 := by
    have h₄ : Real.log p-Real.log r.Y ≤ ((b.lg-y : ℕ):ℝ)/1000000000 := by linarith
    have h₅ := (mul_le_mul_of_nonneg_left h₄ hg0).trans
      (mul_le_mul_of_nonneg_right hg (by positivity))
    linarith
  unfold EulerParams.full EulerParams.base
  have hz : (0:ℝ) ≤ z/1000000000 := by positivity
  have hT : r.params.T = r.T := rfl
  have hYr : r.params.Y = r.Y := rfl
  rw [hT, hYr, add_div, mul_div_cancel_right₀ _ (by norm_num)]
  refine max_le (by linarith) ?_
  push_cast
  linarith

/-- The bound on Ω_p(s) at a prime of a block, for s between the ends of a step. -/
theorem omegaLe_blockN (hr : r ∈ boxRows) (hb : BlockOK b) (hX : ExpOK X)
    (hg : r.params.gam ≤ g/1000000000) (hp : p.Prime) (hpb : p ∈ b.ps)
    (hi : idxB (rowPar X g r) b ≤ 127) (hR : rootB (rowPar X g r) b < b.P)
    {u v x : ℝ} {S₀ S₁ K a A : ℕ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u+v = 1)
    (hx : x = u*S₀+v*S₁) (hK : K ≤ 45) (ha : a ≤ 20) :
    r.params.OmegaLe (r.cap p) (x/1000000) p
      (mix u v (blockN (rowPar X g r) S₀ K a (digitE X a) A b)
        (blockN (rowPar X g r) S₁ K a (digitE X a) A b)) := by
  obtain ⟨hbp, hpq⟩ := hb.mem p hpb
  intro q hq
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hJ₁ := hb.J_gt
  have hJ₂ := hb.J_lt
  have hf := log_factor_le_lineN hr hb hX hg hp hbp hpq hi hR
  have hcap := hq.2.trans (cap_le_capB (r := r) (X := X) (g := g) hb hbp)
  have key : ∀ (m : List (ℕ × ℕ)) (i e : ℕ), Tilts b.J i m →
      (∀ t ∈ m, Real.exp (t.1/16)*1000000000 ≤ t.2) → Real.exp (i/16)*1000000000 ≤ e →
      ∃ (j : ℕ) (k : ℝ), Real.log (r.params.largeFactor (j/16) (r.cap p) p) ≤ k ∧
        lineVal (priceB (rowPar X g r) b/1000000000) (x/1000000) k j q ≤
        mix u v
          (tailN (priceB (rowPar X g r) b) (capB (rowPar X g r) b) b.P
            (baseB (rowPar X g r) b) S₀ (b.J-K) (digitE X (b.J-K)) m i
            (lineN b.P (baseB (rowPar X g r) b) e)
            (S₀*(1000000*lineN b.P (baseB (rowPar X g r) b) e)))
          (tailN (priceB (rowPar X g r) b) (capB (rowPar X g r) b) b.P
            (baseB (rowPar X g r) b) S₁ (b.J-K) (digitE X (b.J-K)) m i
            (lineN b.P (baseB (rowPar X g r) b) e)
            (S₁*(1000000*lineN b.P (baseB (rowPar X g r) b) e))) := by
    intro m i e hm hm' he
    refine tail_sound (f := fun j => Real.log (r.params.largeFactor (j/16) (r.cap p) p))
      hu hv huv hx hf (J := b.J) (ic := b.J-K) (by omega) (hX (b.J-K) (by omega)) m i _ _ _ 0
      hm hm' (hf i e he) (le_of_eq ?_) q ⟨hq.1, hcap⟩
    unfold lineVal mix
    rw [hx]
    push_cast
    ring
  have key' : ∃ (j : ℕ) (k : ℝ), Real.log (r.params.largeFactor (j/16) (r.cap p) p) ≤ k ∧
      lineVal (priceB (rowPar X g r) b/1000000000) (x/1000000) k j q ≤
      mix u v (blockN (rowPar X g r) S₀ K a (digitE X a) A b)
        (blockN (rowPar X g r) S₁ K a (digitE X a) A b) := by
    unfold blockN tiltsB
    split_ifs
    · exact key [] a _ (show a+45 < b.J by omega) (by simp) (hX a (by omega))
    · exact key b.pre b.i0 b.f0 hb.tilts hb.exps hb.exp₀
  obtain ⟨j, k, hk, h⟩ := key'
  refine ⟨j/16, by positivity, le_trans ?_ h⟩
  have h₁ := mul_le_mul_of_nonneg_right
    (full_le_priceB (X := X) hr hb hg hp hpq) (sq_nonneg q)
  have h₂ := mul_le_mul_of_nonneg_left hk (show 0 ≤ x/1000000 by positivity)
  unfold lineVal
  linarith

end row
end LonelyRunner.Gain55.ScalarLocal
