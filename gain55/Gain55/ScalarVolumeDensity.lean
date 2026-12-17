module

public import Gain55.ScalarVolumeExp
public import Gain55.EulerProductVolume

@[expose] public section

/-!
The integral of exp(-d₀L) up to t, and the sum over breakpoints that bounds the integral of a
function below a nonincreasing step function against this density (Section 8, "The integral").
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open EulerProduct

variable {E : EulerParams} {a : ℕ → ℝ}

/-- I(t), the integral of exp(-d₀L) over (0, t]. -/
def svMass (E : EulerParams) (t : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0:ℝ), Real.exp (-E.d0*E.L x)*(if x ≤ t then 1 else 0)

/-! ### The density -/

private theorem dens_near (hE : E.Valid a) {x : ℝ} (hx : 0 < x) (h : x ≤ E.x0) :
    Real.exp (-E.d0*E.L x) = 1 := by
  have h0 := x0_pos hE
  have : E.L x = 0 := (Real.posLog_eq_zero_iff _).2 (by
    rw [abs_of_pos (div_pos hx h0)]
    exact (div_le_one h0).2 h)
  simp [this]

private theorem dens_far (hE : E.Valid a) {x : ℝ} (h : E.x0 ≤ x) :
    Real.exp (-E.d0*E.L x) = E.x0^E.d0*x^(-E.d0) := by
  have h0 := x0_pos hE
  have hx0 : 0 < x := h0.trans_le h
  have : E.L x = Real.log x - Real.log E.x0 := by
    rw [← Real.log_div hx0.ne' h0.ne']
    refine Real.posLog_eq_log ?_
    rw [abs_of_pos (div_pos hx0 h0)]
    exact (one_le_div h0).2 h
  rw [this, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos hx0, ← Real.exp_add]
  ring_nf

private theorem integral_far (hE : E.Valid a) {t : ℝ} (h : E.x0 ≤ t) :
    ∫ x in Set.Ioi t, Real.exp (-E.d0*E.L x) = E.x0/(E.d0-1)*(E.x0/t)^(E.d0-1) := by
  have h0 := x0_pos hE
  have ht : 0 < t := h0.trans_le h
  have hd : E.d0 - 1 ≠ 0 := by linarith [hE.d0_gt]
  have hd' : -E.d0 + 1 ≠ 0 := by intro h; exact hd (by linarith)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => dens_far hE (h.trans (le_of_lt hx))),
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith [hE.d0_gt]) ht,
    Real.div_rpow h0.le ht.le, show -E.d0+1 = -(E.d0-1) by ring, Real.rpow_neg ht.le]
  have : E.x0^E.d0 = E.x0*E.x0^(E.d0-1) := by
    rw [← Real.rpow_one_add' h0.le (by linarith [hE.d0_gt])]; congr 1; ring
  rw [this]
  have hp := (Real.rpow_pos_of_pos ht (E.d0-1)).ne'
  field_simp

private theorem integral_near (hE : E.Valid a) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ E.x0) :
    ∫ x in Set.Ioc 0 t, Real.exp (-E.d0*E.L x) = t := by
  rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx => dens_near hE hx.1 (hx.2.trans h))]
  simp [ht]

/-- I(∞) = x₀d₀/(d₀-1). -/
theorem sv_mass_total (hE : E.Valid a) :
    ∫ x in Set.Ioi (0:ℝ), Real.exp (-E.d0*E.L x) = E.x0*E.d0/(E.d0-1) := by
  have h0 := x0_pos hE
  have hd : E.d0 - 1 ≠ 0 := by linarith [hE.d0_gt]
  have hi := integrableOn_exp_L hE
  rw [← Set.Ioc_union_Ioi_eq_Ioi h0.le] at hi ⊢
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.left_of_union
    hi.right_of_union, integral_near hE h0.le le_rfl, integral_far hE le_rfl, div_self h0.ne',
    Real.one_rpow]
  field_simp
  ring

private theorem svMass_eq (t : ℝ) :
    svMass E t = ∫ x in Set.Ioc 0 t, Real.exp (-E.d0*E.L x) := by
  have e : (fun x => Real.exp (-E.d0*E.L x)*(if x ≤ t then (1:ℝ) else 0)) =
      (Set.Iic t).indicator (fun x => Real.exp (-E.d0*E.L x)) := by
    funext x
    simp [Set.indicator_apply]
  rw [svMass, e, setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic]

theorem svMass_near (hE : E.Valid a) {t : ℝ} (ht : 0 ≤ t) (h : t ≤ E.x0) : svMass E t = t := by
  rw [svMass_eq, integral_near hE ht h]

/-- I(t) = x₀/(d₀-1)·(d₀ - (x₀/t)^(d₀-1)) for t ≥ x₀. -/
theorem svMass_far (hE : E.Valid a) {t : ℝ} (h : E.x0 ≤ t) :
    svMass E t = E.x0/(E.d0-1)*(E.d0 - (E.x0/t)^(E.d0-1)) := by
  have h0 := x0_pos hE
  have hi := integrableOn_exp_L hE
  have hT := sv_mass_total hE
  rw [← Set.Ioc_union_Ioi_eq_Ioi (h0.le.trans h)] at hi hT
  rw [setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi.left_of_union
    hi.right_of_union, integral_far hE h] at hT
  rw [svMass_eq, mul_sub, ← mul_div_right_comm]
  linarith

theorem svMass_nonneg (E : EulerParams) (t : ℝ) : 0 ≤ svMass E t :=
  integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (by positivity)

/-! ### Step functions -/

/-- The step function with value W near 0, a decrease to w after the breakpoint n/10, and so on.
Increases are ignored. -/
def svStep (x : ℝ) : ℕ → List ℕ → List ℕ → ℝ
  | W, n::ns, w::ws => ((W-w : ℕ):ℝ)*(if x ≤ n/10 then 1 else 0) + svStep x w ns ws
  | W, [], _ => W
  | W, _::_, [] => W

/-- Its integral against exp(-d₀L). -/
def svTotal (E : EulerParams) : ℕ → List ℕ → List ℕ → ℝ
  | W, n::ns, w::ws => ((W-w : ℕ):ℝ)*svMass E (n/10) + svTotal E w ns ws
  | W, [], _ => W*(E.x0*E.d0/(E.d0-1))
  | W, _::_, [] => W*(E.x0*E.d0/(E.d0-1))

/-- The values ws bound c beyond the breakpoints ns. -/
def SvAfter (x c : ℝ) (ns ws : List ℕ) : Prop :=
  List.Forall₂ (fun (n w : ℕ) => (n:ℝ)/10 < x → c ≤ w) ns ws

theorem svStep_ge {x : ℝ} {ns ws : List ℕ} : ∀ {W : ℕ} {c : ℝ}, SvAfter x c ns ws → c ≤ W →
    c ≤ svStep x W ns ws := by
  induction ns generalizing ws with
  | nil => intro W c _ hW; rw [svStep]; exact hW
  | cons n ns ih =>
    intro W c h hW
    cases ws with
    | nil => cases h
    | cons w ws =>
      rw [SvAfter, List.forall₂_cons] at h
      rw [svStep]
      have hd := sv_le_sub W w
      have hd' : (0:ℝ) ≤ ((W-w : ℕ):ℝ) := Nat.cast_nonneg _
      split_ifs with hx
      · have h' : SvAfter x (c - ((W-w : ℕ):ℝ)) ns ws :=
          h.2.imp fun m v hm hmx => by linarith [hm hmx]
        linarith [ih h' (by linarith : c - ((W-w : ℕ):ℝ) ≤ w)]
      · linarith [ih h.2 (h.1 (not_le.mp hx))]

private theorem integrable_ind (hE : E.Valid a) (t : ℝ) : IntegrableOn
    (fun x => Real.exp (-E.d0*E.L x)*(if x ≤ t then (1:ℝ) else 0)) (Set.Ioi 0) := by
  have e : (fun x => Real.exp (-E.d0*E.L x)*(if x ≤ t then (1:ℝ) else 0)) =
      (Set.Iic t).indicator (fun x => Real.exp (-E.d0*E.L x)) := by
    funext x
    simp [Set.indicator_apply]
  rw [e]
  exact (integrableOn_exp_L hE).indicator measurableSet_Iic

/-- The step function is integrable against the density, with integral `svTotal`. -/
theorem svStep_integral (hE : E.Valid a) (ns ws : List ℕ) : ∀ W : ℕ,
    IntegrableOn (fun x => Real.exp (-E.d0*E.L x)*svStep x W ns ws) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0:ℝ), Real.exp (-E.d0*E.L x)*svStep x W ns ws = svTotal E W ns ws := by
  have key (W : ℕ) : IntegrableOn (fun x => Real.exp (-E.d0*E.L x)*(W:ℝ)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0:ℝ), Real.exp (-E.d0*E.L x)*(W:ℝ) = W*(E.x0*E.d0/(E.d0-1)) := by
    refine ⟨(integrableOn_exp_L hE).mul_const _, ?_⟩
    rw [integral_mul_const, sv_mass_total hE, mul_comm]
  induction ns generalizing ws with
  | nil => intro W; simpa only [svStep, svTotal] using key W
  | cons n ns ih =>
    intro W
    cases ws with
    | nil => simpa only [svStep, svTotal] using key W
    | cons w ws =>
      obtain ⟨h₁, h₂⟩ := ih ws w
      have h₃ := (integrable_ind hE (n/10)).const_mul ((W-w : ℕ):ℝ)
      have e : (fun x => Real.exp (-E.d0*E.L x)*svStep x W (n::ns) (w::ws)) = fun x =>
          ((W-w : ℕ):ℝ)*(Real.exp (-E.d0*E.L x)*(if x ≤ n/10 then 1 else 0)) +
            Real.exp (-E.d0*E.L x)*svStep x w ns ws := by
        funext x; rw [svStep]; ring
      rw [e]
      refine ⟨h₃.add h₁, ?_⟩
      rw [integral_add h₃ h₁, h₂, integral_const_mul, svTotal, svMass]

/-- A function below the step function has its integral below `svTotal`. -/
theorem svTotal_ge (hE : E.Valid a) {f : ℝ → ℝ} {ns ws : List ℕ} {W : ℕ}
    (hf : IntegrableOn (fun x => Real.exp (-E.d0*E.L x)*f x) (Set.Ioi 0))
    (h : ∀ x, 0 < x → f x ≤ W ∧ SvAfter x (f x) ns ws) :
    ∫ x in Set.Ioi (0:ℝ), Real.exp (-E.d0*E.L x)*f x ≤ svTotal E W ns ws := by
  obtain ⟨h₁, h₂⟩ := svStep_integral hE ns ws W
  rw [← h₂]
  exact setIntegral_mono_on hf h₁ measurableSet_Ioi fun x hx =>
    mul_le_mul_of_nonneg_left (svStep_ge (h x hx).2 (h x hx).1) (Real.exp_pos _).le

/-! ### The final comparison -/

/-- The hint v is a lower bound on 10⁷(x₀/t)^(d₀-1) when v¹⁰⁰n^e ≤ 10⁷⁰⁰X^e. -/
private theorem hint_le {X n e v : ℕ} (hn : 0 < n)
    (h : v^100*n^e ≤ 10^700*X^e) : (v:ℝ)/10^7 ≤ ((X:ℝ)/n)^((e:ℝ)/100) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h' : (v:ℝ)^100*(n:ℝ)^e ≤ 10^700*(X:ℝ)^e := by exact_mod_cast h
  have h₁ : ((v:ℝ)/10^7)^(100:ℕ) ≤ ((X:ℝ)/n)^e := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (_^e),
      ← pow_mul]
    exact h'
  have hv : (0:ℝ) ≤ v/10^7 := by positivity
  have h₂ := Real.rpow_le_rpow (pow_nonneg hv 100) h₁ (by positivity : (0:ℝ) ≤ ((100:ℕ):ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast hv (by norm_num), ← Real.rpow_natCast _ e,
    ← Real.rpow_mul (by positivity)] at h₂
  rwa [show (e:ℝ)/100 = e*((100:ℕ):ℝ)⁻¹ by push_cast; ring]

/-- The sum computed by `svAbel` bounds `svTotal`. -/
theorem svAbel_sound (hE : E.Valid a) {X e d P Ii z : ℕ} (hX : E.x0 = X/10)
    (hd : E.d0 = d/100) (he : d = e+100) (hP : P = 10^700*X^e)
    (hI : 10^9*(E.x0*E.d0/(E.d0-1)) ≤ Ii) (ns : List ℕ) : ∀ (vs ws : List ℕ) (W c : ℕ),
    svAbel X e d P Ii z ns vs ws W c = true →
      10^6*(c + 10^9*svTotal E W ns ws) ≤ (z:ℝ) := by
  have hx0 := x0_pos hE
  have he0 : (0:ℝ) < e := by
    have h1 := hE.d0_gt
    rw [hd, he] at h1
    push_cast at h1
    linarith
  have hd1 : E.d0 - 1 = e/100 := by rw [hd, he]; push_cast; ring
  induction ns with
  | nil =>
    intro vs ws W c h
    have h' : 1000000*(c+W*Ii) ≤ z := Nat.le_of_ble_eq_true h
    have h'' : 1000000*((c:ℝ)+W*Ii) ≤ z := by exact_mod_cast h'
    have := mul_le_mul_of_nonneg_left hI (Nat.cast_nonneg (α := ℝ) W)
    rw [svTotal]
    linarith
  | cons n ns ih =>
    intro vs ws W c h
    cases ws with
    | nil => cases h
    | cons w ws =>
      have hW : (0:ℝ) ≤ ((W-w : ℕ):ℝ) := Nat.cast_nonneg _
      have step {m : ℕ} (hm : 10^9*svMass E (n/10) ≤ m) {vs : List ℕ}
          (h : svAbel X e d P Ii z ns vs ws w (c+(W-w)*m) = true) :
          10^6*(c + 10^9*svTotal E W (n::ns) (w::ws)) ≤ (z:ℝ) := by
        have h₁ := ih _ _ _ _ h
        have h₂ := mul_le_mul_of_nonneg_left hm hW
        rw [svTotal]
        push_cast at h₁ ⊢
        linarith
      have h₀ : svAbel X e d P Ii z (n::ns) vs (w::ws) W c =
        svForce w fun w => svIf (Nat.ble n X)
          (svForce (c+(W-w)*(n*100000000)) fun a => svAbel X e d P Ii z ns vs ws w a)
          (List.rec (motive := fun _ => Bool) false
            (fun v vs' _ => svIf (Nat.ble (v^100*n^e) P)
              (svForce (c+(W-w)*(X*10*(d*10000000-100*v)/e+1)) fun a =>
                svAbel X e d P Ii z ns vs' ws w a) false) vs) := rfl
      rw [h₀] at h
      simp only [svForce_eq, svIf_eq, svBle_eq, decide_eq_true_eq] at h
      split_ifs at h with hn
      · refine step ?_ h
        have hn' : (n:ℝ) ≤ X := by exact_mod_cast hn
        rw [svMass_near hE (by positivity) (by rw [hX]; linarith)]
        push_cast
        linarith
      · cases vs with
        | nil => cases h
        | cons v vs =>
          simp only at h
          split_ifs at h with hv
          refine step ?_ h
          have hn' : (X:ℝ) ≤ n := by exact_mod_cast (not_le.mp hn).le
          have hn0 : 0 < n := by omega
          have h₁ := hint_le hn0 (hP ▸ hv)
          have hxt : E.x0/(n/10) = (X:ℝ)/n := by rw [hX]; field_simp
          rw [svMass_far hE (by rw [hX]; linarith), hxt, hd1, hX]
          refine le_trans ?_ (sv_le_div _ _)
          have h₂ := sv_le_sub (d*10000000) (100*v)
          push_cast at h₂ ⊢
          rw [le_div_iff₀ he0]
          have h₃ : (X:ℝ)*10*(d*10000000 - 100*v) ≤ X*10*((d*10000000-100*v : ℕ):ℝ) :=
            mul_le_mul_of_nonneg_left h₂ (by positivity)
          refine le_trans ?_ h₃
          have h₄ : 10^9*((X:ℝ)/10/(e/100)*(E.d0 - (X/n)^((e:ℝ)/100)))*e =
              X*10^10*(E.d0 - (X/n)^((e:ℝ)/100)) := by field_simp; ring
          rw [h₄, hd]
          have h₅ := mul_le_mul_of_nonneg_left h₁ (by positivity : (0:ℝ) ≤ X*10^10)
          linarith

end LonelyRunner.Gain55
