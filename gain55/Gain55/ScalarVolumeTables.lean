module

public import Gain55.ScalarVolumeDensity
public import Gain55.ScalarVolumeFactor
public import Gain55.ScalarDefs

@[expose] public section

/-!
The tables of `ScalarVolumeDefs` and the constants of one row: the logarithms of the primes, the
caps α_p, the function B, the weight exp(-TB) and the bounds in `SvBase`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open EulerProduct

/-! ### The tables -/

private theorem table_logs : ∀ e ∈ svTable, svUp e.2.1 ≤ 1000000000*e.1 ∧
    1000000000*e.1 ≤ svLo (e.2.1+300) := by decide +kernel

theorem svTable_primes : svTable.map (·.1) = rowPrimes := by decide +kernel

theorem svTable_sorted : (svTable.map (·.1)).Pairwise (· < ·) := by decide +kernel

private theorem table_le : ∀ e ∈ svTable, e.1 ≤ 173 := by decide +kernel

theorem svTable_prime {e : ℕ × ℕ × ℕ} (he : e ∈ svTable) : e.1.Prime := by
  rw [← mem_rowPrimes e.1 (table_le e he), ← svTable_primes]
  exact List.mem_map_of_mem he

/-- The second column bounds Q log p. -/
theorem svTable_log {e : ℕ × ℕ × ℕ} (he : e ∈ svTable) :
    (e.2.1:ℝ) ≤ 10^9*Real.log e.1 ∧ 10^9*Real.log e.1 ≤ e.2.1+300 := by
  obtain ⟨h₁, h₂⟩ := table_logs e he
  exact_mod_cast sv_log (svTable_prime he).pos h₁ h₂

/-- The third column bounds Q q₀ in (19). -/
theorem svTable_end : ∀ e ∈ svTable, 7 < e.1 →
    (e.2.2:ℝ) ≤ 10^9*largeEnd e.1 ∧ 10^9*largeEnd e.1 ≤ e.2.2+1 := by
  simp only [svTable, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true]
  norm_num [largeEnd]

private theorem capTable_ok : ∀ e ∈ svCapTable, smallCap e.1 2 = e.2.1 ∧
    smallCap e.1 3 = e.2.2.1 ∧ smallCap e.1 5 = e.2.2.2.1 ∧ smallCap e.1 7 = e.2.2.2.2 := by
  decide +kernel

theorem svCaps_sound {J₀ : ℕ} {k : ℕ → ℕ → ℕ → ℕ → Bool} (h : svCaps J₀ k = true) :
    k (smallCap J₀ 2) (smallCap J₀ 3) (smallCap J₀ 5) (smallCap J₀ 7) = true := by
  have key : ∀ l : List (ℕ × ℕ × ℕ × ℕ × ℕ), (∀ e ∈ l, e ∈ svCapTable) →
      (List.rec (motive := fun _ => Bool) false (fun e _ ih => svIf (Nat.beq e.1 J₀)
        (k e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) ih) l : Bool) = true →
      k (smallCap J₀ 2) (smallCap J₀ 3) (smallCap J₀ 5) (smallCap J₀ 7) = true := by
    intro l
    induction l with
    | nil => intro _ h; exact absurd h (by simp)
    | cons e l ih =>
      intro hl h
      replace h : svIf (Nat.beq e.1 J₀) (k e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) _ = true := h
      rw [svIf_eq] at h
      split_ifs at h with c
      · obtain rfl := Nat.eq_of_beq_eq_true c
        obtain ⟨h₁, h₂, h₃, h₄⟩ := capTable_ok e (hl e List.mem_cons_self)
        rwa [h₁, h₂, h₃, h₄]
      · exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) h
  exact key svCapTable (fun _ h => h) h

theorem svCert_eq (l : List (ℕ × ℕ)) : ∀ i, svCert l i = l.getD i (0, 0) := by
  induction l with
  | nil => intro i; rfl
  | cons e l ih =>
    intro i
    cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, ← ih i]; rfl

/-! ### The caps -/

private theorem sub_le_of {m c : ℕ} {x : ℝ} (h : (m:ℝ) - c ≤ x) (hx : 0 ≤ x) :
    ((m-c : ℕ):ℝ) ≤ x := by
  rcases le_total c m with h'|h'
  · rwa [Nat.cast_sub h']
  · rwa [Nat.sub_eq_zero_of_le h', Nat.cast_zero]

/-- Soundness of `svCap` on a strip. -/
theorem svCap_sound {J₀ J₁ p e : ℕ} (hp : p.Prime) {k : ℕ → ℕ → Bool}
    (he : 7 < p → (e:ℝ) ≤ 10^9*largeEnd p ∧ 10^9*largeEnd p ≤ e+1)
    (h : svCap (smallCap J₀ 2) (smallCap J₀ 3) (smallCap J₀ 5) (smallCap J₀ 7) p (1000*J₁) e k =
      true) : ∃ al ah : ℕ, k al ah = true ∧ (al:ℝ) ≤ 10^9*stripCap J₀ J₁ p ∧
        10^9*stripCap J₀ J₁ p ≤ ah := by
  unfold svCap at h
  rw [svIf_eq, svBle_eq] at h
  simp only [decide_eq_true_eq] at h
  split_ifs at h with c
  · rw [svForce_eq] at h
    have hs : svSmall (smallCap J₀ 2) (smallCap J₀ 3) (smallCap J₀ 5) (smallCap J₀ 7) p =
        smallCap J₀ p := by
      have := hp.two_le
      interval_cases p <;> first | rfl | exact absurd hp (by decide)
    rw [hs] at h
    refine ⟨_, _, h, ?_, ?_⟩ <;>
    · rw [stripCap, ite_eq_left c, show Nat.mul (smallCap J₀ p) 1000 = smallCap J₀ p*1000 from rfl]
      push_cast
      linarith
  · rw [not_le] at c
    obtain ⟨h₁, h₂⟩ := he c
    have hq := largeEnd_ge p
    have hp7 : (7:ℝ) < p := by exact_mod_cast c
    have hp1 : (0:ℝ) < p-1 := by linarith
    have hJ : (0:ℝ) ≤ J₁ := Nat.cast_nonneg _
    have hr : 0 < (p:ℝ)/(4*(p-1)) := by positivity
    have h' : k (min (e+1000*J₁-55000000) (e+2*(1000*J₁)+p*e/(4*(p-1))-110000000))
        (min (e+1+1000*J₁-55000000) (e+1+2*(1000*J₁)+(p*(e+1)/(4*(p-1))+1)-110000000)) = true := by
      rw [← h]
      unfold svLarge
      simp only [svForce_eq, svMin_eq]
      rfl
    have hc : ((4*(p-1) : ℕ):ℝ) = 4*((p:ℝ)-1) := by
      rw [Nat.cast_mul, Nat.cast_sub hp.one_le]; push_cast; rfl
    have e₁ : (10:ℝ)^9*(largeEnd p - 0.055 + J₁/1000000) =
        10^9*largeEnd p + 1000*J₁ - 55000000 := by ring
    have e₂ : (10:ℝ)^9*(largeEnd p - 2*0.055 + 2*(J₁/1000000) + p/(4*((p:ℝ)-1))*largeEnd p) =
        10^9*largeEnd p + 2*(1000*J₁) + p/(4*((p:ℝ)-1))*(10^9*largeEnd p) - 110000000 := by ring
    refine ⟨_, _, h', ?_, ?_⟩ <;>
      rw [stripCap, ite_eq_right (by omega), largeCap, mul_min_of_nonneg _ _ (by norm_num),
        Nat.cast_min, e₁, e₂]
    · refine min_le_min (sub_le_of ?_ ?_) (sub_le_of ?_ ?_)
      · push_cast; linarith
      · linarith
      · have h₃ := sv_div_le (p*e) (4*(p-1))
        rw [hc, Nat.cast_mul, mul_div_right_comm] at h₃
        have h₄ := mul_le_mul_of_nonneg_left h₁ hr.le
        push_cast at h₃ ⊢
        linarith
      · have := mul_nonneg hr.le (by linarith : 0 ≤ 10^9*largeEnd p)
        linarith
    · refine min_le_min (le_trans ?_ (sv_le_sub _ _)) (le_trans ?_ (sv_le_sub _ _))
      · push_cast; linarith
      · have h₃ := sv_le_div (p*(e+1)) (4*(p-1))
        rw [hc, Nat.cast_mul, mul_div_right_comm] at h₃
        have h₄ := mul_le_mul_of_nonneg_left h₂ hr.le
        push_cast at h₃ ⊢
        linarith

/-! ### The function B and the weight -/

private theorem round_sub (c A B D : ℕ) :
    ((c*(A-B)/D : ℕ):ℝ) ≤ c*max 0 ((A:ℝ)-B)/D ∧
      c*max 0 ((A:ℝ)-B)/D ≤ ((c*(A-B)/D : ℕ):ℝ)+1 := by
  have e : ((A-B : ℕ):ℝ) = max 0 ((A:ℝ)-B) := by
    rcases le_total B A with h|h
    · rw [Nat.cast_sub h, max_eq_right (sub_nonneg.2 (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        max_eq_left (sub_nonpos.2 (by exact_mod_cast h))]
  have h₁ := sv_div_le (c*(A-B)) D
  have h₂ := sv_le_div (c*(A-B)) D
  rw [Nat.cast_mul, e] at h₁ h₂
  exact ⟨h₁, by exact_mod_cast h₂⟩

/-- The second term of B in units 1/Q, for the reserve 4/ρ. -/
private theorem second_term (l : ℕ) {ρ : ℕ} (hρ : 0 < ρ) :
    ((4000000000*(ρ*l-4000000)/(10000000*ρ) : ℕ):ℝ) ≤ 10^9*(0.4*max 0 ((l:ℝ)/1000000 - 4/ρ)) ∧
    10^9*(0.4*max 0 ((l:ℝ)/1000000 - 4/ρ)) ≤
      ((4000000000*(ρ*l-4000000)/(10000000*ρ) : ℕ):ℝ)+1 := by
  have hρ' : (0:ℝ) < ρ := by exact_mod_cast hρ
  have e : 10^9*(0.4*max 0 ((l:ℝ)/1000000 - 4/ρ)) =
      (4000000000 : ℕ)*max 0 (((ρ*l : ℕ):ℝ)-(4000000 : ℕ))/((10000000*ρ : ℕ):ℝ) := by
    have : ((ρ*l : ℕ):ℝ)-(4000000 : ℕ) = (1000000*ρ)*((l:ℝ)/1000000 - 4/ρ) := by
      push_cast; field_simp; ring
    rw [this, ← mul_zero (1000000*(ρ:ℝ)), ← mul_max_of_nonneg _ _ (by positivity), mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  exact round_sub _ _ _ _

private theorem first_term (l : ℕ) {n : ℕ} (hn : 0 < n) :
    ((10000000000000*(3*(l*n)-10*(18*l+8000000))/(37340000000*n) : ℕ):ℝ) ≤
      10^9*((1/0.3734)*max 0 (0.30*((l:ℝ)/1000000) - (1.8*((l:ℝ)/1000000)+0.80)/(n/10))) ∧
    10^9*((1/0.3734)*max 0 (0.30*((l:ℝ)/1000000) - (1.8*((l:ℝ)/1000000)+0.80)/(n/10))) ≤
      ((10000000000000*(3*(l*n)-10*(18*l+8000000))/(37340000000*n) : ℕ):ℝ)+1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have e : 10^9*((1/0.3734)*max 0 (0.30*((l:ℝ)/1000000) -
      (1.8*((l:ℝ)/1000000)+0.80)/(n/10))) = (10000000000000 : ℕ)*max 0
        (((3*(l*n) : ℕ):ℝ)-(10*(18*l+8000000) : ℕ))/((37340000000*n : ℕ):ℝ) := by
    have : ((3*(l*n) : ℕ):ℝ)-(10*(18*l+8000000) : ℕ) =
        (10000000*n)*(0.30*((l:ℝ)/1000000) - (1.8*((l:ℝ)/1000000)+0.80)/(n/10)) := by
      push_cast; field_simp; ring
    rw [this, ← mul_zero (10000000*(n:ℝ)), ← mul_max_of_nonneg _ _ (by positivity), mul_zero]
    push_cast
    field_simp
    ring
  rw [e]
  exact round_sub _ _ _ _

private theorem svB_eq (l b n : ℕ) : svB l b n =
    max (10000000000000*(3*(l*n)-10*(18*l+8000000))/(37340000000*n)) (if 20 ≤ n then b else 0) := by
  unfold svB
  rw [svMax_eq, svIf_eq, svBle_eq]
  simp only [decide_eq_true_eq]
  rfl

variable {r : BoxRow}

/-- The number b of `svRow`. -/
def svSecond (r : BoxRow) : ℕ :=
  4000000000*(3*(min r.Ps (19*r.Y/20)+1)*r.ellLo-4000000)/(10000000*(3*(min r.Ps (19*r.Y/20)+1)))

/-- `svB` bounds Q B(n/10) from below. -/
theorem svB_le (r : BoxRow) (n : ℕ) :
    (svB r.ellLo (svSecond r) n:ℝ) ≤ 10^9*r.params.B (n/10) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [svB_eq]
    have := B_nonneg r.params ((0:ℕ)/10)
    simpa using this
  have h₁ := (first_term r.ellLo hn).1
  have h₂ := (second_term r.ellLo (ρ := 3*(min r.Ps (19*r.Y/20)+1)) (by omega)).1
  rw [svB_eq, Nat.cast_max, EulerParams.B, selectionProfile, mul_max_of_nonneg _ _ (by norm_num)]
  refine max_le_max h₁ ?_
  by_cases h : 20 ≤ n
  · have h' : (2:ℝ) ≤ n/10 := by
      have : (20:ℝ) ≤ n := by exact_mod_cast h
      linarith
    rw [ite_eq_left h, ite_eq_left h']
    refine h₂.trans_eq ?_
    simp only [EulerParams.reserve, BoxRow.params]
    push_cast
    rfl
  · have h' : ¬ (2:ℝ) ≤ n/10 := by
      have : (n:ℝ) < 20 := by exact_mod_cast not_le.1 h
      linarith
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- `svB` is less than one unit too small. -/
theorem svB_ge (r : BoxRow) {n : ℕ} (hn : 20 ≤ n) :
    10^9*r.params.B (n/10) ≤ svB r.ellLo (svSecond r) n + 1 := by
  have h₁ := (first_term r.ellLo (by omega : 0 < n)).2
  have h₂ := (second_term r.ellLo (ρ := 3*(min r.Ps (19*r.Y/20)+1)) (by omega)).2
  have h' : (2:ℝ) ≤ n/10 := by
    have : (20:ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [svB_eq, Nat.cast_max, EulerParams.B, selectionProfile, mul_max_of_nonneg _ _ (by norm_num),
    ite_eq_left hn, ite_eq_left h', ← max_add_add_right]
  refine max_le_max h₁ (le_trans (le_of_eq ?_) h₂)
  simp only [EulerParams.reserve, BoxRow.params]
  push_cast
  rfl

/-- `svWeight` bounds Q exp(-T B(x)) beyond n/10. -/
theorem svWeight_ge (hr : r ∈ boxRows) {n : ℕ} {x : ℝ} (h : (n:ℝ)/10 < x) :
    10^9*Real.exp (-r.params.T*r.params.B x) ≤ svWeight r.T r.ellLo (svSecond r) n := by
  have hE := BoxRow.valid hr
  have hB : (svB r.ellLo (svSecond r) n:ℝ) ≤ 10^9*r.params.B x := by
    rcases n.eq_zero_or_pos with rfl|hn
    · rw [svB_eq]
      simpa using B_nonneg r.params x
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      exact (svB_le r n).trans (mul_le_mul_of_nonneg_left (B_mono hE
        (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 ((by positivity : (0:ℝ) < n/10).trans h))
        h.le) (by norm_num))
  set β := svB r.ellLo (svSecond r) n with hβ
  have h₁ : ((r.T*β : ℕ):ℝ)/10^9 ≤ r.params.T*r.params.B x := by
    rw [div_le_iff₀ (by norm_num), Nat.cast_mul]
    have := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg (α := ℝ) r.T)
    change _ ≤ (r.T:ℝ)*_*_
    linarith
  have h₂ := sv_le_exp h₁
  rw [div_le_iff₀ (by norm_num)] at h₂
  have hpos : (0:ℝ) < svLo (r.T*β) := by exact_mod_cast svLo_pos _
  refine le_trans ?_ (sv_le_div 1000000000000000000 (svLo (r.T*β)))
  rw [le_div_iff₀ hpos]
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos (-r.params.T*r.params.B x)).le
  have h₄ : Real.exp (-r.params.T*r.params.B x)*Real.exp (r.params.T*r.params.B x) = 1 := by
    rw [← Real.exp_add]; simp
  push_cast
  nlinarith

/-! ### The constants of a row -/

private theorem log_kap : 10^9*Real.log (4/1.9) ≤ 744440675 := by
  have h : 40*1000000000 ≤ 19*svLo 744440675 := by decide +kernel
  have h₁ : (40:ℝ)*1000000000 ≤ 19*svLo 744440675 := by exact_mod_cast h
  have h₂ := svLo_le 744440675
  have : Real.log (4/1.9) ≤ ((744440675:ℕ):ℝ)/10^9 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    linarith
  push_cast at this
  linarith

/-- The bounds on γ in `svRow`. -/
theorem svGam (hr : r ∈ boxRows) {β : ℕ} (hβ : β = svB r.ellLo (svSecond r) (19*r.Y)) :
    ((10000000000000000000*r.d0/(1000000000*r.lam+1000*(β+1)) : ℕ):ℝ) ≤ 10^9*r.params.gam ∧
      10^9*r.params.gam ≤
        ((10000000000000000000*r.d0/(1000000000*r.lam+1000*β)+1 : ℕ):ℝ) := by
  have hE := BoxRow.valid hr
  have hY := hE.Y_mem.1
  have hlam : (0:ℝ) < r.lam := by exact_mod_cast (boxRows_valid r hr).1.1
  have hx : r.params.x0 = ((19*r.Y : ℕ):ℝ)/10 := by
    simp only [EulerParams.x0, BoxRow.params]; push_cast; ring
  have h₁ := svB_le r (19*r.Y)
  have h₂ := svB_ge r (n := 19*r.Y) (by change 64 ≤ r.Y at hY; omega)
  rw [← hβ, ← hx] at h₁ h₂
  have hβ0 : (0:ℝ) ≤ β := Nat.cast_nonneg _
  have e : 10^9*r.params.gam = 10000000000000000000*r.d0/
      (1000000000*r.lam+1000*(10^9*r.params.B r.params.x0)) := by
    have := hE.den_pos
    rw [EulerParams.gam]
    change 10^9*((r.d0:ℝ)/100/((r.lam:ℝ)/1000+_)) = _
    change 0 < (r.lam:ℝ)/1000+_ at this
    rw [show 1000000000*(r.lam:ℝ)+1000*(10^9*r.params.B r.params.x0) =
      1000000000000*((r.lam:ℝ)/1000+r.params.B r.params.x0) by ring]
    field_simp
    ring
  rw [e]
  constructor
  · refine (sv_div_le _ _).trans ?_
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  · refine le_trans ?_ (sv_le_div _ _)
    push_cast
    exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

/-- The bounds that `svRow` passes to the factors. -/
theorem svBase_row (hr : r ∈ boxRows) {ly gl gh b₀ b₁ : ℕ} (h₁ : svUp ly ≤ 1000000000*r.Y)
    (h₂ : 1000000000*r.Y ≤ svLo (ly+300)) (hgl : (gl:ℝ) ≤ 10^9*r.params.gam)
    (hgh : 10^9*r.params.gam ≤ gh)
    (hb₀ : b₀ = 1000000000*r.T-(gh*(ly+300)/1000000000+1))
    (hb₁ : b₁ = 1000000000*r.T-gl*ly/1000000000) :
    SvBase r.params (1000000000*r.T) (500000000*r.T) (1000000*(r.T*r.xi)) b₀ b₁ (b₀/2) (b₁/2+1)
      (gh*744440675/1000000000+1) gl gh := by
  have hE := BoxRow.valid hr
  have hY : 0 < r.Y := by have : 64 ≤ r.Y := hE.Y_mem.1; omega
  obtain ⟨hl, hl'⟩ := sv_log hY h₁ h₂
  push_cast at hl'
  have hg := (gam_pos hE).le
  have hbase : 10^9*r.params.base = 10^9*r.T - r.params.gam*(10^9*Real.log r.Y) := by
    rw [EulerParams.base]; simp only [BoxRow.params]; ring
  have hlog : 0 ≤ Real.log r.Y := Real.log_natCast_nonneg _
  have e₀ : (b₀:ℝ) ≤ 10^9*r.params.base := by
    rw [hb₀]
    refine sub_le_of ?_ (mul_nonneg (by norm_num) hE.base_nonneg)
    have h₃ := sv_le_div (gh*(ly+300)) 1000000000
    rw [Nat.cast_mul, div_le_iff₀ (by norm_num)] at h₃
    have h₄ := mul_le_mul hgh hl' (by positivity) (Nat.cast_nonneg _)
    rw [hbase]
    push_cast at h₃ ⊢
    linarith
  have e₁ : 10^9*r.params.base ≤ b₁ := by
    rw [hb₁]
    refine le_trans ?_ (sv_le_sub _ _)
    have h₃ := sv_div_le (gl*ly) 1000000000
    rw [Nat.cast_mul, le_div_iff₀ (by norm_num)] at h₃
    have h₄ := mul_le_mul hgl hl (Nat.cast_nonneg _) (by positivity)
    rw [hbase]
    push_cast at h₃ ⊢
    linarith
  refine ⟨?_, ?_, ?_, e₀, e₁, ?_, ?_, ?_, hgl, hgh⟩
  · simp only [BoxRow.params]; push_cast; ring
  · simp only [BoxRow.params]; push_cast; ring
  · simp only [BoxRow.params]; push_cast; ring
  · have := sv_div_le b₀ 2
    push_cast at this
    linarith
  · have := sv_le_div b₁ 2
    push_cast at this ⊢
    linarith
  · refine le_trans ?_ (sv_le_div _ _)
    rw [Nat.cast_mul, le_div_iff₀ (by norm_num)]
    have := mul_le_mul hgh log_kap (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (Nat.cast_nonneg _)
    push_cast
    linarith

end LonelyRunner.Gain55
