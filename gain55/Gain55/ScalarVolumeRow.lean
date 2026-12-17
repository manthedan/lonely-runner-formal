module

public import Gain55.ScalarVolumeTables

@[expose] public section

/-!
Soundness of the check of one row: `svMul` multiplies the bounds at the breakpoints, `svLoop`
forms the product over the primes p ≤ P_s, and `svRow` gives `BoxRow.VolumeOK`.
-/

open Finset MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open EulerProduct

/-! ### The product with one factor -/

private theorem svHeight_le (x : ℝ) (L : SvJumps) : svHeight x L ≤ svSum L := by
  induction L with
  | nil => simp [svHeight, svSum]
  | cons n d l ih =>
    rw [svHeight, svSum, Nat.cast_add]
    refine add_le_add ?_ ih
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg d

private theorem svPop_spec {α : Type} (n : ℕ) (k : SvJumps → ℕ → α) (V : ℕ) (L : SvJumps) :
    ∃ L', svPop n k L (svSum L+V) = k L' (svSum L'+V) ∧
      ∀ x : ℝ, (n:ℝ)/10 < x → svHeight x L' = svHeight x L := by
  induction L with
  | nil => exact ⟨.nil, rfl, fun x _ => rfl⟩
  | cons m d l ih =>
    have e : svPop n k (.cons m d l) (svSum (.cons m d l)+V) = svIf (Nat.ble m n)
      (svForce (Nat.sub (svSum (.cons m d l)+V) d) (svPop n k l))
      (k (.cons m d l) (svSum (.cons m d l)+V)) := rfl
    rw [e, svIf_eq, svBle_eq]
    simp only [decide_eq_true_eq]
    split_ifs with h
    · obtain ⟨L', h₁, h₂⟩ := ih
      refine ⟨L', ?_, fun x hx => ?_⟩
      · rw [svForce_eq, ← h₁]
        congr 1
        change d+svSum l+V-d = _
        omega
      · have : (m:ℝ) ≤ n := by exact_mod_cast h
        rw [h₂ x hx, svHeight, ite_eq_right (by linarith), zero_add]
    · exact ⟨_, rfl, fun x _ => rfl⟩

private theorem svMul_sound {x c g : ℝ} (hg : 0 ≤ g) {V : ℕ} (ns : List ℕ) :
    ∀ (L : SvJumps) (ws : List ℕ), ns.Pairwise (· ≤ ·) →
      (∀ n ∈ ns, (n:ℝ)/10 < x → g ≤ V+svHeight x L) → SvAfter x c ns ws →
      SvAfter x (c*g) ns (svMul ns L (svSum L+V) ws) := by
  induction ns with
  | nil =>
    intro L ws _ _ h
    cases h
    exact .nil
  | cons n ns ih =>
    intro L ws hs hL h
    cases h with
    | cons h₁ h₂ =>
      rename_i w ws
      rw [List.pairwise_cons] at hs
      obtain ⟨L', e, hL'⟩ := svPop_spec n (fun L V => svForce (Nat.mul w V) fun w =>
        w :: svMul ns L V ws) V L
      have e' : svMul (n::ns) L (svSum L+V) (w::ws) = svPop n (fun L V => svForce (Nat.mul w V)
        fun w => w :: svMul ns L V ws) L (svSum L+V) := rfl
      rw [e', e, svForce_eq]
      refine .cons (fun hx => ?_) (ih L' ws hs.2 (fun m hm hx => ?_) h₂)
      · have h₃ := hL n List.mem_cons_self hx
        have h₄ := svHeight_le x L'
        rw [← hL' x hx] at h₃
        refine (mul_le_mul (h₁ hx) (h₃.trans ?_) hg (Nat.cast_nonneg _)).trans_eq
          (Nat.cast_mul _ _).symm
        push_cast
        linarith
      · have h₃ : (n:ℝ) ≤ m := by exact_mod_cast hs.1 m hm
        rw [hL' x (by linarith)]
        exact hL m (List.mem_cons_of_mem _ hm) hx

private theorem svSorted_sound (ns : List ℕ) : ∀ m, svSorted ns m = true →
    (∀ n ∈ ns, m ≤ n) ∧ ns.Pairwise (· ≤ ·) := by
  induction ns with
  | nil => intro m _; simp
  | cons n ns ih =>
    intro m h
    replace h : svIf (Nat.ble m n) (svSorted ns n) false = true := h
    rw [svIf_eq, svBle_eq] at h
    simp only [decide_eq_true_eq] at h
    split_ifs at h with c
    obtain ⟨h₁, h₂⟩ := ih n h
    exact ⟨List.forall_mem_cons.2 ⟨c, fun k hk => c.trans (h₁ k hk)⟩, List.pairwise_cons.2 ⟨h₁, h₂⟩⟩

private theorem svWeights_sound {r : BoxRow} (hr : r ∈ boxRows) (x : ℝ) (ns : List ℕ) :
    SvAfter x (10^9*Real.exp (-r.params.T*r.params.B x)) ns
      (svWeights r.T r.ellLo (svSecond r) ns) := by
  induction ns with
  | nil => exact .nil
  | cons n ns ih =>
    have e : svWeights r.T r.ellLo (svSecond r) (n::ns) =
      svForce (svWeight r.T r.ellLo (svSecond r) n) fun w =>
        w :: svWeights r.T r.ellLo (svSecond r) ns := rfl
    rw [e, svForce_eq]
    exact .cons (svWeight_ge hr) ih

/-! ### The product over the primes -/

private theorem svHead_eq (l : List ℕ) : svHead l = l.getD 0 0 := by cases l <;> rfl
private theorem svTail_getD (l : List ℕ) (i : ℕ) : (svTail l).getD i 0 = l.getD (i+1) 0 := by
  cases l <;> rfl

/-- The primes of a part of the table that are at most P. -/
private def upTo (P : ℕ) (tab : List (ℕ × ℕ × ℕ)) : List ℕ := (tab.map (·.1)).filter (· ≤ P)

private theorem svLoop_sound {r : BoxRow} (hr : r ∈ boxRows)
    {TQ TH X b₀ b₁ h₀ h₁ κ gl gh C : ℕ} (hB : SvBase r.params TQ TH X b₀ b₁ h₀ h₁ κ gl gh)
    {ns : List ℕ} (hns : ns.Pairwise (· ≤ ·)) {fin : ℕ → List ℕ → ℕ → ℕ → Bool}
    (tab : List (ℕ × ℕ × ℕ)) : ∀ (ts : List ℕ) (W : ℕ) (ws : List ℕ) (z R : ℕ) (f : ℝ → ℝ),
      (∀ e ∈ tab, e ∈ svTable) → (tab.map (·.1)).Pairwise (· < ·) →
      (∀ i (hi : i < tab.length), r.tilt (tab[i].1) = (ts.getD i 0 : ℕ)/1000) →
      (∀ x, 0 < x → 0 ≤ f x ∧ f x ≤ W ∧ SvAfter x (f x) ns ws) →
      svLoop r.Ps (smallCap r.jLo 2) (smallCap r.jLo 3) (smallCap r.jLo 5) (smallCap r.jLo 7)
        (1000*r.jHi) ns (fun p L t al ah => svPrime TQ TH X b₀ b₁ h₀ h₁ κ gl gh C p L t al ah)
        fin tab ts W ws z R = true →
      ∃ (W' : ℕ) (ws' : List ℕ) (R' : ℕ),
        fin W' ws' (z*(10^9)^(upTo r.Ps tab).length) R' = true ∧
        (∀ x, 0 < x → (f x*((upTo r.Ps tab).map fun p =>
            10^9*r.params.smallFactor (r.tilt p) (r.cap p) p x).prod ≤ W' ∧
          SvAfter x (f x*((upTo r.Ps tab).map fun p =>
            10^9*r.params.smallFactor (r.tilt p) (r.cap p) p x).prod) ns ws')) ∧
        (R:ℝ) + ((upTo r.Ps tab).map fun p =>
          10^27*r.params.residual (r.tilt p) (r.cap p) p).sum ≤ R' := by
  have hE := BoxRow.valid hr
  induction tab with
  | nil =>
    intro ts W ws z R f _ _ _ hf h
    exact ⟨W, ws, R, by simpa [upTo] using (show fin W ws z R = true from h),
      fun x hx => by simpa [upTo] using (hf x hx).2, by simp [upTo]⟩
  | cons e tab ih =>
    intro ts W ws z R f htab hsort hts hf h
    rw [List.map_cons, List.pairwise_cons] at hsort
    set c₂ := smallCap r.jLo 2
    set c₃ := smallCap r.jLo 3
    set c₅ := smallCap r.jLo 5
    set c₇ := smallCap r.jLo 7
    set prime : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → SvJumps → ℕ → Bool) → Bool :=
      fun p L t al ah => svPrime TQ TH X b₀ b₁ h₀ h₁ κ gl gh C p L t al ah with hprime
    replace h : svForce e.1 (fun p => svIf (Nat.ble p r.Ps)
      (svForce (svHead ts) fun t =>
        svCap c₂ c₃ c₅ c₇ p (1000*r.jHi) e.2.2 fun al ah => prime p e.2.1 t al ah fun V L R' =>
            svForce (Nat.mul W V) fun W => svForce (Nat.mul z 1000000000) fun z =>
            svForce (Nat.add R R') fun R =>
              svLoop r.Ps c₂ c₃ c₅ c₇ (1000*r.jHi) ns prime fin tab (svTail ts) W
                (svMul ns L V ws) z R)
      (fin W ws z R)) = true := h
    rw [svForce_eq, svIf_eq, svBle_eq] at h
    simp only [decide_eq_true_eq] at h
    split_ifs at h with c
    · have he := htab e List.mem_cons_self
      have hp := svTable_prime he
      rw [svForce_eq] at h
      obtain ⟨al, ah, h, hal, hah⟩ := svCap_sound hp (svTable_end e he) h
      obtain ⟨V, L', R', h, hV, hR⟩ := svPrime_sound hE hp hB (svTable_log he).1
        (svTable_log he).2 hal hah h
      simp only [svForce_eq] at h
      have ht : (svHead ts:ℝ)/1000 = r.tilt e.1 := by
        rw [svHead_eq]; exact (hts 0 (by simp)).symm
      rw [ht] at hV hR
      have hup : upTo r.Ps (e::tab) = e.1 :: upTo r.Ps tab := by
        rw [upTo, List.map_cons, List.filter_cons_of_pos (by simpa using c)]; rfl
      set g : ℝ → ℝ := fun x => 10^9*r.params.smallFactor (r.tilt e.1) (r.cap e.1) e.1 x with hg
      have hg0 : ∀ x, 0 < x → 0 ≤ g x := fun x hx =>
        mul_nonneg (by norm_num) (zero_le_one.trans (one_le_smallFactor (θ := r.tilt) hE
          (mem_smallPrimes.2 ⟨hp, c⟩) (by unfold BoxRow.tilt; positivity) hx))
      obtain ⟨W'', ws'', R'', h₁, h₂, h₃⟩ := ih (svTail ts) _ _ _ _ (fun x => f x*g x)
        (fun e he => htab e (List.mem_cons_of_mem _ he)) hsort.2
        (fun i hi => by
          rw [svTail_getD]
          exact hts (i+1) (by simpa using hi))
        (fun x hx => by
          obtain ⟨a₁, a₂, a₃⟩ := hf x hx
          refine ⟨mul_nonneg a₁ (hg0 x hx), ?_, ?_⟩
          · refine (mul_le_mul a₂ ((hV x).trans ?_) (hg0 x hx) (Nat.cast_nonneg _)).trans_eq
              (Nat.cast_mul _ _).symm
            have := svHeight_le x L'
            push_cast
            linarith
          · exact svMul_sound (hg0 x hx) ns L' ws hns (fun _ _ _ => hV x) a₃) h
      refine ⟨W'', ws'', R'', ?_, fun x hx => ?_, ?_⟩
      · rw [hup, List.length_cons, pow_succ', ← mul_assoc]
        exact h₁
      · have := h₂ x hx
        rw [hup, List.map_cons, List.prod_cons, ← mul_assoc]
        exact this
      · rw [hup, List.map_cons, List.sum_cons]
        refine le_trans ?_ h₃
        change _ ≤ ((R+R' : ℕ):ℝ)+_
        rw [Nat.cast_add]
        linarith
    · have hup : upTo r.Ps (e::tab) = [] := by
        rw [upTo, List.filter_eq_nil_iff]
        intro p hp
        rw [List.map_cons, List.mem_cons] at hp
        rcases hp with rfl|hp
        · simpa using c
        · have := hsort.1 p hp
          simp only [decide_eq_true_eq]; omega
      exact ⟨W, ws, R, by simpa [hup] using h, fun x hx => by simpa [hup] using (hf x hx).2,
        by simp [hup]⟩

private theorem upTo_table {r : BoxRow} (hr : r ∈ boxRows) :
    (upTo r.Ps svTable).Nodup ∧ (upTo r.Ps svTable).toFinset = r.params.smallPrimes := by
  constructor
  · exact (svTable_sorted.imp fun h => h.ne).filter _
  · ext p
    have hP := (boxRows_tilts r hr).1
    rw [List.mem_toFinset, upTo, svTable_primes, List.mem_filter, mem_smallPrimes,
      decide_eq_true_eq]
    change _ ∧ _ ↔ _ ∧ p ≤ r.Ps
    exact and_congr_left fun h => mem_rowPrimes p (h.trans hP)

private theorem tilt_table (r : BoxRow) (i : ℕ) (hi : i < svTable.length) :
    r.tilt (svTable[i].1) = (r.theta.getD i 0 : ℕ)/1000 := by
  have h : ∀ i (hi : i < svTable.length), rowPrimes.idxOf (svTable[i].1) = i := by decide +kernel
  rw [BoxRow.tilt, h i hi]

/-! ### One row -/

private theorem pow_form (m a b : ℕ) : 10^m*a^b = Nat.mul (Nat.pow 10 m) (Nat.pow a b) := rfl

private theorem svRow_unfold {r : BoxRow} {C ly : ℕ} {ns vs : List ℕ}
    (h : svRow r C ly ns vs = true) {β gl gh b₀ b₁ P m : ℕ}
    (hβ : β = svB r.ellLo (svSecond r) (19*r.Y))
    (hgl : gl = 10000000000000000000*r.d0/(1000000000*r.lam+1000*(β+1)))
    (hgh : gh = 10000000000000000000*r.d0/(1000000000*r.lam+1000*β)+1)
    (hb₀ : b₀ = 1000000000*r.T-(gh*(ly+300)/1000000000+1))
    (hb₁ : b₁ = 1000000000*r.T-gl*ly/1000000000)
    (hm : m = 700) (hP : P = Nat.mul (Nat.pow 10 m) (Nat.pow (19*r.Y) (r.d0-100))) :
    svUp ly ≤ 1000000000*r.Y ∧ 1000000000*r.Y ≤ svLo (ly+300) ∧ svSorted ns 0 = true ∧
      svCaps r.jLo (fun c₂ c₃ c₅ c₇ => svLoop r.Ps c₂ c₃ c₅ c₇ (1000*r.jHi) ns
        (fun p L t al ah => svPrime (1000000000*r.T) (500000000*r.T) (1000000*(r.T*r.xi)) b₀ b₁
          (b₀/2) (b₁/2+1) (gh*744440675/1000000000+1) gl gh C p L t al ah)
        (fun W ws z R => svIf (Nat.ble (1000000*R)
            ((svCert scalarCert (r.line-1)).2*1000000000000000000000000000))
          (svAbel (19*r.Y) (r.d0-100) r.d0 P
            (19*r.Y*r.d0*1000000000/(10*(r.d0-100))+1) z ns vs ws W 0) false)
        svTable r.theta 1000000000 (svWeights r.T r.ellLo (svSecond r) ns)
        ((svCert scalarCert (r.line-1)).1*1000000000000000000) 0) = true := by
  have h' : svIf (Nat.ble (svUp ly) (1000000000*r.Y)) (svIf (Nat.ble (1000000000*r.Y)
      (svLo (ly+300))) (svIf (svSorted ns 0) (svCaps r.jLo (fun c₂ c₃ c₅ c₇ =>
        svLoop r.Ps c₂ c₃ c₅ c₇ (1000*r.jHi) ns
        (fun p L t al ah => svPrime (1000000000*r.T) (500000000*r.T) (1000000*(r.T*r.xi)) b₀ b₁
          (b₀/2) (b₁/2+1) (gh*744440675/1000000000+1) gl gh C p L t al ah)
        (fun W ws z R => svIf (Nat.ble (1000000*R)
            ((svCert scalarCert (r.line-1)).2*1000000000000000000000000000))
          (svAbel (19*r.Y) (r.d0-100) r.d0 P
            (19*r.Y*r.d0*1000000000/(10*(r.d0-100))+1) z ns vs ws W 0) false)
        svTable r.theta 1000000000 (svWeights r.T r.ellLo (svSecond r) ns)
        ((svCert scalarCert (r.line-1)).1*1000000000000000000) 0)) false) false) false = true := by
    rw [← h, hP, hb₀, hb₁, hgl, hgh, hβ]
    unfold svRow svSecond
    simp only [svForce_eq, svMin_eq]
    rw [← hm]
    rfl
  simp only [svIf_eq, svBle_eq, decide_eq_true_eq] at h' ⊢
  split_ifs at h' with c₁ c₂ c₃
  exact ⟨c₁, c₂, c₃, h'⟩

/-- Soundness of the check of one row. -/
theorem svRow_sound {r : BoxRow} (hr : r ∈ boxRows) {C ly : ℕ} {ns vs : List ℕ}
    (h : svRow r C ly ns vs = true) : r.VolumeOK := by
  have hE := BoxRow.valid hr
  obtain ⟨m, hm⟩ : ∃ m, m = 700 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 10^m*(19*r.Y)^(r.d0-100) := ⟨_, rfl⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := svRow_unfold h rfl rfl rfl rfl rfl hm (hP.trans (pow_form _ _ _))
  obtain ⟨hgl, hgh⟩ := svGam hr rfl
  have hB := svBase_row hr h₁ h₂ hgl hgh rfl rfl
  have hT : (0:ℝ) ≤ r.params.T := hE.T_pos.le
  obtain ⟨W, ws, R, hfin, hW, hR⟩ := svLoop_sound hr hB (svSorted_sound ns 0 h₃).2 svTable
    r.theta _ _ _ _ (fun x => 10^9*Real.exp (-r.params.T*r.params.B x)) (fun _ h => h)
    svTable_sorted (tilt_table r) (fun x _ => ⟨by positivity, by
      have : Real.exp (-r.params.T*r.params.B x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg hT (B_nonneg r.params x)
        linarith
      push_cast
      linarith, svWeights_sound hr x ns⟩) (svCaps_sound h₄)
  obtain ⟨hn, hS⟩ := upTo_table hr
  rw [svIf_eq, svBle_eq] at hfin
  simp only [decide_eq_true_eq] at hfin
  split_ifs at hfin with c
  have hcert : svCert scalarCert (r.line-1) = r.cert := svCert_eq _ _
  rw [hcert] at c hfin
  constructor
  · set k := (upTo r.Ps svTable).length with hk
    have hd : 100 < r.d0 := (boxRows_valid r hr).1.2.2.2.1
    have hd' : ((r.d0-100 : ℕ):ℝ) = r.d0-100 := by rw [Nat.cast_sub hd.le]; norm_num
    have hd0 : (0:ℝ) < r.d0-100 := by
      have : (100:ℝ) < r.d0 := by exact_mod_cast hd
      linarith
    have hx : r.params.x0 = ((19*r.Y : ℕ):ℝ)/10 := by
      simp only [EulerParams.x0, BoxRow.params]; push_cast; ring
    have hA := svAbel_sound hE hx (d := r.d0) rfl (by omega) (by rw [hP, hm]) (by
      refine le_trans (le_of_eq ?_) (sv_le_div _ _)
      rw [hx]
      change 10^9*(((19*r.Y : ℕ):ℝ)/10*((r.d0:ℝ)/100)/((r.d0:ℝ)/100-1)) = _
      rw [show (r.d0:ℝ)/100-1 = (r.d0-100)/100 by ring]
      push_cast
      rw [hd']
      field_simp
      ring) ns vs ws W 0 hfin
    have hprod : ∀ x, ((upTo r.Ps svTable).map fun p =>
        10^9*r.params.smallFactor (r.tilt p) (r.cap p) p x).prod =
        (10^9)^k*∏ p ∈ r.params.smallPrimes, r.params.smallFactor (r.tilt p) (r.cap p) p x := by
      intro x
      rw [← hS, List.prod_toFinset _ hn, List.prod_map_mul, List.map_const', List.prod_replicate]
    have hcongr : ∀ x, Real.exp (-r.params.d0*r.params.L x)*
        (10^9*Real.exp (-r.params.T*r.params.B x)*((upTo r.Ps svTable).map fun p =>
          10^9*r.params.smallFactor (r.tilt p) (r.cap p) p x).prod) =
        10^9*(10^9)^k*(r.params.spatial x*
          ∏ p ∈ r.params.smallPrimes, r.params.smallFactor (r.tilt p) (r.cap p) p x) := by
      intro x
      rw [hprod, EulerParams.spatial, sub_eq_add_neg, Real.exp_add, ← neg_mul r.params.T]
      ring
    have hint := (integrableOn_volume hE (θ := r.tilt) fun p _ => by
      unfold BoxRow.tilt; positivity).const_mul (10^9*(10^9)^k)
    have hI := svTotal_ge hE (f := fun x => 10^9*Real.exp (-r.params.T*r.params.B x)*
      ((upTo r.Ps svTable).map fun p =>
        10^9*r.params.smallFactor (r.tilt p) (r.cap p) p x).prod)
      (by simp only [hcongr]; exact hint) hW
    simp only [hcongr] at hI
    rw [integral_const_mul] at hI
    change 10^9*(10^9)^k*r.params.volume r.tilt r.cap ≤ _ at hI
    have hk0 : (0:ℝ) < (10^9)^k := by positivity
    push_cast at hA
    rw [show (1000000000:ℝ) = 10^9 by norm_num] at hA
    have hfinal : ((10:ℝ)^9)^k*r.params.volume r.tilt r.cap ≤
        (10^9)^k*((r.cert.1:ℝ)/1000000) := by
      generalize ((10:ℝ)^9)^k = K at hA hI ⊢
      linarith
    exact le_of_mul_le_mul_left hfinal hk0
  · have c' : (1000000:ℝ)*R ≤ r.cert.2*1000000000000000000000000000 := by exact_mod_cast c
    rw [Nat.cast_zero, zero_add, List.sum_map_mul_left, ← List.sum_toFinset _ hn, hS] at hR
    change 10^27*r.residualSum ≤ _ at hR
    linarith

/-- Soundness of the check of a list of rows. -/
theorem svAll_sound (l : List BoxRow) : ∀ hs, (∀ r ∈ l, r ∈ boxRows) → svAll l hs = true →
    ∀ r ∈ l, ¬ r.Excluded → r.VolumeOK := by
  induction l with
  | nil => intro _ _ _ r hr; cases hr
  | cons r l ih =>
    intro hs hl h
    cases hs with
    | nil => exact absurd (show false = true from h) Bool.false_ne_true
    | cons t hs =>
      replace h : svIf (svIf (Nat.ble r.sLo r.sHi) (svRow r t.C t.ly t.ns t.vs) true)
        (svAll l hs) false = true := h
      rw [svIf_eq, svIf_eq, svBle_eq] at h
      simp only [decide_eq_true_eq] at h
      rw [List.forall_mem_cons] at hl ⊢
      split_ifs at h with c₁ c₂
      · exact ⟨fun _ => svRow_sound hl.1 c₂, ih hs hl.2 h⟩
      · exact ⟨fun hx => absurd (not_le.1 c₁) hx, ih hs hl.2 h⟩

theorem SvCheck.sound {l : List BoxRow} {a b c : List SvHint} (h : SvCheck l a b c)
    (hl : ∀ r ∈ l, r ∈ boxRows) {r : BoxRow} (hr : r ∈ l) (hx : ¬ r.Excluded) : r.VolumeOK := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have e : l = l.take 20 ++ ((l.drop 20).take 20 ++ l.drop 40) := by
    rw [← List.drop_drop (i := 20) (j := 20), List.take_append_drop, List.take_append_drop]
  rw [e] at hl hr
  simp only [List.mem_append] at hl hr
  rcases hr with hr|hr|hr
  · exact svAll_sound _ _ (fun r h => hl r (.inl h)) h₁ r hr hx
  · exact svAll_sound _ _ (fun r h => hl r (.inr (.inl h))) h₂ r hr hx
  · exact svAll_sound _ _ (fun r h => hl r (.inr (.inr h))) h₃ r hr hx

end LonelyRunner.Gain55
