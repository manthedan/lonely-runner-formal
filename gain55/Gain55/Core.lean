module

public import Gain55.Merge

@[expose] public section

/-!
From the translation estimate to the common divisor and the charge cap (11).
-/

open MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V B : Finset ℕ}

theorem unique_identity (hn : 1 ≤ n) (hv : posSpeeds V) (h : B ⊆ V) :
    av (cov n V - cov n B) - av (multi n V * (cov n V - cov n B)) =
    fracN n V - fracN n B - (charge n V V - charge n V B) := by
  have he : (cov n V - cov n B) - multi n V * (cov n V - cov n B) =
      X n V - X n B - (X n V - X n B) * multi n V := by
    apply SimpleFunc.ext
    intro t
    simp only [mul_apply, sub_apply, cov_apply]
    have ht := X_mono n h t
    rcases multi_cases n V t with ⟨h1,h2⟩|⟨h1,h2⟩|⟨_,h2⟩
    · rw [h2, min_eq_right (by linarith),min_eq_right (by linarith),zero_mul,mul_zero]
    · rw [h2, min_eq_right (by linarith),min_eq_right (by linarith),zero_mul,mul_zero]
    · rw [h2,one_mul,mul_one,sub_self,sub_self]
  have hp : posSpeeds B := fun v hv' => hv v (h hv')
  rw [← map_sub, he, sub_mul, map_sub, map_sub, map_sub, av_X hn hv, av_X hn hp]
  rfl

theorem Almost.joint_charge (H : Almost n V) (h : JointBudget n V V B) :
    charge n V B ≤ 0.110001 - J n V - 0.874 * (fracN n V - fracN n B) := by
  obtain ⟨hs, F, _, horth, henergy, hcost⟩ := h
  have hzero := horth 1 (fun _ _ _ => rfl)
  rw [one_mul] at hzero
  have hy : av ((1 - cov n V) * F) ≤
      av ((1/10000000 : ℝ) • (F*F) + (2500000 : ℝ) • (1 - cov n V)) := by
    apply av_mono
    intro t
    simp only [mul_apply, add_apply, sub_apply,
      smul_apply, smul_eq_mul, one_sf]
    rcases cov_int n V t with h | h
    · rw [h]; nlinarith [sq_nonneg (F t - 5000000)]
    · rw [h]; nlinarith [sq_nonneg (F t)]
  rw [sub_mul, one_mul, map_sub, hzero, map_add, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul, map_sub, av_one, av_cov H.one H.pos] at hy
  have hdiff : av (cov n V - cov n B) ≤ 1 := by
    rw [map_sub,av_cov H.one H.pos]
    have hb := av_nn (F:=cov n B) (fun t => le_min zero_le_one (X_nn n B t))
    linarith [show 0 ≤ holes n V from measureReal_nonneg]
  linarith [H.charge_bound,H.loss,unique_identity H.one H.pos hs]

structure Core (n : ℝ) (V : Finset ℕ) (G : ℕ) : Prop where
  pos : 0 < G
  cost : charge n V (mult G V) ≤ 0.110001 - J n V - 0.874 * fracN n (exc G V)
  small : fracN n (exc G V) < 0.126
  maximal : ∀ p : ℕ, p.Prime → ∃ k : ℕ, p^k ∣ G ∧ fracN n (exc (p^k) V) ≤ 0.063 ∧
    0.063 < fracN n (exc (p^(k+1)) V)

private theorem large_exc {V : Finset ℕ} {n : ℝ} {Q : ℕ}
    (hp : posSpeeds V)
    (hQ : (∑ v ∈ V, v) < Q) : fracN n (exc Q V) = fracN n V := by
  have he : exc Q V = V := by
    apply Finset.filter_true_of_mem
    intro v hv hd
    exact (not_le.mpr hQ) ((Nat.le_of_dvd (hp v hv) hd).trans
      (Finset.single_le_sum (f := fun v => v) (fun _ _ => Nat.zero_le _) hv))
  rw [he]

theorem Almost.core (H : Almost n V) : ∃ G : ℕ, Core n V G := by
  have hn := H.one
  have hv := H.pos
  have hmin := H.mass
  classical
  let M := ∑ v ∈ V, v
  let Qs := (Finset.range (M+1)).filter (admissible n V)
  let G := Qs.lcm id
  have hq (Q) (h : Q ∈ Qs) : admissible n V Q := (Finset.mem_filter.mp h).2
  have he : retain V Qs = mult G V := by
    ext v; simp [retain, mult, G, Finset.lcm_dvd_iff]
  have hb := H.joint_charge (joint_retain hn hv H.shift_bound hq (Finset.Subset.refl V))
  rw [he, ← split_frac n G V] at hb
  rw [add_sub_cancel_left] at hb
  refine ⟨G, ?_, hb, ?_, ?_⟩
  · apply Nat.pos_of_ne_zero
    refine Finset.lcm_ne_zero_iff.mpr ?_
    intro Q hQ
    obtain ⟨p,h,hp,_,rfl⟩ := (hq Q hQ).1
    exact pow_ne_zero h hp.ne_zero
  · linarith [charge_nn n V (mult G V), H.J_bounds.1]
  · intro p hp
    let T := fun h : ℕ => fracN n (exc (p^h) V) ≤ 0.063
    let k := Nat.findGreatest T M
    have h0 : T 0 := by
      have hz : exc (p^0) V = ∅ := by ext; simp [exc]
      unfold T; rw [hz]; norm_num [fracN]
    have hk : T k := Nat.findGreatest_spec (Nat.zero_le M) h0
    have hkM : p^k ≤ M := by
      by_contra! h
      have hf := large_exc (n:=n) hv h
      unfold T at hk
      rw [hf] at hk
      linarith only [hk,hmin]
    have hkg : p^k ∣ G := by
      by_cases h : k = 0
      · simp [h]
      have he : admissible n V (p^k) := ⟨⟨p,k,hp,Nat.pos_of_ne_zero h,rfl⟩,hk⟩
      have hm : p^k ∈ Qs := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkM), he⟩
      exact Finset.dvd_lcm (f := id) hm
    have hnext : ¬ T (k+1) := by
      by_cases h : k+1 ≤ M
      · exact Nat.findGreatest_is_greatest (show k < k+1 from Nat.lt_succ_self _) h
      have hm : M < p^(k+1) := (lt_of_not_ge h).trans (Nat.lt_pow_self hp.one_lt)
      unfold T
      rw [large_exc (n:=n) hv hm]
      linarith only [hmin]
    exact ⟨k, hkg, hk, lt_of_not_ge hnext⟩

theorem Almost.dichotomy (H : Almost n V) {p h : ℕ} (hp : p.Prime) (hh : 0 < h) :
    fracN n (exc (p^h) V) ≤ 0.063 ∨ fracN n (mult (p^h) V) < 1/(p:ℝ) + 0.118 := by
  have hn := H.one
  have hv := H.pos
  have hc := H.mass
  have hD := H.loss
  have hsh := H.shift_bound
  let W := exc (p^h) V
  have hW (v) (hw : v ∈ W) : 0 < v ∧ ¬ p^h ∣ v := by
    exact ⟨hv v (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2⟩
  obtain ⟨z, hz, hupper⟩ := choose_coarse hsh hp hh hW hW
  have hlow := lower_shift (w := fun _ => 1) hn hv (Finset.Subset.refl (exc (p^h) V))
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) hz
  rw [mass_one, WX_one] at hlow
  let a := fracN n W
  let c := 1+1/((p:ℝ)-1)
  have hineq : a - 0.055001 ≤ c * a * a := by
    change a ≤ av (X n W * shift z (X n W)) + excess n V + holes n V at hlow
    rw [excess_formula hn hv] at hlow
    change av (X n W * shift z (X n W)) ≤ c * a * a at hupper
    linarith
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : 0 < (p:ℝ)-1 := by linarith
  have hp0 : 0 < (p:ℝ) := by linarith
  have hh1 : c * (1-1/(p:ℝ)) = 1 := by
    unfold c; field_simp; ring
  have hc2 : c ≤ 2 := prime_bound hp
  have hc0 : 0 < c := by unfold c; positivity
  have he := split_frac n (p^h) V
  by_cases h : a ≤ 0.063
  · exact Or.inl h
  right
  by_contra! hq
  have ht : 0 ≤ 1-1/(p:ℝ)-0.063-a := by
    change fracN n (mult _ V) + a = fracN n V at he
    linarith
  have hs := mul_nonneg hc0.le (mul_nonneg (sub_pos.mpr (lt_of_not_ge h)).le ht)
  nlinarith only [hs, hineq, hc2, hh1, congrArg (fun x : ℝ => a*x) hh1]

end LonelyRunner.Gain55
