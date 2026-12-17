module

public import Gain55.ScalarLocalPrime

@[expose] public section

/-!
From a verified row to the comparison of Section 8. On each step the sum over the primes above P_s
is at most the sum over the blocks, and s log(Z/s) is at most its tangent at the middle M of the
step. Both sides are then linear between the ends of the step.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55.ScalarLocal

/-- What the table must satisfy: each block is correct, and together they contain every prime
from 61 to 2048. -/
structure TableOK (tbl : List Block) : Prop where
  block : ∀ b ∈ tbl, BlockOK b
  prime : ∀ p, p.Prime → 59 < p → p ≤ 2048 → ∃ b ∈ tbl, p ∈ b.ps

/-- The comparison of a row at the mass x/10⁶. -/
def CompareAt (r : BoxRow) (x : ℝ) : Prop := ∃ ω : ℕ → ℝ,
  (∀ p ∈ r.largePrimes, r.params.OmegaLe (r.cap p) (x/1000000) p (ω p)) ∧
  x/1000000*(Real.log (r.cert.1/1000000/(x/1000000)) - r.params.T*r.params.lam) +
    r.cert.2/1000000 + ∑ p ∈ r.largePrimes, ω p + 0.0173 < r.params.T*(r.b0/1000000)

/- The exponent n is a variable here, since the kernel must not unfold the power 4096. -/
private theorem log_quot_le {Z M k : ℕ} (n : ℕ) (hn : 0 < n) (hZ : 0 < Z)
    (h : logE n Z M k = true) :
    0 < M ∧ Real.log (Z/M) ≤ k/n*0.6931471808 := by
  have h : Z^n ≤ 2^k*M^n := Nat.le_of_ble_eq_true h
  have hM : 0 < M := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, zero_pow hn.ne', mul_zero] at h
    exact absurd (pow_pos hZ n) (by omega)
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  refine ⟨hM, rows_log_le (by positivity) hn ?_⟩
  rw [div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast h

private theorem mix_add (u v : ℝ) (a b c d : ℕ) :
    mix u v (a+c) (b+d) = mix u v a b + mix u v c d := by
  unfold mix; push_cast; ring

/-- The sum over the primes above P_s is at most the sum over the blocks. -/
private theorem sum_le_blocks {Q : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, Q < p) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (W₀ W₁ : Block → ℕ) (tbl : List Block)
    (h : ∀ b ∈ tbl, BlockOK b) :
    ∑ p ∈ S, (tbl.map fun b => if p ∈ b.ps then mix u v (W₀ b) (W₁ b) else 0).sum ≤
      mix u v (tbl.map fun b => if b.q ≤ Q then 0 else b.n*W₀ b).sum
        (tbl.map fun b => if b.q ≤ Q then 0 else b.n*W₁ b).sum := by
  induction tbl with
  | nil => simp [mix]
  | cons b tbl ih =>
    simp only [List.map_cons, List.sum_cons, sum_add_distrib, mix_add]
    refine add_le_add ?_ (ih fun d hd => h d (List.mem_cons_of_mem _ hd))
    have hb := h b List.mem_cons_self
    have hW : 0 ≤ mix u v (W₀ b) (W₁ b) := by unfold mix; positivity
    by_cases hq : b.q ≤ Q
    · rw [ite_eq_left hq, ite_eq_left hq]
      refine le_trans (le_of_eq (sum_eq_zero fun p hp => ite_eq_right fun hpb => ?_))
        (by simp [mix])
      have := hS p hp
      have := (hb.mem p hpb).2
      omega
    · rw [ite_eq_right hq, ite_eq_right hq, ← sum_filter, sum_const, nsmul_eq_mul]
      have hc : #{p ∈ S | p ∈ b.ps} ≤ b.n := by
        refine (card_le_card (t := b.ps.toFinset) fun p hp => ?_).trans
          ((List.toFinset_card_le _).trans hb.card)
        exact List.mem_toFinset.2 (mem_filter.1 hp).2
      have hc' : (#{p ∈ S | p ∈ b.ps} : ℝ) ≤ b.n := by exact_mod_cast hc
      refine (mul_le_mul_of_nonneg_right hc' hW).trans (le_of_eq ?_)
      unfold mix
      push_cast
      ring

private theorem weights {S₀ S₁ x : ℝ} (hx : x ∈ Set.Icc S₀ S₁) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v = 1 ∧ x = u*S₀+v*S₁ := by
  rcases (hx.1.trans hx.2).eq_or_lt with h | h
  · exact ⟨1, 0, by norm_num, le_rfl, by norm_num, by linarith [hx.1, hx.2]⟩
  · have h' : 0 < S₁-S₀ := by linarith
    refine ⟨(S₁-x)/(S₁-S₀), (x-S₀)/(S₁-S₀), div_nonneg (by linarith [hx.2]) h'.le,
      div_nonneg (by linarith [hx.1]) h'.le, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring

variable {r : BoxRow} {X g : ℕ} {tbl : List Block}

/-- The comparison on one verified step. -/
theorem compareAt_of_step (hr : r ∈ boxRows) (hX : ExpOK X) (ht : TableOK tbl)
    (hg : r.params.gam ≤ g/1000000000) (hPs : 59 ≤ r.Ps) (hZ : 0 < r.cert.1) {S₀ : ℕ} {t : Step}
    (h : StepOK tbl (rowPar X g r) r.cert.1 r.cert.2 (r.T*r.b0*1000000000)
      ((1000+r.T*r.lam)*1000000) S₀ t) {x : ℝ} (hx : x ∈ Set.Icc (S₀:ℝ) t.S) (hx0 : 0 < x) :
    CompareAt r x := by
  obtain ⟨u, v, hu, hv, huv, hxuv⟩ := weights hx
  obtain ⟨hM, hlog⟩ := log_quot_le 4096 (by norm_num) hZ h.log_le
  have hlarge : ∀ p ∈ r.largePrimes, p.Prime ∧ r.Ps < p ∧ p ≤ 2048 := by
    intro p hp
    have h₁ := mem_filter.1 hp
    exact ⟨h₁.2, (mem_Ioc.1 h₁.1).1, (mem_Ioc.1 h₁.1).2⟩
  let W (S : ℕ) (b : Block) : ℕ :=
    blockN (rowPar X g r) S t.K t.a (digitE (rowPar X g r).X t.a) t.A b
  let ω (p : ℕ) : ℝ :=
    (tbl.map fun b => if p ∈ b.ps then mix u v (W S₀ b) (W t.S b) else 0).sum
  refine ⟨ω, ?_, ?_⟩
  · intro p hp
    obtain ⟨h₁, h₂, h₃⟩ := hlarge p hp
    obtain ⟨b, hb, hpb⟩ := ht.prime p h₁ (by omega) h₃
    have hbok := ht.block b hb
    obtain ⟨h₄, h₅⟩ := h.blocks b hb (h₂.trans_le (hbok.mem p hpb).2)
    intro q hq
    obtain ⟨θ, hθ, h₆⟩ := omegaLe_blockN hr hbok hX hg h₁ hpb h₄ h₅ hu hv huv hxuv
      h.K_le h.a_le (A := t.A) q hq
    refine ⟨θ, hθ, h₆.trans ?_⟩
    refine le_trans (le_of_eq (ite_eq_left hpb).symm) (List.single_le_sum ?_ _
      (List.mem_map_of_mem (f := fun b => if p ∈ b.ps then mix u v (W S₀ b) (W t.S b) else 0) hb))
    intro y hy
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 hy
    split_ifs
    · unfold mix; positivity
    · exact le_rfl
  · have hsum := sum_le_blocks (Q := r.Ps) (fun p hp => (hlarge p hp).2.1) hu hv (W S₀) (W t.S)
      tbl ht.block
    have h₀ := h.left
    have h₁ := h.right
    change ∑ p ∈ r.largePrimes, ω p ≤ mix u v
      (sumN (rowPar X g r) S₀ t.K t.a (digitE (rowPar X g r).X t.a) t.A tbl)
      (sumN (rowPar X g r) t.S t.K t.a (digitE (rowPar X g r).X t.a) t.A tbl) at hsum
    unfold FinalN at h₀ h₁
    generalize sumN (rowPar X g r) S₀ t.K t.a (digitE (rowPar X g r).X t.a) t.A tbl = w₀ at *
    generalize sumN (rowPar X g r) t.S t.K t.a (digitE (rowPar X g r).X t.a) t.A tbl = w₁ at *
    generalize ∑ p ∈ r.largePrimes, ω p = σ at *
    generalize (S₀+t.S)/2 = M at *
    have hL : Real.log (r.cert.1/M) ≤
        ((t.k*6931471808/40960+1 : ℕ):ℝ)/1000000000 := by
      refine hlog.trans ?_
      have h₂ : ((t.k*6931471808 : ℕ):ℝ) < 40960*((t.k*6931471808/40960+1 : ℕ):ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ (t.k*6931471808) (b := 40960) (by norm_num)
      generalize t.k*6931471808/40960+1 = l at h₂ ⊢
      push_cast at h₂ ⊢
      linarith
    generalize t.k*6931471808/40960+1 = L at *
    have hM' : (0:ℝ) < M := by exact_mod_cast hM
    have hZ' : (0:ℝ) < r.cert.1 := by exact_mod_cast hZ
    have hquot : (r.cert.1:ℝ)/1000000/(x/1000000) = r.cert.1/M*(M/x) := by field_simp
    have htan : x*Real.log ((r.cert.1:ℝ)/1000000/(x/1000000)) ≤ x*(L/1000000000) - x + M := by
      rw [hquot, Real.log_mul (by positivity) (by positivity)]
      have h₂ := Real.log_le_sub_one_of_pos (show 0 < (M:ℝ)/x by positivity)
      have h₃ := mul_le_mul_of_nonneg_left (add_le_add hL h₂) hx0.le
      refine h₃.trans (le_of_eq ?_)
      field_simp
      ring
    have h₀' : (((S₀*L+((M+r.cert.2)*1000000000+17300000000000))*1000000+w₀ : ℕ):ℝ) <
        (((r.T*r.b0*1000000000+S₀*((1000+r.T*r.lam)*1000000))*1000000 : ℕ):ℝ) := by
      exact_mod_cast h₀
    have h₁' : (((t.S*L+((M+r.cert.2)*1000000000+17300000000000))*1000000+w₁ : ℕ):ℝ) <
        (((r.T*r.b0*1000000000+t.S*((1000+r.T*r.lam)*1000000))*1000000 : ℕ):ℝ) := by
      exact_mod_cast h₁
    push_cast at h₀' h₁'
    have hT : r.params.T = r.T := rfl
    have hlam : r.params.lam = r.lam/1000 := rfl
    rw [hT, hlam]
    generalize Real.log ((r.cert.1:ℝ)/1000000/(x/1000000)) = y at *
    have hcomb : (x*L+((M+r.cert.2)*1000000000+17300000000000))*1000000+(u*w₀+v*w₁) <
        ((r.T:ℝ)*r.b0*1000000000+x*((1000+r.T*r.lam)*1000000))*1000000 := by
      obtain rfl : u = 1-v := by linarith
      rcases hv.eq_or_lt with h0 | h0
      · rw [← h0] at hxuv ⊢
        rw [hxuv]
        linarith
      · have h₂ := mul_lt_mul_of_pos_left h₁' h0
        have h₃ := mul_le_mul_of_nonneg_left h₀'.le hu
        rw [hxuv]
        linarith
    have hσ : σ*1000000000000000000000 ≤ u*w₀+v*w₁ := by
      unfold mix at hsum
      rwa [le_div_iff₀ (by norm_num)] at hsum
    linarith

/-- A verified row satisfies the second half of the numerical comparison. -/
theorem localOK_of_rowE (hr : r ∈ boxRows) (hX : ExpOK X) (ht : TableOK tbl)
    (hg : r.params.gam ≤ g/1000000000) (hPs : 59 ≤ r.Ps) (hZ : 0 < r.cert.1) (hs : 0 < r.sLo)
    {l : List Step} (hl : l ≠ []) (h : rowE X tbl r g l = true) : r.LocalOK := by
  intro s hs'
  have hs0 : (0:ℝ) < r.sLo := by exact_mod_cast hs
  have key := rowE_spec (p := fun x => 0 < x → CompareAt r x) hl h
    (fun S₀ t ht' x hx hx0 => compareAt_of_step hr hX ht hg hPs hZ ht' hx hx0)
    (s*1000000) ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ (by linarith [hs'.1])
  obtain ⟨ω, h₁, h₂⟩ := key
  rw [mul_div_cancel_right₀ _ (by norm_num)] at h₁ h₂
  exact ⟨ω, h₁, h₂⟩

end LonelyRunner.Gain55.ScalarLocal
