module

public import Gain55.ScalarLocalSpec

@[expose] public section

/-!
Soundness of the functions of ScalarLocalSpec at one prime. From the data of a block at its first
prime p the integers bound the cap, G_{p1} and log V_p at every prime of the block. The bound on
Ω_p(s) is convex in s on a step, so its values at both ends bound it in between.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55.ScalarLocal

/-! ### Elementary bounds -/

/-- The bound log(1+x) ≤ x(6+x)/(6+4x) for x ≥ 0. -/
theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) : Real.log (1+x) ≤ x*(6+x)/(6+4*x) := by
  have hd : ∀ y ∈ Set.Ici (0:ℝ), HasDerivAt (fun y => y*(6+y)/(6+4*y) - Real.log (1+y))
      (((6+2*y)*(6+4*y) - y*(6+y)*4)/(6+4*y)^2 - 1/(1+y)) y := by
    intro y hy
    have hy : 0 ≤ y := hy
    have h₁ : HasDerivAt (fun y : ℝ => y*(6+y)) (6+2*y) y :=
      ((hasDerivAt_id' y).mul ((hasDerivAt_id' y).const_add 6)).congr_deriv (by ring)
    have h₂ : HasDerivAt (fun y : ℝ => 6+4*y) 4 y :=
      (((hasDerivAt_id' y).const_mul 4).const_add 6).congr_deriv (by ring)
    have h₃ := ((hasDerivAt_id' y).const_add 1).log (by positivity)
    exact (h₁.div h₂ (by positivity)).sub h₃
  have hm : MonotoneOn (fun y => y*(6+y)/(6+4*y) - Real.log (1+y)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt) ?_
    intro y hy
    have hy' : 0 ≤ y := interior_subset hy
    rw [(hd y hy').deriv, div_sub_div _ _ (by positivity) (by positivity)]
    refine div_nonneg ?_ (by positivity)
    have : 0 ≤ 4*y^3 := by positivity
    linarith
  have h := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  norm_num at h
  exact h

/-- The line of index i plus the quadratic term: g q² - q i/16 + s l. -/
def lineVal (g s l : ℝ) (i : ℕ) (q : ℝ) : ℝ := g*q^2 - q*(i/16) + s*l

private theorem lineVal_le {g s l ω q₀ q₁ q : ℝ} {i : ℕ} (hg : 0 ≤ g)
    (hq : q ∈ Set.Icc q₀ q₁) (h0 : lineVal g s l i q₀ ≤ ω) (h1 : lineVal g s l i q₁ ≤ ω) :
    lineVal g s l i q ≤ ω := by
  unfold lineVal at *
  rcases (hq.1.trans hq.2).eq_or_lt with h|h
  · obtain rfl : q = q₀ := le_antisymm (h ▸ hq.2) hq.1
    exact h0
  · have hq0 := sub_nonneg.2 hq.1
    have hq1 := sub_nonneg.2 hq.2
    refine le_of_mul_le_mul_left ?_ (sub_pos.2 h)
    have h2 := mul_le_mul_of_nonneg_left h0 hq1
    have h3 := mul_le_mul_of_nonneg_left h1 hq0
    have h4 := mul_nonneg (mul_nonneg hg (mul_nonneg hq0 hq1)) (sub_pos.2 h).le
    linarith

/-! ### Rounding -/

private theorem le_div_add_one (a : ℕ) {b : ℕ} (hb : 0 < b) : (a:ℝ) ≤ b*((a/b+1 : ℕ):ℝ) := by
  exact_mod_cast (Nat.lt_mul_div_succ a hb).le

private theorem sub_le_cast_sub (a b : ℕ) : (a:ℝ) - b ≤ ((a-b : ℕ):ℝ) := by
  have : a ≤ a-b+b := by omega
  have : (a:ℝ) ≤ ((a-b : ℕ):ℝ) + b := by exact_mod_cast this
  linarith

/-! ### The breakpoints of one prime -/

/-- The bound between the two ends of a step, in units of 1. -/
def mix (a b : ℝ) (u v : ℕ) : ℝ := (a*u+b*v)/1000000000000000000000

private theorem mix_mono {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {u v u' v' : ℕ} (hu : u ≤ u')
    (hv : v ≤ v') : mix a b u v ≤ mix a b u' v' := by
  have hu' : (u:ℝ) ≤ u' := by exact_mod_cast hu
  have hv' : (v:ℝ) ≤ v' := by exact_mod_cast hv
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hu' ha)
    (mul_le_mul_of_nonneg_left hv' hb)) (by norm_num)

section tail
variable {a b x : ℝ} {S₀ S₁ : ℕ}

private theorem cross_sound (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hx : x = a*S₀+b*S₁)
    (G i l j l' : ℕ) :
    lineVal (G/1000000000) (x/1000000) (l/1000000000) i
      (x/1000000*(crossU i l j l'/1000000000)) ≤
        mix a b (crossN G S₀ i l j l') (crossN G S₁ i l j l') := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  unfold crossN mix lineVal
  generalize crossU i l j l' = u
  have h := le_div_add_one (G*(u*u)) (b := 1000000000000000000) (by norm_num)
  generalize G*(u*u)/1000000000000000000+1 = h' at h ⊢
  have key : ∀ S : ℕ, (S:ℝ)*(h'*S+1000000*l-i*u*62500) ≤
      ((S*(h'*S+1000000*l-i*u*62500) : ℕ):ℝ) := by
    intro S
    have := sub_le_cast_sub (h'*S+1000000*l) (i*u*62500)
    push_cast at this ⊢
    exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
  have h₀ := mul_le_mul_of_nonneg_left (key S₀) ha
  have h₁ := mul_le_mul_of_nonneg_left (key S₁) hb
  push_cast at h
  have h₂ := mul_le_mul_of_nonneg_right h (sq_nonneg x)
  have h₃ : 0 ≤ (h':ℝ)*(a*b*((S₀:ℝ)-S₁)^2) := by positivity
  have h₄ : a*(S₀:ℝ)^2+b*(S₁:ℝ)^2 - x^2 = a*b*((S₀:ℝ)-S₁)^2 := by
    obtain rfl : b = 1-a := by linarith
    rw [hx]; ring
  rw [← h₄] at h₃
  have h₅ : x*(1000000*l-i*u*62500) =
      a*S₀*(1000000*l-i*u*62500)+b*S₁*(1000000*l-i*u*62500) := by rw [hx]; ring
  rw [le_div_iff₀ (by norm_num)]
  generalize ((S₀*(h'*S₀+1000000*l-i*u*62500) : ℕ):ℝ) = c₀ at *
  generalize ((S₁*(h'*S₁+1000000*l-i*u*62500) : ℕ):ℝ) = c₁ at *
  linarith

private theorem cap_sound (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hx : x = a*S₀+b*S₁)
    (G c i l : ℕ) :
    lineVal (G/1000000000) (x/1000000) (l/1000000000) i (c/1000000000) ≤
      mix a b (capN G c S₀ i l) (capN G c S₁ i l) := by
  unfold capN mix lineVal
  have h := le_div_add_one (G*(c*c)) (b := 1000000000000000000) (by norm_num)
  generalize G*(c*c)/1000000000000000000+1 = h' at h ⊢
  have key : ∀ S : ℕ, (h':ℝ)*1000000000000+S*(1000000*l)-i*c*62500000000 ≤
      ((h'*1000000000000+S*(1000000*l)-i*c*62500000000 : ℕ):ℝ) := by
    intro S
    have := sub_le_cast_sub (h'*1000000000000+S*(1000000*l)) (i*c*62500000000)
    push_cast at this ⊢
    exact this
  have h₀ := mul_le_mul_of_nonneg_left (key S₀) ha
  have h₁ := mul_le_mul_of_nonneg_left (key S₁) hb
  push_cast at h
  rw [le_div_iff₀ (by norm_num)]
  generalize ((h'*1000000000000+S₀*(1000000*l)-i*c*62500000000 : ℕ):ℝ) = c₀ at *
  generalize ((h'*1000000000000+S₁*(1000000*l)-i*c*62500000000 : ℕ):ℝ) = c₁ at *
  have h₂ : a*((h':ℝ)*1000000000000-i*c*62500000000)+b*(h'*1000000000000-i*c*62500000000) =
      h'*1000000000000-i*c*62500000000 := by rw [← add_mul, hab, one_mul]
  have h₃ : x*(1000000*l) = a*S₀*(1000000*l)+b*S₁*(1000000*l) := by rw [hx]; ring
  linarith

/-- At the crossing the next line is below the old one. -/
private theorem cross_next (hx : 0 ≤ x) {i j : ℕ} (hij : i < j) (g : ℝ) (l l' : ℕ) :
    lineVal g (x/1000000) (l'/1000000000) j (x/1000000*(crossU i l j l'/1000000000)) ≤
      lineVal g (x/1000000) (l/1000000000) i (x/1000000*(crossU i l j l'/1000000000)) := by
  unfold lineVal crossU
  have h := le_div_add_one (16*(l'-l)) (b := j-i) (by omega)
  generalize 16*(l'-l)/(j-i)+1 = u at h ⊢
  have h₁ := sub_le_cast_sub l' l
  have h₂ : ((j-i : ℕ):ℝ) = j-i := Nat.cast_sub hij.le
  push_cast [h₂] at h
  have h₃ := mul_le_mul_of_nonneg_left (show 16*((l':ℝ)-l) ≤ (j-i)*u by linarith) hx
  linarith

/-- The tilts increase, and the last one stays 45 below J. -/
def Tilts (J : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | i, [] => i+45 < J
  | i, t::m => i < t.1 ∧ Tilts J t.1 m

private theorem tailN_ge (G c P B S ic eic : ℕ) (m : List (ℕ × ℕ)) :
    ∀ i l o, o ≤ tailN G c P B S ic eic m i l o := by
  induction m with
  | nil => exact fun i l o => (le_max_left _ _).trans (le_max_left _ _)
  | cons t m ih => exact fun i l o => (le_max_left _ _).trans (ih ..)

/-- From the point q₀ to the cap some line is at most the bound of the checker. -/
theorem tail_sound (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hx : x = a*S₀+b*S₁)
    {G c P B J ic eic : ℕ} {f : ℕ → ℝ}
    (hf : ∀ i e : ℕ, Real.exp (i/16)*1000000000 ≤ e → f i ≤ lineN P B e/1000000000)
    (hJ : J ≤ ic+45) (he : Real.exp (ic/16)*1000000000 ≤ eic) (m : List (ℕ × ℕ)) :
    ∀ (i l o₀ o₁ : ℕ) (q₀ : ℝ), Tilts J i m →
      (∀ t ∈ m, Real.exp (t.1/16)*1000000000 ≤ t.2) → f i ≤ l/1000000000 →
      lineVal (G/1000000000) (x/1000000) (l/1000000000) i q₀ ≤ mix a b o₀ o₁ →
      ∀ q ∈ Set.Icc q₀ (c/1000000000), ∃ (j : ℕ) (k : ℝ), f j ≤ k ∧
        lineVal (G/1000000000) (x/1000000) k j q ≤
          mix a b (tailN G c P B S₀ ic eic m i l o₀) (tailN G c P B S₁ ic eic m i l o₁) := by
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hg : (0:ℝ) ≤ G/1000000000 := by positivity
  induction m with
  | nil =>
    intro i l o₀ o₁ q₀ hi _ hl h₀ q hq
    have hi' : i+45 < J := hi
    have hij : i < ic := by omega
    have hc := cross_sound ha hb hab hx G i l ic (lineN P B eic)
    have hc' := cross_next hx0 hij (G/1000000000) l (lineN P B eic)
    rcases le_total q (x/1000000*(crossU i l ic (lineN P B eic)/1000000000)) with h|h
    · refine ⟨i, _, hl, lineVal_le hg ⟨hq.1, h⟩ (h₀.trans (mix_mono ha hb ?_ ?_))
        (hc.trans (mix_mono ha hb ?_ ?_))⟩
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
    · refine ⟨ic, _, hf ic eic he, lineVal_le hg ⟨h, hq.2⟩
        ((hc'.trans hc).trans (mix_mono ha hb ?_ ?_))
        ((cap_sound ha hb hab hx ..).trans (mix_mono ha hb ?_ ?_))⟩
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_right _ _
      · exact le_max_right _ _
  | cons t m ih =>
    intro i l o₀ o₁ q₀ hi hm hl h₀ q hq
    obtain ⟨hij, hi⟩ := hi
    have hc := cross_sound ha hb hab hx G i l t.1 (lineN P B t.2)
    have hc' := cross_next hx0 hij (G/1000000000) l (lineN P B t.2)
    rcases le_total q (x/1000000*(crossU i l t.1 (lineN P B t.2)/1000000000)) with h|h
    · refine ⟨i, _, hl, lineVal_le hg ⟨hq.1, h⟩ (h₀.trans (mix_mono ha hb ?_ ?_))
        (hc.trans (mix_mono ha hb ?_ ?_))⟩
      · exact (le_max_left _ _).trans (tailN_ge ..)
      · exact (le_max_left _ _).trans (tailN_ge ..)
      · exact (le_max_right _ _).trans (tailN_ge ..)
      · exact (le_max_right _ _).trans (tailN_ge ..)
    · exact ih t.1 (lineN P B t.2) _ _ _ hi (fun u hu => hm u (List.mem_cons_of_mem _ hu))
        (hf _ _ (hm t List.mem_cons_self))
        ((hc'.trans hc).trans (mix_mono ha hb (le_max_right _ _) (le_max_right _ _))) q ⟨h, hq.2⟩

end tail

end LonelyRunner.Gain55.ScalarLocal
