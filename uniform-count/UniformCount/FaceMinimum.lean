module

public import UniformCount.Available
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Discrete minimization respecting the lattice on each face. All
midpoint and ray replacements carry their own integral witnesses. -/

@[expose] public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w : I → ℝ}
    {v : J → XYZ} {b : ℝ}

def Apart (y : I → XYZ) :=
  ∀ i j, i ≠ j → ¬Parallel (y i) (y j)

def Rigid (y : I → XYZ) :=
  ∀ i j, i ≠ j → ∀ x : XYZ, Available y x → (∀ l, 2*x l = y i l + y j l) → False

def NoOrigin (y : I → XYZ) (w : I → ℝ) :=
  ∀ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) → 0 < ∑ i, t i →
    (∀ l, ∑ i, t i * y i l = 0) → False

theorem noOrigin {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}
    (ht : Trapped y w c A) (h0 : 0 ∉ A) (hp : Pulls y w v (fun _ => b)) :
    NoOrigin v (fun _ => b) := by
  intro t h hi he
  obtain ⟨s,hs,hs',_,hy⟩ := hp t h hi
  apply h0
  simpa using ht s 0 ⟨fun i => ⟨(hs i).1,fun _ => (hs i).2,fun _ => rfl⟩,hs',
    fun l => by rw [hy,he]; simp⟩

theorem NoOrigin.scale (h : NoOrigin v (fun _ => b)) (hb : 0 < b) {i j : J}
    {r : ℝ} (he : ∀ l, (v j l:ℝ) = r*v i l) : 0 < r := by
  classical
  by_contra! hr
  let a := b/(1-r)
  have ha : 0 < a := div_pos hb (by linarith)
  have hab : a - a*r = b := by
    rw [show a-a*r = a*(1-r) by ring]
    exact div_mul_cancel₀ _ (by linarith)
  let t (k : J) := (if k = j then a else 0) - (if k = i then a*r else 0)
  refine h t (fun k => ?_) ?_ (fun l => ?_)
  · unfold t; split_ifs <;> constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos ha.le hr]
  · simpa [t,sum_sub_distrib,hab] using hb
  simp only [t,sub_mul,ite_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [he]; ring

theorem ray_order (h : NoOrigin v (fun _ => b)) (hb : 0 < b) {i j : J}
    (hp : Parallel (v i) (v j)) (hne : v i ≠ v j) :
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ l, (v j l:ℝ) = r*v i l) ∨
    (∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ l, (v i l:ℝ) = r*v j l) := by
  have hn : v i ≠ 0 := by
    intro hz
    exact (lt_irrefl (0:ℝ)) (h.scale (i := i) (j := i) hb (by simp [hz]))
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  have nk : (v i k:ℝ) ≠ 0 := by exact_mod_cast (show v i k ≠ 0 from hk)
  let r := (v j k:ℝ)/v i k
  have he (l) : (v j l:ℝ) = r*v i l := by
    unfold r; field_simp
    have eq : v j l*v i k = v j k*v i l := by linarith [hp k l]
    exact_mod_cast eq
  have hr := h.scale hb he
  rcases lt_trichotomy r 1 with hl|hl|hl
  · exact .inl ⟨r,hr,hl,he⟩
  · apply (hne _).elim
    funext l; exact_mod_cast (show (v i l:ℝ) = v j l by rw [he,hl,one_mul])
  exact .inr ⟨r⁻¹,by positivity,inv_lt_one_of_one_lt₀ hl,fun l => by rw [he,inv_mul_cancel_left₀ hr.ne']⟩

theorem face_minimum {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)}
    (ht : Trapped y w c A) (h0 : 0 ∉ A) (hb : 0 < b)
    (hp : Pulls y w v (fun _ => b)) (hv : ∀ j, Available y (v j)) :
    ∃ x : J → XYZ, Pulls y w x (fun _ => b) ∧ (∀ j, Available y (x j)) ∧
      (∀ i j, x i ≠ x j → ¬Parallel (x i) (x j)) ∧
      ∀ i j, x i ≠ x j → ∀ z, Available y z → (∀ l, 2*z l = x i l+x j l) → False := by
  classical
  let E (x : J → XYZ) := ∑ i, energy (x i)
  have ex : ∃ n : ℕ, ∃ x : J → XYZ, Pulls y w x (fun _ => b) ∧
      (∀ i, Available y (x i)) ∧ (E x).toNat = n := ⟨_,v,hp,hv,rfl⟩
  obtain ⟨x,hx,ha,hval⟩ := Nat.find_spec ex
  have low (u : J → XYZ) (hu : Pulls y w u (fun _ => b)) (ha : ∀ i, Available y (u i)) :
      E x ≤ E u := by
    have := Nat.find_min' ex (m := (E u).toNat) ⟨u,hu,ha,rfl⟩
    have hp : 0 ≤ E u := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    omega
  have short (i j : J) (hne : x i ≠ x j) (r : ℝ) (hr : 0 < r) (hr' : r < 1)
      (he : ∀ l, (x j l:ℝ) = r*x i l) : False := by
    let u k := if k = i then x j else x k
    have hu : Pulls y w u (fun _ => b) := by
      intro t ht hpos
      let s k := if k = i then r*t k else t k
      have hs (k) : 0 ≤ s k ∧ s k ≤ t k ∧ r*t k ≤ s k := by
        unfold s; split <;> refine ⟨?_,?_,?_⟩ <;> nlinarith [(ht k).1]
      have hs' : 0 < ∑ k, s k := by
        have hh := sum_le_sum (s := univ) fun k _ => (hs k).2.2
        rw [← mul_sum] at hh; exact (mul_pos hr hpos).trans_le hh
      obtain ⟨a,h1,h2,h3,h4⟩ := hx s (fun k => ⟨(hs k).1,(hs k).2.1.trans (ht k).2⟩) hs'
      refine ⟨a,h1,h2,h3.trans (sum_le_sum fun k _ => (hs k).2.1),fun l =>
        (h4 l).trans (sum_congr rfl fun k _ => ?_)⟩
      by_cases hk : k = i
      · subst k; simp [u,s,he]; ring
      simp [u,s,hk]
    have hlt : energy (x j) < energy (x i) := by
      unfold energy; apply sum_lt_sum
      · intro l _
        have hh : (x j l:ℝ)^2 ≤ (x i l:ℝ)^2 := by
          rw [he,mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
        exact_mod_cast hh
      obtain ⟨l,hl⟩ := Function.ne_iff.mp hne
      have hn : (x i l:ℝ) ≠ 0 := fun e => hl (by
        have := he l; rw [e,mul_zero] at this; exact_mod_cast e.trans this.symm)
      have hh : (x j l:ℝ)^2 < (x i l:ℝ)^2 := by
        rw [he,mul_pow]; exact mul_lt_of_lt_one_left (sq_pos_of_ne_zero hn) (by nlinarith)
      exact ⟨l,mem_univ _,by exact_mod_cast hh⟩
    apply (low u hu (fun k => by unfold u; split <;> apply ha)).not_gt
    apply sum_lt_sum
    · intro k _; unfold u; split
      next h => subst k; exact hlt.le
      exact le_rfl
    exact ⟨i,mem_univ _,by simpa [u] using hlt⟩
  refine ⟨x,hx,ha,fun i j hne hp => ?_,?_⟩
  · rcases ray_order (noOrigin ht h0 hx) hb hp hne with ⟨r,hr,hl,he⟩|⟨r,hr,hl,he⟩
    · exact short i j hne r hr hl he
    exact short j i hne.symm r hr hl he
  intro i j hne z hav hz
  have hij : i ≠ j := fun h => hne (congrArg x h)
  let u k := if k = i ∨ k = j then z else x k
  have hp : Pulls y w u (fun _ => b) := by
    intro t ht hpos
    let r k := if k = i ∨ k = j then (t i+t j)/2 else t k
    have hr (k) : 0 ≤ r k ∧ r k ≤ b := by
      unfold r; split
      · constructor <;> linarith [(ht i).1,(ht i).2,(ht j).1,(ht j).2]
      exact ht k
    have eq : ∑ k, r k = ∑ k, t k := by
      have hh := replace_two hij t r (by intro k hi hj; simp [r,hi,hj])
      simp only [r,or_true,true_or,ite_true] at hh
      unfold r; linarith
    obtain ⟨s,hs,hp,hc,hy⟩ := hx r hr (eq.symm ▸ hpos)
    refine ⟨s,hs,hp,hc.trans_eq eq,fun l => (hy l).trans ?_⟩
    have hh := replace_two hij (fun k => t k * u k l) (fun k => r k * x k l)
      (by intro k hi hj; simp [r,u,hi,hj])
    apply add_right_cancel (b := t i * u i l + t j * u j l)
    rw [hh]
    have hz' : 2*(z l:ℝ) = x i l + (x j l:ℝ) := by exact_mod_cast hz l
    simp only [u,r,or_true,true_or,ite_true]
    nlinarith [congrArg (fun a => (t i+t j)*a) hz']
  have hh := replace_two hij (energy ∘ x) (energy ∘ u) (by intro k hi hj; simp [u,hi,hj])
  change E u + (energy (x i)+energy (x j)) = E x + (energy (u i)+energy (u j)) at hh
  rw [show u i = z by simp [u],show u j = z by simp [u]] at hh
  have := low u hp (fun k => by unfold u; split; exact hav; exact ha _)
  have hl : energy z + energy z < energy (x i) + energy (x j) := by
    obtain ⟨z',hz',hl⟩ := midpoint (x i) (x j) (by
      funext l; apply (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mpr
      exact ⟨z l-x i l,by have := hz l; omega⟩)
    have hzz : z = z' := funext fun l => by have := hz l; have := hz' l; omega
    rw [hzz]; exact hl hne
  omega

end UniformCount.Columns
