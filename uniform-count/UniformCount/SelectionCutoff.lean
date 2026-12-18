module

public import UniformCount.SupportEnergy
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform cutoff for the supported problem. Minimize energy on
equal particles, recomputing parity in the current generated lattice.
A parity class above mass three would supply an eligible pair. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ} {b : ℝ}

theorem Expensive.split (h : Expensive y w) (k : I → ℕ) (hk : ∀ i, k i*b < w i) :
    Expensive (fun p : Σ i, Fin (k i) => y p.1) (fun _ => b) := by
  intro t ht hp u z hu he he'
  let f {A : Type} [AddCommMonoid A] (a : (Σ i, Fin (k i)) → A) i := ∑ j, a ⟨i,j⟩
  have hf (i) : 0 ≤ f u i ∧ (f u i = 0 → f z i = 0) := by
    have hn (j : Fin (k i)) (_ : j ∈ univ) := (hu ⟨i,j⟩).1
    exact ⟨sum_nonneg hn,fun he => sum_eq_zero fun j hj =>
      (hu _).2 ((sum_eq_zero_iff_of_nonneg hn).mp he j hj)⟩
  have hz : eval y (f z) = eval (fun p : Σ i, Fin (k i) => y p.1) z := by
    change ∑ i, f z i • y i = ∑ p, z p • y p.1
    rw [Fintype.sum_sigma]; simp only [f,sum_smul]
  rw [Fintype.sum_sigma] at hp ⊢
  refine h (f t) ?_ hp (f u) (f z) hf ?_ ?_
  · intro i
    exact ⟨sum_nonneg fun j _ => (ht _).1,
      (sum_le_sum fun j _ => (ht ⟨i,j⟩).2.le).trans_lt (by simpa using hk i)⟩
  · intro j; rw [hz,← he,Fintype.sum_sigma]; simp only [f,sum_mul]
  intro j; rw [hz,← he',Fintype.sum_sigma]; simp only [f,sum_mul]

theorem Expensive.equal_bound (h : Expensive y (fun _ => b)) (hb : 0 < b) :
    Fintype.card I*b ≤ 24 := by
  classical
  obtain ⟨v,hv,hmin⟩ := h.minimal
  obtain ⟨g,hg⟩ := intrinsic_parities v
  have cap (a : Fin 3 → ZMod 2) : ∑ _i ∈ univ.filter (fun i => g i = a), b ≤ 3 := by
    by_contra! hm
    obtain ⟨i,hi,j,hj,hne,hex⟩ := exposed_pair (fun _ => hb) (hv.noCheap (fun _ => hb)) _ hm
    exact hmin i j hne hex (hg _ _ ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
  have hh := sum_le_sum (s := univ) fun i _ => cap i
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)] at hh
  norm_num [Fintype.card_fun,ZMod.card] at hh; exact hh

theorem Expensive.total_bound (h : Expensive y w) (hw : ∀ i, 0 < w i) : ∑ i, w i ≤ 24 := by
  by_contra! hm
  obtain ⟨N,hN⟩ := exists_nat_gt (Fintype.card I / ((∑ i, w i) - 24))
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let k (i : I) := ⌈(N:ℝ)*w i⌉₊ - 1
  let b := (1:ℝ)/N
  have hb : 0 < b := by unfold b; positivity
  have less (i : I) : k i*b < w i := by
    unfold b; rw [← mul_div_assoc,mul_one,div_lt_iff₀ hn,mul_comm (w i)]
    have h : 0 < ⌈(N:ℝ)*w i⌉₊ := Nat.ceil_pos.mpr (mul_pos hn (hw _))
    exact lt_of_not_ge fun hh => by have := Nat.ceil_le.mpr hh; unfold k at this; omega
  have le := (h.split k less).equal_bound hb
  unfold b at le
  rw [Fintype.card_sigma,Nat.cast_sum,← mul_div_assoc,mul_one,div_le_iff₀ hn] at le
  simp only [Fintype.card_fin] at le
  have hlen (i : I) : (N:ℝ)*w i ≤ k i + (1:ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈(N:ℝ)*w i⌉₊ ≤ k i+1 by unfold k; omega)
  have hh := sum_le_sum (s := univ) fun i _ => hlen i
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  linarith [(div_lt_iff₀ (sub_pos.mpr hm)).mp hN]

theorem cheap_supported (y : I → XYZ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hm : 24 < ∑ i, w i) :
    ∃ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i < w i) ∧ 0 < ∑ i, t i ∧ (∑ i, t i) ≤ 1 ∧
      ∃ (u : I → ℝ) (z : I → ℤ), (∀ i, 0 ≤ u i ∧ (u i = 0 → z i = 0)) ∧
        (∀ j, ∑ i, t i * y i j = (eval y z j:ℝ)) ∧
        ∀ j, ∑ i, u i * y i j = (eval y z j:ℝ) := by
  have h : ¬Expensive y w := fun hf => hm.not_ge (hf.total_bound hw)
  unfold Expensive at h; push Not at h
  obtain ⟨t,ht,hp,u,z,hu,he,he',hc⟩ := h
  exact ⟨t,ht,hp,hc,u,z,hu,he,he'⟩

theorem critical_large {k : ℕ} (hk : 21 ≤ k) : Critical k := by
  intro I _ y w hw hm q hq c A hA h0 ht hp hs hg hc _
  have hl : (21:ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨t,ht,hp,hle,u,z,hu,he,he'⟩ := cheap_supported y w (fun i => (hw i).1) (by linarith)
  linarith [face_cost hc t ht hp u z hu he he']

theorem selection_of_small {m : ℕ} (hm : 1 ≤ m) (h : ∀ k, 1 ≤ k → k ≤ 20 → Critical k) :
    Selection m :=
  selection_of_critical hm fun k hk _ => by
    rcases le_or_gt k 20 with hl|hl
    · exact h k hk hl
    exact critical_large hl

end UniformCount.Columns
