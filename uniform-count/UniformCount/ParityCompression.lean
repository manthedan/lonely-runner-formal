module

public import UniformCount.ParityEnergy
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Replace strict capacities by finitely many equal particles. Merge
particles after energy minimization. The pullback works simultaneously
for all closed counts, including those on the boundary. -/

public section
namespace UniformCount.Columns
open Finset

variable {I J : Type} [Fintype I] [Fintype J] {y : I → XYZ} {w : I → ℝ}

theorem split_counts (y : I → XYZ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    {L : ℝ} (hL : L < ∑ i, w i) :
    ∃ (J : Type) (_ : Fintype J) (v : J → XYZ) (b : ℝ), 0 < b ∧ L < Fintype.card J*b ∧
      (∀ j, ∃ i, v j = y i) ∧ (∃ N : ℕ, 0 < N ∧ b = 1/N) ∧
      Pulls y w v (fun _ => b) := by
  have hgap := sub_pos.mpr hL
  obtain ⟨N,hN⟩ := exists_nat_gt (Fintype.card I / ((∑ i, w i) - L))
  have hn : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  let k (i : I) := ⌈(N:ℝ)*w i⌉₊ - 1
  let b := (1:ℝ)/N
  have hb : 0 < b := by unfold b; positivity
  have less (i : I) : k i*b < w i := by
    unfold b; rw [← mul_div_assoc,mul_one,div_lt_iff₀ hn,mul_comm (w i)]
    have h : 0 < ⌈(N:ℝ)*w i⌉₊ := Nat.ceil_pos.mpr (mul_pos hn (hw _))
    exact lt_of_not_ge fun hh => by have := Nat.ceil_le.mpr hh; unfold k at this; omega
  let J := Σ i, Fin (k i)
  refine ⟨J,inferInstance,fun j => y j.1,b,hb,?_,fun j => ⟨j.1,rfl⟩,⟨N,Nat.cast_pos.mp hn,rfl⟩,?_⟩
  · have hlen (i : I) : (N:ℝ)*w i ≤ k i + (1:ℝ) := by
      apply (Nat.le_ceil _).trans
      exact_mod_cast (show ⌈(N:ℝ)*w i⌉₊ ≤ k i+1 by unfold k; omega)
    have hh := sum_le_sum (s := univ) fun i _ => hlen i
    rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
    unfold J b
    rw [Fintype.card_sigma,Nat.cast_sum,← mul_div_assoc,mul_one,lt_div_iff₀ hn]
    simp only [Fintype.card_fin]
    linarith [(div_lt_iff₀ hgap).mp hN]
  intro t ht hp
  rw [Fintype.sum_sigma] at hp
  refine ⟨fun i => ∑ j, t ⟨i,j⟩,fun i => ⟨sum_nonneg fun _ _ => (ht _).1,?_⟩,hp,
    (Fintype.sum_sigma t).symm.le,fun l => ?_⟩
  · exact lt_of_le_of_lt (sum_le_sum fun j _ => (ht ⟨i,j⟩).2) (by simpa using less i)
  rw [Fintype.sum_sigma]
  simp only [sum_mul]

theorem particles (y : I → XYZ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    {L : ℝ} (hL : L < ∑ i, w i) :
    ∃ (J : Type) (_ : Fintype J) (v : J → XYZ) (b : ℝ), 0 < b ∧ L < Fintype.card J*b ∧
      Pulls y w v (fun _ => b) := by
  obtain ⟨J,_,v,b,hb,hc,_,_,hp⟩ := split_counts y w hw hL
  exact ⟨J,inferInstance,v,b,hb,hc,hp⟩

theorem combine_counts (v : J → XYZ) {b : ℝ} (hb : 0 < b)
    (hp : Pulls y w v (fun _ => b)) :
    let E := univ.image v
    ∃ u : E → ℝ, (∀ x, 0 < u x) ∧ ∑ x, u x = Fintype.card J*b ∧
      (∀ i, ∃ n : ℕ, u i = n*b) ∧
      Pulls y w (fun i : E => i.val) u := by
  classical
  intro E
  let f (j : J) : E := ⟨_,mem_image_of_mem v (mem_univ j)⟩
  let W (x : E) := univ.filter fun j => f j = x
  let d (x : E) : ℝ := (W x).card
  have hd (x : E) : 0 < d x := by
    obtain ⟨j,_,he⟩ := mem_image.mp x.property
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,Subtype.ext he⟩⟩)
  have sum (g : E → ℝ) : ∑ j, g (f j) = ∑ x, d x * g x := by
    rw [← sum_fiberwise_of_maps_to' (s := univ) (t := univ) (g := f) (fun _ _ => mem_univ _) g]
    simp [sum_const,d,W]
  refine ⟨fun x => d x*b,fun x => mul_pos (hd x) hb,by simpa using (sum (fun _ => b)).symm,
    fun x => ⟨(W x).card,rfl⟩,?_⟩
  intro t ht hpos
  let s (x) := t x / d x
  have hs (x) : d x * s x = t x := mul_div_cancel₀ _ (hd x).ne'
  have he : ∑ j, s (f j) = ∑ x, t x := by rw [sum]; simp only [hs]
  obtain ⟨a,ha,hp,hcost,hval⟩ := hp (s ∘ f) (fun j =>
    ⟨div_nonneg (ht _).1 (hd _).le,(div_le_iff₀ (hd _)).mpr (by rw [mul_comm]; exact (ht _).2)⟩)
    (he.symm ▸ hpos)
  refine ⟨a,ha,hp,hcost.trans_eq he,fun l => (hval l).trans ?_⟩
  simpa only [f,Function.comp_apply,← mul_assoc,hs] using sum (fun x => s x * x.val l)

theorem merge_particles (v : J → XYZ) {b : ℝ} (hb : 0 < b)
    (hp : Pulls y w v (fun _ => b)) :
    let E := univ.image v
    ∃ u : E → ℝ, (∀ x, 0 < u x) ∧ ∑ x, u x = Fintype.card J*b ∧
      Pulls y w (fun i : E => i.val) u := by
  obtain ⟨u,hu,he,_,hp'⟩ := combine_counts v hb hp
  exact ⟨u,hu,he,hp'⟩

theorem parity_compression (hw : ∀ i, 0 < w i) {L : ℝ} (hL : 6 ≤ L)
    (hmass : L < ∑ i, w i)
    (expensive : ∀ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i < w i) → 0 < ∑ i, t i →
      ∀ x : XYZ, (∀ j, ∑ i, t i * y i j = (x j : ℝ)) → 1 < ∑ i, t i) :
    L < 7 ∧ ∃ (E : Finset XYZ) (u : E → ℝ), E.card = 7 ∧
      (∀ x ∈ E, parity x ≠ 0) ∧ Set.InjOn parity E ∧
      (∀ i, 0 < u i ∧ u i < 1) ∧ L < ∑ i, u i ∧ Pulls y w (fun i : E => i.val) u := by
  classical
  obtain ⟨J,inst,v,b,hb,hlen,hp⟩ := particles y w hw hmass
  obtain ⟨x,hx,hpar,hzero⟩ := minimize_parity hp
  obtain ⟨u,hu,he,hp⟩ := merge_particles x hb hx
  let E := univ.image x
  have inj : Set.InjOn parity E := by
    intro a ha b hb h
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact hpar _ _ h
  have test (i : E) (r : ℝ) (hr : 0 < r) (hr' : r ≤ u i) (hr1 : r ≤ 1)
      (z : XYZ) (hz : ∀ j, r * i.val j = (z j:ℝ)) : False := by
    let t (k : E) := if k = i then r else 0
    have sum : ∑ k, t k = r := by simp [t]
    obtain ⟨s,hs,hs',hc,he⟩ := hp t (by
      intro k; unfold t; split
      next h => subst k; exact ⟨hr.le,hr'⟩
      exact ⟨le_rfl,(hu _).le⟩) (hr.trans_eq sum.symm)
    exact (expensive s hs hs' z (fun j => by rw [he]; simpa [t,ite_mul] using hz j)).not_ge
      (hc.trans (sum.le.trans hr1))
  have cap (i : E) : u i < 1 := lt_of_not_ge fun hi =>
    test i 1 one_pos hi le_rfl _ (fun _ => one_mul _)
  have nz (a) (ha : a ∈ E) (hz : parity a = 0) : False := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    let i : E := ⟨_,mem_image_of_mem x hj⟩
    exact test i _ (hu i) le_rfl (cap i).le 0 (by simp [i,hzero j hz])
  have hcard : E.card ≤ 7 := by
    have h : E.image parity ⊆ (univ : Finset (Fin 3 → ZMod 2)).erase 0 := by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
      exact mem_erase.mpr ⟨nz _ ha,mem_univ _⟩
    have := card_le_card h
    rwa [card_image_of_injOn inj,card_erase_of_mem (mem_univ _),card_univ,
      Fintype.card_fun,Fintype.card_fin,ZMod.card] at this
  have hh := hlen.trans_eq he.symm
  have ne : (univ : Finset E).Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hh; linarith
  have hlt := hh.trans (sum_lt_sum_of_nonempty ne (fun i _ => cap i))
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one] at hlt
  have h6 : 6 < E.card := by exact_mod_cast hL.trans_lt hlt
  have eq : E.card = 7 := by omega
  exact ⟨by rw [eq] at hlt; norm_num at hlt; exact hlt,
    E,u,eq,nz,inj,fun i => ⟨hu i,cap i⟩,hh,hp⟩

end UniformCount.Columns
