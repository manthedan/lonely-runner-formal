module

public import UniformCount.HalfSite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! At total weight above eight the active hull has a supported point
of cost at most one, allowing mixing on its face. For smaller totals
retain the vertex property and approximate from below on the same list. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

theorem Expensive.eight (h : Expensive y w) (hw : ∀ i, 0 < w i) :
    ∑ i, w i ≤ 8 := by
  obtain ⟨J,_,v,u,hi,hv,hu,hl,hp,_⟩ := best_support hw h
  have hc := hv.eight hi (hp.nonzero h (fun j => (hu j).1))
  have le := sum_le_sum (s := univ) fun j _ => (hu j).2
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at le
  exact hl.trans (le.trans (by exact_mod_cast hc))

theorem expensive_of_cost {k : ℕ} (hm : 3+(k:ℝ) < ∑ i, w i)
    (hc : ∀ t z, Witness y w t z → (∑ i, w i) ≤ 2+(k:ℝ)+(∑ i, t i)) :
    Expensive y w := by
  intro t ht hp u z hu he he'
  linarith [face_cost hc t ht hp u z hu he he']

theorem critical_five {k : ℕ} (hk : 5 ≤ k) : Critical k := by
  intro I _ y w hw hm q hq c A hA h0 ht hp hs hg hc _
  have hl : (5:ℝ) ≤ k := by exact_mod_cast hk
  linarith [(expensive_of_cost hm hc).eight (fun i => (hw i).1)]

theorem selection_of_four {m : ℕ} (hm : 1 ≤ m) (h : ∀ k, 1 ≤ k → k ≤ 4 → Critical k) :
    Selection m :=
  selection_of_critical hm fun k hk _ => by
    rcases le_or_gt k 4 with hl|hl
    · exact h k hk hl
    exact critical_five hl

theorem rational_below (hw : ∀ i, 0 < w i) {L : ℝ} (hl : L < ∑ i, w i) :
    ∃ u : I → ℝ, (∀ i, 0 < u i ∧ u i < w i) ∧ L < ∑ i, u i ∧
    ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℕ, u i = n/(N:ℝ) := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (Fintype.card I / ((∑ i, w i)-L))
  let M := (univ.sup fun i => ⌈2 / w i⌉₊)+N
  have hn : 0 < (N:ℝ) := (div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hl).le).trans_lt hN
  have hnm : (N:ℝ) ≤ M := by exact_mod_cast (show N ≤ M by unfold M; omega)
  have hm := hn.trans_le hnm
  let n i := ⌈(M:ℝ)*w i⌉₊ - 1
  let u i := n i / (M:ℝ)
  have h2 (i) : 2 ≤ (M:ℝ)*w i := by
    rw [← div_le_iff₀ (hw i)]
    have hh := le_sup (f := fun i => ⌈2 / w i⌉₊) (mem_univ i)
    exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈2 / w i⌉₊ ≤ M by unfold M; omega))
  have len (i) : (M:ℝ)*w i ≤ n i + (1:ℝ) := by
    apply (Nat.le_ceil _).trans
    exact_mod_cast (show ⌈(M:ℝ)*w i⌉₊ ≤ n i+1 by unfold n; omega)
  refine ⟨u,fun i => ⟨div_pos (by linarith [len i,h2 i]) hm,?_⟩,?_,
    M,Nat.cast_pos.mp hm,fun i => ⟨n i,rfl⟩⟩
  · unfold u; rw [div_lt_iff₀ hm,mul_comm (w i)]
    have hh : 0 < ⌈(M:ℝ)*w i⌉₊ := Nat.ceil_pos.mpr (mul_pos hm (hw i))
    exact lt_of_not_ge fun h => by have := Nat.ceil_le.mpr h; unfold n at this; omega
  have hh := sum_le_sum (s := univ) fun i _ => len i
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  unfold u
  rw [← sum_div,lt_div_iff₀ hm]
  linarith [(div_lt_iff₀ (sub_pos.mpr hl)).mp (hN.trans_le hnm)]

theorem eight_failure {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {L : ℝ}
    (hw : ∀ i, 0 < w i) (hm : L < ∑ i, w i) (hx : Expensive y w)
    (ht : Trapped y w c A) :
    ∃ (E : Finset XYZ) (u : E → ℝ) (a : E → ZMod q),
      E.card ≤ 8 ∧ (∀ i : E, i.val ≠ 0) ∧ Apart (fun i : E => i.val) ∧ Vertex (fun i : E => i.val) ∧
      (∀ i, 0 < u i ∧ u i < 1) ∧ L < ∑ i, u i ∧ (∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℕ, u i = n/(N:ℝ)) ∧
      Trapped (fun i : E => i.val) u a A := by
  classical
  obtain ⟨J,_,v,b,hi,hv,hb,hl,hp,ha⟩ := best_support hw hx
  have hn := hp.nonzero hx (fun j => (hb j).1)
  let E := univ.image v
  let f (j) : E := ⟨v j,mem_image_of_mem v (mem_univ j)⟩
  have bij : Function.Bijective f := by
    refine ⟨fun j k he => hi (congrArg Subtype.val he),fun x => ?_⟩
    obtain ⟨i,_,he⟩ := mem_image.mp x.property
    exact ⟨i,Subtype.ext he⟩
  let e := Equiv.ofBijective f bij
  have val (j) : (e j).val = v j := rfl
  have dec (i : E) : v (e.symm i) = i.val := by rw [← val,e.apply_symm_apply]
  have av (i : E) : Available y i.val := by rw [← dec i]; exact ha _
  have mass : L < ∑ i : E, b (e.symm i) := by
    rw [Equiv.sum_comp e.symm b]; exact hm.trans_le hl
  obtain ⟨u,hu,hu',hr⟩ := rational_below (fun i : E => (hb (e.symm i)).1) mass
  have pull : Pulls y w (fun i : E => i.val) u := by
    intro t ht ht'
    have under (j) : t (e j) < b j := (ht _).2.trans_lt (by simpa using (hu (e j)).2)
    have sum := e.sum_comp t
    obtain ⟨s,hs,hs',hc,he⟩ := hp (t ∘ e) (fun j => ⟨(ht _).1,fun _ => under j⟩) (ht'.trans_eq sum.symm)
    exact ⟨s,hs,hs',hc.trans_eq sum,fun l => (he l).trans (e.sum_comp (fun i => t i*i.val l))⟩
  obtain ⟨a,h⟩ := ht.pulls (fun i => (hu i).1) pull av
  refine ⟨E,u,a,?_,?_,?_,?_,fun i => ⟨(hu i).1,(hu i).2.trans_le (hb _).2⟩,hu',hr,h⟩
  · rw [show E = univ.image v from rfl,card_image_of_injective _ hi,card_univ]
    exact hv.eight hi hn
  · intro i; rw [← dec i]; exact hn _
  · intro i j hij
    simpa only [dec] using hv.apart hn hi _ _ (e.symm.injective.ne hij)
  intro x he s hs hs' he' i hi'
  have av' (j : E) : Available v j.val := by rw [← dec j]; exact available_self ..
  have hh := hv x (he.trans av') (s ∘ e) (fun j => hs _) ((e.sum_comp s).le.trans hs')
    (fun l => (e.sum_comp (fun i => s i*i.val l)).trans (he' l)) (e.symm i)
    (by simpa using hi')
  rwa [dec] at hh

end UniformCount.Columns
