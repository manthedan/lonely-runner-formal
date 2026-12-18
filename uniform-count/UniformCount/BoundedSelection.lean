module

public import UniformCount.PrimeFace
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! An equivalent bounded-list formulation of supported selection.
At three requested marks one may restrict to the group of order three.
The unconditional proof in `Selection` works via the critical cases. -/

public section
namespace UniformCount.Columns
open Finset

theorem Tight.light_pair {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}
    {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} (H : Tight y w c A)
    (he : Fintype.card I = 8) : ∃ i j, i ≠ j ∧ w i+w j ≤ 1 := by
  by_contra! h
  obtain ⟨i,j,k,r,a,s,hd,hf,hl⟩ := H.hv.short_diagonal H.hi H.hn (by omega)
  have hik := (mul_le_of_le_one_left (sub_nonneg.mpr (H.hw k).2.le) hd.2.2.2.2.1).trans_lt
    (show 1-w k < w i by linarith [h i k hd.2.1])
  exact hd.obstruction H.apart H.hv H.hn H.hw hik (h _ _ hd.2.2.1)
    H.trap H.avoid H.period H.survival hf hl

private theorem bounded_contradiction {E : Finset XYZ} {u : E → ℝ}
    {q : ℕ} {a : E → ZMod q} {A : Finset (ZMod q)}
    (H : Tight (fun i : E => i.val) u a A)
    (hr : ∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℕ, u i = n/(N:ℝ))
    (s : BoundedSelection (A.card+1)) (h3 : A.card+1 = 3 → q = 3)
    (desc : ∀ z b, eval (fun i : E => i.val) z = eval (fun i : E => i.val) b →
      eval a z = eval a b) : False := by
  classical
  let : NeZero q := ⟨H.hq.ne'⟩
  have hq' := card_lt_card (show A ⊂ univ from ⟨subset_univ _,fun h => H.avoid (h (mem_univ _))⟩)
  rw [card_univ,ZMod.card] at hq'
  have hv := H.hv
  have hn := H.hn
  have hE : E.card ≤ 8 := by simpa using hv.eight H.hi hn
  have even (he : E.card = 8) : ∃ i : E, ∃ z : E → ℤ, ∀ l, 2 * (∑ j : E, z j * j.val l) = i.val l := by
    obtain ⟨i,b,hb⟩ := (hv.count Subtype.val_injective hn).2 (by simpa using he)
    refine ⟨i,b,fun l => ?_⟩
    simpa only [Pi.add_apply,eval_apply,two_mul] using congrFun hb l
  have mid (he : E.card = 8) : ∃ i j : E, i ≠ j ∧ ∃ z : E → ℤ,
      ∀ l, 2 * (∑ k : E, z k * k.val l) = i.val l + j.val l := by
    obtain ⟨i,j,hij,b,hb⟩ := hv.eight_pair Subtype.val_injective hn (by simpa using he)
    refine ⟨i,j,hij,b,fun l => ?_⟩
    simpa only [Pi.add_apply,eval_apply,two_mul] using congrFun hb l
  have hpair (i j : E) (hne : i ≠ j) : ∃ r s, i.val r*j.val s ≠ i.val s*j.val r := by
    by_contra! he; exact H.apart i j hne he
  obtain ⟨S,hS,z,t,ht',he,hout⟩ := s E hE even mid hpair u H.hw hr
    (by push_cast; linarith [H.weight]) (fun h => H.light_pair (by simpa using h))
    q hq' h3 (fun hp => H.prime_pair hp desc) a A rfl H.avoid
    (fun z e => (desc z 0 (e.trans (map_zero _).symm)).trans (map_zero _))
  have hz : Witness (fun i : S => i.val.val) (fun i : S => u i) t z := by
    refine ⟨fun i => ⟨(ht' i).1.le,fun _ => (ht' i).2,fun h => ((ht' i).1.ne' h).elim⟩,
      sum_pos (fun i _ => (ht' i).1) (univ_nonempty_iff.mpr hS.to_subtype),fun j => ?_⟩
    rw [eval_apply]; exact he j
  obtain ⟨b,d,hbd,hd⟩ := Witness.extend (y := fun i : E => i.val) (w := u) S hz a
  have := H.trap b d hbd
  rw [hd] at this
  exact hout this

theorem critical_two_of_bounded (s : BoundedSelection 3) : Critical 2 := by
  classical
  intro I _ y w hw hm q hq c A hA h0 ht _ _ _ hc _
  obtain ⟨E,u,a,_,hn,_,hv,hu,hm',hr,htrap⟩ :=
    eight_failure (fun i => (hw i).1) hm (expensive_of_cost hm hc) ht
  have prev : Smaller 2 := smaller_of_critical 2 fun k hk hl => by
    rw [show k = 1 by omega]; exact critical_one
  have H : Tight (fun i : E => i.val) u a A :=
    ⟨hv,Subtype.val_injective,hn,hu,hq,by rwa [hA],h0,htrap,hA.symm ▸ prev⟩
  obtain ⟨d,hd⟩ := H.reduce_three hA
  let B : Finset (ZMod 3) := univ.erase 0
  have hB : B.card = 2 := by simp [B,ZMod.card]
  have K : Tight (fun i : E => i.val) u d B :=
    ⟨hv,Subtype.val_injective,hn,hu,by decide,by rwa [hB],by simp [B],
      fun t z hz => mem_erase.mpr ⟨hd t z hz,mem_univ _⟩,hB.symm ▸ prev⟩
  exact bounded_contradiction K hr (by rwa [hB]) (fun _ => rfl) (K.descends_two hB)

theorem critical_three_of_bounded (ih : Critical 2) (s : BoundedSelection 4) : Critical 3 := by
  classical
  intro I _ y w hw hm q hq c A hA h0 ht _ _ _ hc _
  obtain ⟨E,u,a,_,hn,_,hv,hu,hm',hr,htrap⟩ :=
    eight_failure (fun i => (hw i).1) hm (expensive_of_cost hm hc) ht
  have prev : Smaller 3 := smaller_of_critical 3 fun k hk hl => by
    rcases show k = 1 ∨ k = 2 by omega with rfl|rfl
    · exact critical_one
    exact ih
  have H : Tight (fun i : E => i.val) u a A :=
    ⟨hv,Subtype.val_injective,hn,hu,hq,by rwa [hA],h0,htrap,hA.symm ▸ prev⟩
  exact bounded_contradiction H hr (by rwa [hA]) (by omega) (H.descends_three hA)

private theorem small_of_bounded (s : ∀ m, 3 ≤ m → m ≤ 4 → BoundedSelection m)
    (k : ℕ) (hk : 1 ≤ k) (hl : k ≤ 3) : Critical k := by
  have h := critical_two_of_bounded (s 3 le_rfl (by decide))
  rcases show k = 1 ∨ k = 2 ∨ k = 3 by omega with rfl|rfl|rfl
  · exact critical_one
  · exact h
  exact critical_three_of_bounded h (s 4 (by decide) le_rfl)

theorem critical_of_bounded (s : ∀ m, 3 ≤ m → m ≤ 4 → BoundedSelection m)
    (k : ℕ) (hk : 1 ≤ k) : Critical k := by
  rcases lt_trichotomy k 4 with hh|rfl|hh
  · exact small_of_bounded s k hk (by omega)
  · exact critical_four_of_three (small_of_bounded s)
  exact critical_five hh

theorem selection_of_bounded (s : ∀ m, 3 ≤ m → m ≤ 4 → BoundedSelection m)
    {m : ℕ} (hm : 1 ≤ m) : Selection m :=
  selection_of_critical hm fun k hk _ => critical_of_bounded s k hk

theorem bounded_iff :
    (∀ m, 1 ≤ m → Selection m) ↔ (∀ m, 3 ≤ m → m ≤ 4 → BoundedSelection m) := by
  refine ⟨?_,fun h m hm => selection_of_bounded h hm⟩
  intro h m hm _ E _ _ _ _ w hw _ hmass _ q hq _ _ c A hA h0 _
  exact h m (by omega) E (fun i => i.val) w (fun i => (hw i).1.le) hmass q hq c A (by omega) h0

theorem small_supported_site {I : Type} [Fintype I] (y : I → XYZ) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hm : 8 < ∑ i, w i) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset I, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧ (∑ i, t i) < 1+δ ∧
      ∀ j, ∑ i : S, t i * y i j = ↑(∑ i : S, z i * y i j : ℤ) := by
  classical
  have cheap : ¬Expensive y w := fun h => hm.not_ge (h.eight hw)
  unfold Expensive at cheap
  push Not at cheap
  obtain ⟨t,ht,hp,u,z,hu,he,he',hle⟩ := cheap
  obtain ⟨s,hs,hcost,hval⟩ := mix_counts ht (fun i => (hu i).1) hδ
  let S := univ.filter fun i => 0 < s i
  have zero (i) (hi : i ∉ S) : s i = 0 :=
    le_antisymm (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)) (hs i).1
  have hn : S.Nonempty := by
    by_contra! h
    rw [sum_eq_zero (fun i _ => ((hs i).2.2 (zero i (by simp [h]))).2)] at hp
    exact lt_irrefl _ hp
  refine ⟨S,hn,fun i => z i,fun i => s i,fun i => ⟨(mem_filter.mp i.property).2,(hs i).2.1⟩,?_,?_⟩
  · rw [sum_coe_sort,sum_subset (subset_univ S) (fun i _ hi => zero i hi)]
    linarith
  intro j
  have hz (i) (hi : i ∉ S) := (hu i).2 ((hs i).2.2 (zero i hi)).1
  rw [sum_coe_sort S (fun i => s i * y i j),sum_coe_sort S (fun i => z i * y i j),
    sum_subset (subset_univ S) (fun i _ hi => by rw [zero i hi,zero_mul]),
    sum_subset (subset_univ S) (fun i _ hi => by rw [hz i hi,zero_mul])]
  have eq := (hval _ ((he j).trans (he' j).symm)).trans (he j)
  rwa [eval_apply] at eq

end UniformCount.Columns
