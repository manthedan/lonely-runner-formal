module

public import UniformCount.FacePlane
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Bound the number of distinct directions in a failure, uniformly
in the order of the mark group and all lattice indices. -/

public section
namespace UniformCount.Columns
open Finset

variable {I : Type} [Fintype I] {y : I → XYZ} {w : I → ℝ}

theorem Rigid.restrict (hr : Rigid y) (S : Finset I) : Rigid (fun i : S => y i) := by
  intro i j hn x hx he
  exact hr i j (fun h => hn (Subtype.ext h)) x (hx.trans fun _ => available_self ..) he

omit [Fintype I] in
theorem Apart.restrict (ha : Apart y) (S : Finset I) : Apart (fun i : S => y i) :=
  fun i j hn => ha i j (fun h => hn (Subtype.ext h))

theorem Rigid.card_bound (hr : Rigid y) (ha : Apart y) : Fintype.card I ≤ 32 := by
  classical
  obtain ⟨g,hg⟩ := intrinsic_parities y
  have cap (a : Fin 3 → ZMod 2) : (univ.filter fun i => g i = a).card ≤ 4 := by
    let S := univ.filter fun i => g i = a
    by_contra! h
    change 4 < S.card at h
    obtain ⟨i,j,k,hd⟩ : ∃ i j k : S, triple (y i) (y j) (y k) ≠ 0 := by
      by_contra! hf
      exact h.not_ge (by simpa using (hr.restrict S).plane_bound (ha.restrict S) hf)
    have hlt : ({i.val,j.val,k.val} : Finset I).card < S.card := by
      have := card_insert_le i.val {j.val,k.val}
      have := card_insert_le j.val {k.val}
      rw [card_singleton] at this
      omega
    obtain ⟨d,hd',hne⟩ := exists_mem_notMem_of_card_lt_card hlt
    simp only [mem_insert,mem_singleton,not_or] at hne
    obtain ⟨p,hp,r,hr',hn,he⟩ := frame_pair S i.property j.property k.property hd' hd
      (ha i d (Ne.symm hne.1)) (ha j d (Ne.symm hne.2.1)) (ha k d (Ne.symm hne.2.2))
    obtain ⟨z,hz⟩ := hg p r ((mem_filter.mp hp).2.trans (mem_filter.mp hr').2.symm)
    exact hr p r (fun e => hn (congrArg y e)) _ (he.available hz) hz
  have hh := sum_le_sum (s := univ) fun a _ => cap a
  simp_rw [card_eq_sum_ones] at hh
  rw [sum_fiberwise_of_maps_to (fun _ _ => mem_univ _)] at hh
  simpa [Fintype.card_fun,ZMod.card] using hh

theorem compress_failure {q : ℕ} {c : I → ZMod q} {A : Finset (ZMod q)} {L : ℝ}
    (hw : ∀ i, 0 < w i) (hm : L < ∑ i, w i)
    (ht : Trapped y w c A) (h0 : 0 ∉ A) :
    ∃ (E : Finset XYZ) (u : E → ℝ) (a : E → ZMod q),
      E.card ≤ 32 ∧ Apart (fun i : E => i.val) ∧ Rigid (fun i : E => i.val) ∧
      (∀ i, 0 < u i) ∧ L < ∑ i, u i ∧ (∃ N : ℕ, 0 < N ∧ ∀ i, ∃ n : ℕ, u i = n/(N:ℝ)) ∧
      Trapped (fun i : E => i.val) u a A := by
  classical
  obtain ⟨J,_,v,b,hb,hv,hs,⟨N,hN,hb'⟩,hp⟩ := split_counts y w hw hm
  obtain ⟨x,hx,hav,ha,hr⟩ := face_minimum ht h0 hb hp (fun j => by
    obtain ⟨i,hi⟩ := hs j; rw [hi]; exact available_self ..)
  let E := univ.image x
  have rep (i : E) : ∃ j, x j = i.val := by simpa only [E,mem_image,mem_univ,true_and] using i.property
  choose f hf using rep
  have he (i : E) : Available y i.val := hf i ▸ hav (f i)
  have ne (i j : E) (hij : i ≠ j) : x (f i) ≠ x (f j) := by
    rw [hf,hf]; exact fun he => hij (Subtype.ext he)
  have apart : Apart (fun i : E => i.val) := by
    intro i j h
    simpa only [hf] using ha _ _ (ne i j h)
  have rigid : Rigid (fun i : E => i.val) := by
    intro i j h z hz hd
    exact hr _ _ (ne i j h) z (hz.trans he) (by simpa only [hf] using hd)
  obtain ⟨u,hu,he',hcount,hpull⟩ := combine_counts x hb hx
  obtain ⟨a,htrap⟩ := ht.pulls hu hpull he
  refine ⟨E,u,a,by simpa using rigid.card_bound apart,apart,rigid,hu,hv.trans_eq he'.symm,
    ⟨N,hN,fun i => ?_⟩,htrap⟩
  obtain ⟨n,hn⟩ := hcount i
  exact ⟨n,by rw [hn,hb',← mul_div_assoc,mul_one]⟩

end UniformCount.Columns
