module

public import UniformCount.RowCover
public import UniformCount.RowSize
public import UniformCount.PoolGrowth
import Mathlib.Tactic.Positivity

/-! One test at dimension one, with both the endpoint and Fourier
losses measured against a common integer allowance t. -/

@[expose] public section
namespace UniformCount.Row
open Finset Switch
open scoped Classical

variable {I : Type} [DecidableEq I] {n w B D t k C r L J : ℕ} [NeZero n]
  {v : I → Cube n} {y : I → ℤ} {S : Finset I}

def Stage (y : I → ℤ) (w : ℕ) (v : I → Cube n) (S : Finset I)
    (H : AddSubgroup (Cube n)) :=
  ∃ b, Coherent y w (QuotientAddGroup.mk' H ∘ v) S b

def Next (v : I → Cube n) (S : Finset I) (f : Cube n →+ ZMod n) (M : ℕ) :=
  ∃ l : Cube n →+ ZMod n, Nat.card (f.prod l).ker ≤ M*n ∧
    ∀ i ∈ S, ∃ z : ℤ, l (v i) = z ∧ z.natAbs ≤ M

def height (B D : ℕ) := B*D*B + (B*(D+D)+D+B*D) + B

omit [DecidableEq I] [NeZero n] in
theorem delta_map {G : Type} [AddCommGroup G] (q : Cube n →+ G) (e : Switch I) :
    delta (q ∘ v) e = q (delta v e) := by simp [delta]

omit [NeZero n] in
theorem Stage.mem {H : AddSubgroup (Cube n)} (h : Stage y w v S H)
    (hw : 0 < w) {e : Switch I} (hm : Move y w e) (he : e.used ⊆ S) : delta v e ∈ H := by
  obtain ⟨b,hc⟩ := h
  apply (QuotientAddGroup.eq_zero_iff _).mp
  exact (delta_map (v := v) (QuotientAddGroup.mk' H) e).symm.trans (hm.vanish hc hw he)

omit [NeZero n] in
theorem from_trials {U : Finset I} (s : Samples y w B S) (hw : w ≤ B)
    (hy : ∀ i ∈ S, (y i).natAbs ≤ B) (hu : U ⊆ S)
    (K : AddSubgroup (Cube n)) (good : ∀ i ∈ U, ∀ e, Move y w e →
      e.used ⊆ s.localSet i → delta v e ∈ K) : Stage y w v U K := by
  refine ⟨_,s.coherent (D := 0) hw hy hu _ ?_⟩
  intro i hi e hm he
  rw [delta_map]
  exact ⟨0,(QuotientAddGroup.eq_zero_iff _).mpr (good i hi e hm he),by simp⟩

set_option maxHeartbeats 800000 in
theorem test (f : Cube n →+ ZMod n) (hf : n ≤ B * Nat.card f.range)
    (hw : 0 < w) (hw' : w ≤ B) (hy : ∀ i ∈ S, (y i).natAbs ≤ B)
    (hmin : ∀ i ∈ S, 0 < y i → (w:ℤ) ≤ y i)
    (hval : ∀ i ∈ S, f (v i) = y i)
    (H : AddSubgroup (Cube n)) (hH : H ≤ f.ker) (hstage : Stage y w v S H)
    (hJ : 1 ≤ J) (hk : 4*k*(2*B+3) ≤ t) (hk' : k/200+2 ≤ n)
    (hc : B*n^2*(200^2*(2*J)) ≤ C*(k+200)^2)
    (hr : 0 < r) (hC : C*(4*r*L) < k) (hD : n ≤ D*r)
    (hL : 0 < L) (hcost : S.card * cost B ≤ L*t)
    (htn : t+1 ≤ n)
    (hfree : ∀ U ⊆ S, U.Nonempty → ∑ i ∈ U, v i = 0 → n+(t+1)*B+B+1+t < U.card)
    (hrest : ∀ U ⊆ S, S.card ≤ U.card+t →
      B+1 ≤ (fibre y U w).card ∧ Thick y U (B+1) ∧ Thick y U ((t+1)*B) ∧
      n + (2*B+1)*w + (B+1) ≤ (U.filter fun i => y i ≠ 0).card ∧
      ∀ K, Stage y w v U K → n^2 < J * Nat.card K) :
    ∃ U ⊆ S, S.card ≤ U.card+2*t ∧
      ((∃ K ≤ f.ker, 2*Nat.card K ≤ Nat.card H ∧ Stage y w v U K) ∨ Next v U f (height B D)) := by
  classical
  let : Fintype H := Fintype.ofFinite H
  let a (e : Trial I) : H := if h : delta v e.2 ∈ H then ⟨_,h⟩ else 0
  have ha {e : Trial I} (hm : Move y w e.2) (he : e.2.used ⊆ S) :
      H.subtype (a e) = delta v e.2 := by simp [a,hstage.mem hw hm he]
  have spend {T} (ht : Valid y w B S T) (hl : T.card ≤ 4*k) : S.card ≤ (rest S T).card+t :=
    ht.loss.trans (Nat.add_le_add_left ((Nat.mul_le_mul_right _ hl).trans hk) _)
  have pick (T) : ∃ A, Valid y w B S T → T.card ≤ 4*k →
      ∃ s : Samples y w B (rest S T), A = s.trials := by
    by_cases h : Valid y w B S T ∧ T.card ≤ 4*k
    · obtain ⟨hp,ht,_⟩ := hrest (rest S T) sdiff_subset (spend h.1 h.2)
      obtain ⟨s⟩ := samples ht hw hw' (card_pos.mp (by omega : 0 < (fibre y (rest S T) w).card))
      exact ⟨_,fun _ _ => ⟨s,rfl⟩⟩
    exact ⟨∅,fun ht hl => (h ⟨ht,hl⟩).elim⟩
  choose A hA using pick
  have robust (T) (ht : Valid y w B S T) (hl : T.card ≤ 4*k) :
      (A T).Nonempty ∧ (1*n)^2 ≤ J * Nat.card (AddSubgroup.closure (↑((A T).image a) : Set H)) := by
    obtain ⟨s,hs⟩ := hA T ht hl
    rw [hs,one_mul]
    let K := AddSubgroup.closure (↑(s.trials.image a) : Set H)
    have st : Stage y w v (rest S T) (K.map H.subtype) := by
      apply from_trials s hw' (fun _ hi => hy _ (mem_sdiff.mp hi).1) (Subset.rfl)
      intro i hi e hm he
      exact ⟨a (i,e),AddSubgroup.subset_closure
        (mem_image_of_mem a (s.mem_trials.mpr ⟨hi,hm,he⟩)),
        ha hm (he.trans ((s.local_sub hi).trans sdiff_subset))⟩
    have hsize := (hrest (rest S T) sdiff_subset (spend ht hl)).2.2.2.2 _ st
    rw [AddSubgroup.card_map_of_injective H.subtype_injective] at hsize
    exact ⟨s.nonempty,hsize.le⟩
  have hc' : Fintype.card H * (200^2*(2*J)) ≤ C*(k+200)^2 := by
    rw [← Nat.card_eq_fintype_card]
    exact (Nat.mul_le_mul_right _ ((AddSubgroup.card_le_of_le hH).trans (first_size f hf))).trans hc
  rcases pool_test (b := 1) Nat.one_pos kills H.subtype
      (fun x hx => by rw [one_smul]; exact Subtype.ext hx)
      (by decide : 2 ≤ 3) hJ (by rwa [one_mul]) hc' hr hL hC a (Valid y w B S) A
      (by simp [Valid]) (by
        intro T ht hl e he
        obtain ⟨s,hs⟩ := hA T ht hl
        rw [hs] at he
        exact ht.extend s hw' he) robust (fun _ _ => 1) (by intros; exact zero_lt_one) with
      ⟨T,ht,hl,cover⟩ | ⟨T,ht,hl,R,hR,hbad,halt⟩
  · obtain ⟨hp,_,hneg,hsize,_⟩ := hrest (rest S T) sdiff_subset (spend ht hl)
    obtain ⟨b,hb⟩ := hstage
    have hn : n • b = 0 := by
      obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective H b
      rw [← map_nsmul,kills,map_zero]
    obtain ⟨U,hu,hne,hz,hcU⟩ := cover_short ht v H a
      (fun e he => ha (ht.1 e he).1 (ht.1 e he).2.1) cover b hb hw hw' hn hy hmin
      ((Nat.mul_le_mul_right _ hl).trans hk) htn hp hneg hsize
    exact ((hfree U hu hne hz).not_ge hcU).elim
  obtain ⟨s,hs⟩ := hA T ht hl
  rw [hs] at hR hbad
  simp only [sum_const,nsmul_eq_mul,mul_one] at hbad
  have hbad' : L * (s.trials \ R).card ≤ s.trials.card := by exact_mod_cast hbad.le
  have sub : rest S T ⊆ S := sdiff_subset
  have hv (e) (he : e ∈ R) : H.subtype (a e) = delta v e.2 := by
    obtain ⟨hi,hm,hs⟩ := s.mem_trials.mp (hR he)
    exact ha hm (hs.trans ((s.local_sub hi).trans sub))
  have loss {U : Finset I} (h : L * ((rest S T).card-U.card) ≤ (rest S T).card * cost B) :
      S.card ≤ U.card+2*t := by
    have h' := Nat.le_of_mul_le_mul_left (h.trans ((Nat.mul_le_mul_right _ (card_le_card sub)).trans hcost)) hL
    have := spend ht hl
    omega
  rcases halt with ⟨K,hK,hmem⟩ | ⟨g,hg,he⟩
  · let W := K.map H.subtype
    let q := QuotientAddGroup.mk' W
    obtain ⟨U,hu,hloss,hgood⟩ := s.retain (D := 0) hw' 0 (q ∘ v) R hbad' (by
      intro e he
      rw [delta_map]
      exact ⟨0,(QuotientAddGroup.eq_zero_iff _).mpr ⟨_,hmem e he,hv e he⟩,by simp⟩)
    refine ⟨U,hu.trans sub,loss hloss,Or.inl ⟨W,?_,?_,_,s.coherent hw'
      (fun _ hi => hy _ (sub hi)) hu _ hgood⟩⟩
    · rintro _ ⟨x,_,rfl⟩; exact hH x.property
    · unfold W; rwa [AddSubgroup.card_map_of_injective H.subtype_injective]
  obtain ⟨U,hu,hloss,hgood⟩ := s.retain (D := D) hw' (Int.castAddHom _) (g ∘ v) R hbad' (by
    intro e h
    obtain ⟨z,hz,hz'⟩ := he e h
    rw [delta_map,← hv e h]
    rw [one_mul] at hz'
    exact ⟨z,hz,Nat.le_of_mul_le_mul_left (hz'.trans (by rw [mul_comm r D]; exact hD)) hr⟩)
  rw [one_mul] at hg
  obtain ⟨l,hker,hh⟩ := correct hw hw' f hf (fun i hi => hval i (sub (hu hi))) H hH g
    (hD.trans (Nat.mul_le_mul_left _ hg)) (g (v s.pivot)) _ (fun i hi =>
      (s.compare hw' (hu hi) (hy i (sub (hu hi))) (hgood i hi)).2.1)
  refine ⟨U,hu.trans sub,loss hloss,Or.inr ⟨l,hker.trans (Nat.mul_le_mul_right _ (by
    unfold height; omega)),?_⟩⟩
  intro i hi
  obtain ⟨z,hz,hz'⟩ := hh i hi
  exact ⟨z,hz,by unfold height; omega⟩

end UniformCount.Row
