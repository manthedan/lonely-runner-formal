module

public import UniformCount.PlaneSamples
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Ring

/-! The same finite family of relations controls the exact quotient
factorization, the generation test, and the approximate third row. -/

@[expose] public section
namespace UniformCount.Columns
open Finset Switch Row

variable {I P G : Type} [Fintype I] [DecidableEq I] [DecidableEq P] [AddCommGroup G]
  {R D L n B d : ℕ} {y : I → XY} {tag : P → I} {S : Finset P}

structure Frame (y : I → XY) (R d : ℕ) where
  size : 2 ≤ R
  pos : 0 < d
  l : I → (eval y).range
  val : ∀ i, (l i).val = y i
  gen : ∀ (G : Type) [AddCommGroup G] (g : I → G),
    (∀ z, eval y z = 0 → weight z ≤ R → eval g z = 0) →
    ∃ f : (eval y).range →+ G, ∀ i, f (l i) = g i
  u : I → ℤ
  v : I → ℤ
  eqn : ∀ i, eval y (y i 0 • u + y i 1 • v) = d • y i
  cost : ∀ i, weight ((Pi.single i (d:ℤ) : I → ℤ) - (y i 0 • u + y i 1 • v)) ≤ R

theorem frame (y : I → XY) : ∃ R d, Nonempty (Frame y R d) := by
  obtain ⟨r,hr,hgen⟩ := generators y
  obtain ⟨l,hl⟩ := restrict_columns y
  obtain ⟨d,u,v,hd,he⟩ := cramer y
  let w (i : I) := weight ((Pi.single i (d:ℤ) : I → ℤ) - (y i 0 • u + y i 1 • v))
  refine ⟨r+univ.sup w,d,⟨⟨by omega,hd,l,hl,?_,u,v,he,fun i =>
    (le_sup (f := w) (mem_univ i)).trans (Nat.le_add_left ..)⟩⟩⟩
  intro G _ g hg
  obtain ⟨f,hf⟩ := hgen G g (fun z hz hw => hg z hz (by omega))
  refine ⟨f,fun i => ?_⟩
  obtain ⟨h,hh⟩ := hf i
  rw [show l i = ⟨_,h⟩ from Subtype.ext (hl i),hh]

namespace Frame
variable (b : Frame y R d)

def Stage (b : Frame y R d) (tag : P → I) (S : Finset P) (a : P → G) (H : AddSubgroup G) :=
  ∃ f : (eval y).range →+ G ⧸ H, ∀ p ∈ S, f (b.l (tag p)) = QuotientAddGroup.mk' H (a p)

theorem stage_le {a : P → G} {H : AddSubgroup G} (h : b.Stage tag S a H) :
    spanMoves S a (y ∘ tag) R ≤ H := by
  obtain ⟨f,hf⟩ := h
  let q := QuotientAddGroup.mk' H
  have ht (T) (ht : T ⊆ S) : q (∑ i ∈ T, a i) = f (∑ i ∈ T, b.l (tag i)) := by
    rw [map_sum,map_sum]; exact sum_congr rfl fun i hi => (hf i (ht hi)).symm
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨e,he,rfl⟩
  apply (QuotientAddGroup.eq_zero_iff _).mp
  change q (delta a e) = 0
  rw [delta,map_sub,ht _ (subset_union_right.trans he.1),ht _ (subset_union_left.trans he.1),← map_sub]
  suffices h : delta (b.l ∘ tag) e = 0 by rw [show (∑ i ∈ e.right, b.l (tag i)) -
      ∑ i ∈ e.left, b.l (tag i) = 0 from h,map_zero]
  apply (eval y).range.subtype_injective
  simpa [delta,b.val] using he.2.2.2

theorem stage (a : P → G) (hs : ∀ i, R ≤ (S.filter fun p => tag p = i).card) :
    b.Stage tag S a (spanMoves S a (y ∘ tag) R) := by
  obtain ⟨s⟩ := anchors b.size hs
  let H := spanMoves S a (y ∘ tag) R
  let q := QuotientAddGroup.mk' H
  let c := q ∘ a ∘ s.c
  have zero (e) (he : Balanced S (y ∘ tag) R e) : delta (q ∘ a) e = 0 := by
    rw [show delta (q ∘ a) e = q (delta a e) by simp [delta]]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.subset_closure ⟨_,he,rfl⟩)
  have hp (p) (hp : p ∈ S) : q (a p) = c (tag p) := by
    by_cases h : p = s.c (tag p)
    · exact congrArg (q ∘ a) h
    have hh := s.inside (s.hc (tag p))
    have he : Balanced S (y ∘ tag) R ⟨{s.c (tag p)},{p}⟩ := by
      refine ⟨by simp [used,insert_subset_iff,hp,hh.1],(card_union_le ..).trans (by simpa using b.size),
        by simp [Ne.symm h],by simp [delta,hh.2]⟩
    simpa [delta,c,sub_eq_zero] using zero _ he
  obtain ⟨f,hf⟩ := b.gen _ c (by
    intro z hz hw
    have hd : Pairwise (Function.onFun Disjoint s.C) := fun _ _ hij =>
      disjoint_left.mpr fun _ hp hq => hij ((s.inside hp).2.symm.trans (s.inside hq).2)
    obtain ⟨e,hs,he,hdis,hev⟩ := realize_relation s.C hd z (fun i =>
      (single_le_sum (f := fun i => (z i).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (hw.trans_eq (s.size i).symm))
    rw [← hev (q ∘ a) c (fun i p h => (hp p (s.inside h).1).trans (congrArg c (s.inside h).2))]
    exact zero _ ⟨hs.trans s.sub_core,he.le.trans hw,hdis,
      (hev _ y (fun i p h => congrArg y (s.inside h).2)).trans hz⟩)
  exact ⟨f,fun p h => (hf _).trans (hp p h).symm⟩

open scoped Classical
include b
theorem exact_trials [Nonempty I] (s : Anchors tag S R) (a : P → G) (H : AddSubgroup G)
    (T : Finset (Trial P)) (hl : L * (s.trials y \ T).card < L*S.card)
    (hg : ∀ e ∈ T, delta a e.2 ∈ H) :
    ∃ U ⊆ S, S.card ≤ U.card + (s.trials y \ T).card ∧ spanMoves U a (y ∘ tag) R ≤ H := by
  let q := QuotientAddGroup.mk' H
  obtain ⟨U,hu,hsize,c,hc,he⟩ := s.retain (D := 0) b.size 0 (q ∘ a) T hl (by
    intro e h
    refine ⟨0,?_,le_rfl⟩
    rw [show delta (q ∘ a) e.2 = q (delta a e.2) by simp [delta],map_zero]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (hg e h))
  obtain ⟨f,hf⟩ := b.gen _ c (fun z hz hw => near_bot (he z hz hw))
  exact ⟨U,hu,hsize,b.stage_le ⟨f,fun p h =>
    (hf _).trans (sub_eq_zero.mp (near_bot (hc p h))).symm⟩⟩

def height (B D R d : ℕ) := B*D*d + (d*D+(D+(R*D+R*D)))

theorem approx_trials [Nonempty I] [NeZero n] (s : Anchors tag S R)
    (F : Cube n →+ ZMod n × ZMod n) (hf : Nat.card F.ker ≤ B*n)
    (a : P → Cube n) (ha : ∀ p ∈ S, F (a p) = reduceXY n (y (tag p)))
    (π : G →+ Cube n) (hπ : ∀ x, π x ∈ F.ker)
    (g : Cube n →+ ZMod n) (hg : n ≤ D * Nat.card (g.comp π).range)
    (T : Finset (Trial P)) (hl : L * (s.trials y \ T).card < L*S.card)
    (h : ∀ e ∈ T, Near (Int.castAddHom _) D (delta (g ∘ a) e.2)) :
    ∃ U ⊆ S, S.card ≤ U.card + (s.trials y \ T).card ∧ Third F a U (height B D R d) := by
  obtain ⟨U,hu,hsize,c,hc,he⟩ := s.retain b.size (Int.castAddHom _) (g ∘ a) T hl h
  refine ⟨U,hu,hsize,corrected b.pos F hf a U π hπ g hg (eval c b.u) (eval c b.v) ?_⟩
  intro p hp
  let i := tag p
  have single {W : Type} [AddCommGroup W] (v : I → W) :
      eval v (Pi.single i (d:ℤ)) = d • v i := by simp [eval,Pi.single_apply,ite_smul]
  have hh := he _ (by rw [map_sub,single,b.eqn,sub_self]) (b.cost i)
  rw [map_sub,single,map_add,map_zsmul,map_zsmul] at hh
  obtain ⟨t,ht,ht'⟩ := hc p hp
  have hpt : Near (Int.castAddHom _) (d*D) (d • (g (a p) - c i)) :=
    ⟨d • t,by rw [map_nsmul]; exact congrArg (d • ·) ht,by
      rw [nsmul_eq_mul,Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ ht'⟩
  rw [ha p (hu hp)]
  change Near _ _ (_ - ((y i 0 : ZMod n) * _ + (y i 1 : ZMod n) * _))
  rw [← zsmul_eq_mul,← zsmul_eq_mul]
  convert hpt.add hh using 1
  rw [smul_sub]; abel

end Frame
end UniformCount.Columns
