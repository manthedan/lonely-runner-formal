module

public import UniformCount.RowTest
public import UniformCount.ProjectionBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer descent credits. The endpoint tolerance t and class cutoff
are fixed before any test. A proper descent spends at least one credit. -/

@[expose] public section
namespace UniformCount.Row
open Finset
variable {I : Type} [DecidableEq I] {n B w D J t k C r L a : ℕ} [NeZero n]
  {v : I → Cube n} {y : I → ℤ} {S : Finset I}

def cutoff (B J t : ℕ) := 2*(J*B)*t + (t+1)*B + B + 1

omit [NeZero n] in
theorem prune (hy : ∀ i ∈ S, (y i).natAbs ≤ B) (d : ℕ) :
    ∃ U ⊆ S, S.card ≤ U.card + (2*B+1)*d ∧ Thick y U d := by
  let U := S.filter fun i => d ≤ (fibre y S (y i)).card
  have hu : U ⊆ S := filter_subset ..
  refine ⟨U,hu,?_,?_⟩
  · have h := few (S := S \ U) (fun i hi => hy i (mem_sdiff.mp hi).1) (n := d) (by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      have h : (fibre y S (y i)).card ≤ d :=
        le_of_not_ge fun hh => hn (mem_filter.mpr ⟨hi,hh⟩)
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans h)
    rw [card_sdiff_of_subset hu] at h
    omega
  intro i hi
  have hd := (mem_filter.mp hi).2
  apply hd.trans
  apply card_le_card
  intro j hj
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,by rwa [he]⟩,he⟩

omit [NeZero n] [DecidableEq I] in
theorem orientation (f : Cube n →+ ZMod n) (hy : ∀ i ∈ S, (y i).natAbs ≤ B)
    (hv : ∀ i ∈ S, f (v i) = y i) (ht : Thick y S a)
    (hs : (S.filter fun i => y i ≠ 0).Nonempty) :
    ∃ (g : Cube n →+ ZMod n) (z : I → ℤ) (w : ℕ), g.ker = f.ker ∧
      (∀ i ∈ S, (z i).natAbs ≤ B) ∧ (∀ i ∈ S, g (v i) = z i) ∧ Thick z S a ∧
      0 < w ∧ w ≤ B ∧ a ≤ (fibre z S w).card ∧ ∀ i ∈ S, 0 < z i → (w:ℤ) ≤ z i := by
  obtain ⟨i,hi,hmin⟩ := exists_min_image _ (fun i => (y i).natAbs) hs
  obtain ⟨hi,hne⟩ := mem_filter.mp hi
  let w := (y i).natAbs
  have hlo (j) (hj : j ∈ S) (hz : y j ≠ 0) : w ≤ (y j).natAbs :=
    hmin j (mem_filter.mpr ⟨hj,hz⟩)
  by_cases h : 0 < y i
  · refine ⟨f,y,w,rfl,hy,hv,ht,Int.natAbs_pos.mpr hne,hy i hi,?_,?_⟩
    · rw [show (w:ℤ) = y i by unfold w; omega]; exact ht _ hi
    intro j hj hz
    have := hlo _ hj hz.ne'
    omega
  let z := fun j => -y j
  have ht' : Thick z S a := by
    intro j hj
    simpa [fibre,z] using ht j hj
  refine ⟨-f,z,w,by ext; simp,fun j hj => by simpa [z] using hy j hj,
    fun j hj => by simp [z,hv _ hj],ht',Int.natAbs_pos.mpr hne,hy i hi,?_,?_⟩
  · rw [show (w:ℤ) = z i by unfold z w; omega]; exact ht' _ hi
  intro j hj hz
  unfold z at *
  have := hlo _ hj (by omega)
  omega

omit [DecidableEq I] [NeZero n] in
theorem start (f : Cube n →+ ZMod n) (hv : ∀ i ∈ S, f (v i) = y i)
    (w : ℕ) (hp : (fibre y S w).Nonempty) : Stage y w v S f.ker := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨hp,he⟩ := mem_filter.mp hp
  let q := QuotientAddGroup.mk' f.ker
  have eq (x z) (h : f x = f z) : q x = q z := by
    rw [← sub_eq_zero,← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_ker.mpr (by rw [map_sub,h,sub_self]))
  refine ⟨q (v p),fun i hi h => eq _ _ (by rw [hv i hi,hv p hp,h,he]),
    fun i hi j hj h => eq _ _ (by rw [hv i hi,hv j hj,h]),?_⟩
  intro i hi
  change w • q (v i) = y i • q (v p)
  rw [← map_nsmul,← map_zsmul]
  exact eq _ _ (by rw [map_nsmul,map_zsmul,hv i hi,hv p hp,he,nsmul_eq_mul,zsmul_eq_mul,Int.cast_natCast,mul_comm])

set_option maxHeartbeats 600000 in
theorem iterate (f : Cube n →+ ZMod n) (hf : n ≤ B * Nat.card f.range)
    (hw : 0 < w) (hw' : w ≤ B) (hy : ∀ i ∈ S, (y i).natAbs ≤ B)
    (hmin : ∀ i ∈ S, 0 < y i → (w:ℤ) ≤ y i)
    (hval : ∀ i ∈ S, f (v i) = y i)
    (hJ : 1 ≤ J) (hk : 4*k*(2*B+3) ≤ t) (hk' : k/200+2 ≤ n)
    (hc : B*n^2*(200^2*(2*J)) ≤ C*(k+200)^2)
    (hr : 0 < r) (hC : C*(4*r*L) < k) (hD : n ≤ D*r)
    (hL : 0 < L) (hcost : S.card * cost B ≤ L*t)
    (htn : t+1 ≤ n)
    (hfree : ∀ U ⊆ S, U.Nonempty → ∑ i ∈ U, v i = 0 → n+(t+1)*B+B+1+t < U.card)
    (hp : cutoff B J t ≤ (fibre y S w).card) (hth : Thick y S (cutoff B J t))
    (hrest : ∀ U ⊆ S, S.card ≤ U.card+2*(J*B)*t →
      n + (2*B+1)*w + (B+1) ≤ (U.filter fun i => y i ≠ 0).card ∧
      ∀ K, Stage y w v U K → n^2 < J * Nat.card K) :
    ∃ U ⊆ S, S.card ≤ U.card+2*(J*B)*t ∧ Next v U f (height B D) := by
  let M := J*B
  unfold cutoff at hp hth
  suffices aux : ∀ j ≤ M, ∀ (H : AddSubgroup (Cube n)) (R : Finset I),
      H ≤ f.ker → J*Nat.card H ≤ j*n^2 → R ⊆ S → Stage y w v R H →
      S.card ≤ R.card+2*(M-j)*t →
      ∃ U ⊆ S, S.card ≤ U.card+2*M*t ∧ Next v U f (height B D) by
    apply aux M le_rfl f.ker S le_rfl _ (Subset.rfl) (start f hval w (card_pos.mp (by omega)))
      (by simp)
    unfold M
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (first_size f hf)
  intro j hj
  induction j with
  | zero =>
    intro H R _ hh hs hstage hsize
    rw [Nat.sub_zero] at hsize
    have := (hrest R hs hsize).2 H hstage
    omega
  | succ j ih =>
    intro H R hH hh hs hstage hsize
    have spend {U : Finset I} (hu : R.card ≤ U.card+2*t) :
        S.card ≤ U.card+2*(M-j)*t := by
      rw [show M-j = M-(j+1)+1 by omega,Nat.mul_add,Nat.add_mul]
      omega
    have cap {U : Finset I} (hu : R.card ≤ U.card+2*t) : S.card ≤ U.card+2*(J*B)*t :=
      (spend hu).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.sub_le M j))) _)
    obtain ⟨U,hu,hl,halt⟩ := test (y := y) (v := v) f hf hw hw' (fun i hi => hy _ (hs hi))
      (fun i hi => hmin _ (hs hi)) (fun i hi => hval i (hs hi)) H hH hstage hJ hk hk' hc hr hC hD
      hL ((Nat.mul_le_mul_right _ (card_le_card hs)).trans hcost) htn
      (fun U h => hfree U (h.trans hs)) (by
        intro U hu hl
        have h := cap (U := U) (by omega)
        have hsub := hu.trans hs
        have keep (z : ℤ) (hz : 2*(J*B)*t+(t+1)*B+B+1 ≤ (fibre y S z).card) :
            (t+1)*B+B+1 ≤ (fibre y U z).card := by
          have := fibre_loss y z hsub; omega
        exact ⟨by have := keep _ hp; omega,
          fun i hi => by have := keep _ (hth _ (hsub hi)); omega,
          fun i hi => by have := keep _ (hth _ (hsub hi)); omega,hrest U hsub h⟩)
    rcases halt with ⟨K,hK,hhalf,st⟩ | hn
    · have hbig := (hrest U (hu.trans hs) (cap hl)).2 K st
      have hmul := Nat.mul_le_mul_left J hhalf
      rw [mul_left_comm] at hmul
      rw [Nat.succ_mul] at hh
      exact ih (by omega) K U hK (by omega) (hu.trans hs) st (spend hl)
    exact ⟨U,hu.trans hs,cap hl,hn⟩

end UniformCount.Row
