module

public import UniformCount.DensityBoundary
public import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Small-set expansion in groups of bounded exponent (Projection §4).
Truncate relative orders at s. Group successive digit lengths until their
product reaches s, then start a new group. Each completed group costs
at most 2s in digit sum. This replaces the logarithmic estimate. -/

public section
namespace UniformCount
open Finset
variable {G : Type} [AddCommGroup G] [Finite G] [DecidableEq G]
  {s d N I : ℕ}

omit [DecidableEq G] in
private theorem relative_size (K : AddSubgroup G) (x : G) :
    Nat.card (AddSubgroup.zmultiples x ⊔ K : AddSubgroup G) ≤
      Nat.card K * addOrderOf (QuotientAddGroup.mk' K x) := by
  let U := AddSubgroup.zmultiples x ⊔ K
  let q := QuotientAddGroup.mk' K
  let f := q.comp U.subtype
  have hk : f.ker.map U.subtype ≤ K := by
    rintro _ ⟨u,hu,rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).mp (AddMonoidHom.mem_ker.mp hu)
  have hr : f.range ≤ AddSubgroup.zmultiples (q x) := by
    rintro _ ⟨u,rfl⟩
    obtain ⟨y, hy, z, hz, he⟩ := AddSubgroup.mem_sup.mp u.property
    obtain ⟨j,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    have hz' : q z = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hz
    change q u ∈ _
    rw [← he, map_add, map_zsmul, hz', add_zero]
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨j,rfl⟩
  have hl := AddSubgroup.card_le_of_le hk
  rw [AddSubgroup.card_map_of_injective U.subtype_injective] at hl
  rw [← AddSubgroup.card_ker_mul_card_range f, ← Nat.card_zmultiples]
  exact Nat.mul_le_mul hl (AddSubgroup.card_le_of_le hr)

omit [Finite G] in
private theorem digit_step (K : AddSubgroup G) (x : G) (X : Finset G)
    (hX : ∀ y ∈ X, y ∈ K) {u : ℕ} (hu : u ≤ addOrderOf (QuotientAddGroup.mk' K x)) :
    ((X ×ˢ range u).image (fun z => z.1 + z.2 • x)).card = X.card*u := by
  let q := QuotientAddGroup.mk' K
  rw [card_image_of_injOn, card_product, card_range]
  rintro ⟨y,i⟩ hy ⟨z,j⟩ hz he
  obtain ⟨hy,hi⟩ := mem_product.mp hy
  obtain ⟨hz,hj⟩ := mem_product.mp hz
  change y + i • x = z + j • x at he
  have hq (a) (ha : a ∈ X) : q a = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (hX _ ha)
  have hh := congrArg q he
  rw [map_add, map_add, map_nsmul, map_nsmul, hq y hy, hq z hz, zero_add, zero_add] at hh
  obtain rfl := nsmul_injOn_Iio_addOrderOf (x := q x)
    ((mem_range.mp hi).trans_le hu) ((mem_range.mp hj).trans_le hu) hh
  exact Prod.ext (add_right_cancel he) rfl

private theorem cost_step {h R u : ℕ} (hr : 1 ≤ R) (hrs : R ≤ s) (hu : 1 ≤ u) (hus : u ≤ s) :
    ∃ h' R' : ℕ, 1 ≤ R' ∧ R' ≤ s ∧ s^h' * R' ≤ s^h * R * u ∧
      2*h*s + R - 1 + (u-1) ≤ 2*h'*s + R' - 1 ∧ h' ≤ h+1 := by
  by_cases he : R*u ≤ s
  · have hmul : R + u ≤ R*u+1 := by nlinarith
    exact ⟨h,R*u,Nat.mul_pos hr hu,he, by rw [mul_assoc], by omega⟩
  · refine ⟨h+1,1,le_rfl,by omega,?_,?_,le_rfl⟩
    · rw [mul_one, pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.add_mul]
    omega

private theorem ratio_step {t k Z M : ℕ} (ht : 1 ≤ t) (htN : t ≤ N)
    (hZ : s^k ≤ Z) (hM : M*s^k ≤ Z*N^k) :
    ∃ k' : ℕ, s^k' ≤ Z * min t s ∧
      M*t*s^k' ≤ Z * min t s * N^k' := by
  rcases le_total t s with h | h
  · rw [min_eq_left h]
    exact ⟨k, hZ.trans (Nat.le_mul_of_pos_right _ ht), by
      rw [mul_right_comm M, mul_right_comm Z]; exact Nat.mul_le_mul_right _ hM⟩
  rw [min_eq_right h]
  refine ⟨k+1, by rw [pow_succ]; exact Nat.mul_le_mul_right _ hZ, ?_⟩
  calc
    _ = M*s^k*t*s := by rw [pow_succ]; ring
    _ ≤ Z*N^k*N*s := Nat.mul_le_mul_right _ (Nat.mul_le_mul hM htN)
    _ = _ := by rw [pow_succ]; ring

/-- A box of shifts with bounded boundary. Its size is at least s^d/I
when the generators span a subgroup of size at least N^d/I. -/
private theorem digit_box (hN : ∀ x : G, N • x = 0) (hs : 1 ≤ s) (hsN : s ≤ N)
    (Y A : Finset G) (B : ℕ) (ha : ∀ x ∈ A, (Y.filter fun y => y+x ∉ Y).card ≤ B) (d : ℕ) :
    ∃ (X : Finset G) (h R : ℕ), 1 ≤ R ∧ R ≤ s ∧ s^h * R ≤ X.card ∧
      (∀ z ∈ X, z ∈ AddSubgroup.closure (A : Set G)) ∧
      (∀ z ∈ X, (Y.filter fun y => y+z ∉ Y).card ≤ (2*h*s+R-1)*B) ∧
      (s^d ≤ X.card ∨ ∃ k : ℕ, s^k ≤ X.card ∧
        Nat.card (AddSubgroup.closure (A : Set G))*s^k ≤ X.card*N^k) ∧ h ≤ d := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨{0},0,1,le_rfl,hs,by simp,by simp,by simp,Or.inr ⟨0,by simp,?_⟩,by simp⟩
    simp
  | @insert x A hx ih =>
    obtain ⟨X,h,R,hr,hrs,hsize,hsub,hbd,hq,hhd⟩ :=
      ih (fun a ha' => ha a (mem_insert_of_mem ha'))
    rw [coe_insert, Set.insert_eq, AddSubgroup.closure_union, ← AddSubgroup.zmultiples_eq_closure]
    let K := AddSubgroup.closure (A : Set G)
    have hs' (z) (hz : z ∈ X) : z ∈ AddSubgroup.zmultiples x ⊔ K :=
      (show K ≤ AddSubgroup.zmultiples x ⊔ K from le_sup_right) (hsub z hz)
    by_cases hbig : s^d ≤ X.card
    · exact ⟨X,h,R,hr,hrs,hsize,hs',hbd,Or.inl hbig,hhd⟩
    have hlt : h < d := by
      by_contra! he
      exact hbig ((Nat.pow_le_pow_right hs he).trans
        ((Nat.le_mul_of_pos_right _ hr).trans hsize))
    obtain ⟨k,hk,hk'⟩ := hq.resolve_left hbig
    let q := QuotientAddGroup.mk' K
    let t := addOrderOf (q x)
    let u := min t s
    have ht : 1 ≤ t := addOrderOf_pos _
    have htN : t ≤ N := addOrderOf_le_of_nsmul_eq_zero (hs.trans hsN)
      (by rw [← map_nsmul, hN, map_zero])
    have hu : 1 ≤ u := le_min ht hs
    obtain ⟨h',R',hr',hrs',hsize',hcost,hh⟩ := cost_step (h := h) hr hrs hu (min_le_right ..)
    let Z := (X ×ˢ range u).image (fun z => z.1 + z.2 • x)
    have hz : Z.card = X.card*u := digit_step K x X hsub (min_le_left ..)
    have aux : ∀ z ∈ Z, z ∈ AddSubgroup.zmultiples x ⊔ K ∧
        (Y.filter fun y => y+z ∉ Y).card ≤ (2*h'*s+R'-1)*B := by
      intro z hmem
      obtain ⟨⟨w,i⟩,hw,rfl⟩ := mem_image.mp hmem
      obtain ⟨hw,hi⟩ := mem_product.mp hw
      constructor
      · exact AddSubgroup.add_mem _ (hs' w hw) (AddSubgroup.nsmul_mem _
          ((show AddSubgroup.zmultiples x ≤ AddSubgroup.zmultiples x ⊔ K from le_sup_left)
            (AddSubgroup.mem_zmultiples _)) _)
      apply (boundary_add Y w (i • x)).trans
      have hi' : i ≤ u-1 := by have := mem_range.mp hi; omega
      apply (Nat.add_le_add (hbd w hw) ((boundary_nsmul Y x i).trans
        (Nat.mul_le_mul hi' (ha _ (mem_insert_self ..))))).trans
      rw [← Nat.add_mul]
      apply Nat.mul_le_mul_right
      exact hcost
    have hcard := (Nat.mul_le_mul_right u hsize)
    rw [← hz] at hcard
    have hfinal := hsize'.trans hcard
    refine ⟨Z,h',R',hr',hrs',
      hfinal,
      fun z h => (aux z h).1, fun z h => (aux z h).2, Or.inr ?_,hh.trans hlt⟩
    obtain ⟨k',hk₁,hk₂⟩ := ratio_step ht htN hk hk'
    rw [hz]
    exact ⟨k',hk₁,(Nat.mul_le_mul_right _ (relative_size K x)).trans hk₂⟩

private theorem ratio_finish {Z M k : ℕ} (hs : 1 ≤ s) (hsN : s ≤ N) (hI : 1 ≤ I)
    (ht : N^d ≤ I*M) (hk : s^k ≤ Z) (hc : M*s^k ≤ Z*N^k) : s^d ≤ I*Z := by
  rcases le_total d k with h | h
  · exact ((Nat.pow_le_pow_right hs h).trans hk).trans (Nat.le_mul_of_pos_left _ hI)
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (hs.trans hsN) (n := k))
  calc
    _ = s^a * N^k * s^k := by rw [pow_add]; ring
    _ ≤ N^a * N^k * s^k := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsN _))
    _ = N^(k+a) * s^k := by rw [pow_add, mul_comm (N^k)]
    _ ≤ I*M*s^k := Nat.mul_le_mul_right _ ht
    _ ≤ _ := by rw [mul_assoc, mul_assoc]; exact Nat.mul_le_mul_left _ hc

/-- A single available shift grows any sufficiently small nonempty set. -/
theorem digit_growth (hN : ∀ x : G, N • x = 0) (hs : 1 ≤ s) (hsN : s ≤ N)
    (hd : d ≤ 3) (hI : 1 ≤ I) (Y A : Finset G) (hy : Y.Nonempty)
    (hg : N^d ≤ I * Nat.card (AddSubgroup.closure (A : Set G)))
    (hsize : 2*I*Y.card < s^d) :
    ∃ x ∈ A, Y.card < 14*s*(Y.filter fun y => y+x ∉ Y).card := by
  by_contra! h
  let B := Y.card / (14*s)
  have ha (x) (hx : x ∈ A) : (Y.filter fun y => y+x ∉ Y).card ≤ B :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 14*s)).mpr (by rw [mul_comm]; exact h x hx)
  obtain ⟨X,j,R,_,hr,_,_,hbd,hq,hj⟩ := digit_box hN hs hsN Y A B ha d
  have hl : s^d ≤ I * X.card := by
    rcases hq with hq | ⟨k,hk,hk'⟩
    · exact hq.trans (Nat.le_mul_of_pos_left _ hI)
    exact ratio_finish hs hsN hI hg hk hk'
  have hu : X.card ≤ 2 * Y.card := by
    rw [← Fintype.card_coe]
    apply many_shifts Y hy Subtype.val Subtype.val_injective
    intro z
    apply (Nat.mul_le_mul_left 2 (hbd z z.property)).trans
    rw [← mul_assoc]
    have ht := Nat.mul_le_mul_right s (Nat.mul_le_mul_left 2 (hj.trans hd))
    exact (Nat.mul_le_mul_right _ (show 2 * (2*j*s+R-1) ≤ 14*s by omega)).trans (Nat.mul_div_le ..)
  exact hsize.not_ge (hl.trans ((Nat.mul_le_mul_left I hu).trans (by rw [← mul_assoc,mul_comm I])))

end UniformCount
