module

public import EvenCubes.Prefix
public import EvenCubes.PrimitiveRemoval
public import EvenCubes.Cyclic

/-! # A common finite pair estimate for the first step (§5)

For any shift y ≤ x, use only pairs (v,v+y) whose second
entry lies in (x,n). The first coordinate omits a prefix of length x-y
and a tail of length y. Thus both coordinates have a full length-x
baseline, without a separate estimate for double holes. -/

@[expose] public section
namespace EvenCubes.Counts
open Finset

variable {k n x y t : ℕ} [NeZero k] {A : Finset ℕ}

def row (A : Finset ℕ) (r : ZMod k) := A.filter fun v : ℕ => (v : ZMod k) = r

omit [NeZero k] in
@[simp] theorem mem_row {v : ℕ} {r : ZMod k} : v ∈ row A r ↔ v ∈ A ∧ (v : ZMod k) = r :=
  mem_filter

def holes (n : ℕ) (A : Finset ℕ) := Ioo 0 n \ A

@[simp] theorem mem_holes {v : ℕ} : v ∈ holes n A ↔ (0 < v ∧ v < n) ∧ v ∉ A :=
  by simp [holes]

theorem holes_symm (hA : Symmetric n A) : Symmetric n (holes n A) := by
  intro v hv
  obtain ⟨⟨hv,hl⟩,ha⟩ := mem_holes.mp hv
  refine ⟨hv,hl,mem_holes.mpr ⟨by omega,fun h => ha ?_⟩⟩
  simpa [Nat.sub_sub_self hl.le] using (hA _ h).2.2

omit [NeZero k] in
theorem row_neg (hA : Symmetric n A) (hd : k ∣ n) (r : ZMod k) :
    #(row A (-r)) = #(row A r) := by
  have aux (i : ZMod k) : #(row A i) ≤ #(row A (-i)) := by
    apply card_le_card_of_injOn (n - ·)
    · intro v hv
      obtain ⟨ha,hr⟩ := mem_row.mp hv
      exact mem_row.mpr ⟨(hA _ ha).2.2, by
        rw [Nat.cast_sub (hA _ ha).2.1.le, (ZMod.natCast_eq_zero_iff ..).mpr hd, hr, zero_sub]⟩
    · intro v hv u hu h
      have := (hA _ (mem_row.mp hv).1).2.1
      have := (hA _ (mem_row.mp hu).1).2.1
      dsimp at h
      omega
  exact le_antisymm (by simpa using aux (-r)) (aux r)

theorem row_range (r : ZMod k) (t : ℕ) :
    t ≤ k * (#(row (range t) r) + 1) ∧ k * #(row (range t) r) ≤ t + k := by
  have he : row (range k) r = {r.val} := by
    ext v
    simp only [mem_row, mem_range, mem_singleton]
    constructor
    · rintro ⟨h,rfl⟩
      exact (ZMod.val_natCast_of_lt h).symm
    · rintro rfl
      exact ⟨ZMod.val_lt _, ZMod.natCast_zmod_val _⟩
  have hp : Function.Periodic (fun v : ℕ => (v : ZMod k) = r) k := by
    intro v
    simp
  unfold row at *
  simpa only [he, card_singleton, mul_one] using periodic_prefix _ (NeZero.pos k) hp t

theorem row_interval (r : ZMod k) (x n : ℕ) :
    n ≤ x + k * (#(row (Ioo x n) r) + 3) := by
  have hs : row (range n) r ⊆ row (range (x+1)) r ∪ row (Ioo x n) r := by
    intro v hv
    simp only [mem_row, mem_range, mem_union, mem_Ioo] at *
    grind
  have h := Nat.mul_le_mul_left k ((card_le_card hs).trans (card_union_le ..))
  rw [mul_add] at h
  have h₁ := (row_range r n).1
  have h₂ := (row_range r (x+1)).2
  rw [mul_add,mul_one] at h₁
  rw [mul_add]
  have := NeZero.pos k
  omega

omit [NeZero k] in
theorem pair_count (hA : Symmetric n A) (hy : y ≤ x) (hx : x < n) (r : ZMod k) :
    #(row (Ioo x n) (r+(y : ZMod k))) + #(row (holes (x-y) A) r) +
        #(row (holes y A) ((n : ZMod k)-r)) + #(row (holes x A) (r+(y : ZMod k))) ≤
    #(row (holes n A) r) + #(row (holes n A) (r+(y : ZMod k))) +
      #(row (link (n-y) A) r) := by
  let T := row (Ioo x n) (r+(y : ZMod k))
  let B := row (holes n A) r
  let J := row (holes n A) (r+(y : ZMod k))
  let L := B.filter fun v => x-y < v ∧ v < n-y
  let R := J.filter fun v => x < v
  let P := row (holes (x-y) A) r
  let Q := row (holes y A) ((n : ZMod k)-r)
  let W := Q.image (n - ·)
  let U := row (holes x A) (r+(y : ZMod k))
  let V := row (link (n-y) A) r
  have hw (v : ℕ) (hv : v ∈ W) : n-y < v ∧ v ∈ B := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    obtain ⟨ha,hr⟩ := mem_row.mp ha
    obtain ⟨ha,hb⟩ := mem_holes.mp ha
    have han : a ≤ n := by omega
    refine ⟨by omega,mem_row.mpr ⟨(holes_symm hA a (mem_holes.mpr ⟨by omega,hb⟩)).2.2,?_⟩⟩
    rw [Nat.cast_sub han,hr,sub_sub_cancel]
  have hq : #W = #Q := by
    apply card_image_of_injOn
    intro a ha b hb h
    have := (mem_holes.mp (mem_row.mp ha).1).1
    have := (mem_holes.mp (mem_row.mp hb).1).1
    dsimp at h
    omega
  have hL : #L + #P + #W ≤ #B := by
    rw [← card_union_of_disjoint, ← card_union_of_disjoint]
    · apply card_le_card
      intro v hv
      rcases mem_union.mp hv with h|h
      · simp [L,B,P] at h ⊢
        grind
      exact (hw _ h).2
    · apply disjoint_left.mpr
      intro v hv hu
      have := (hw _ hu).1
      simp [L,P] at hv
      grind
    · apply disjoint_left.mpr
      intro v hv hu
      simp [L,P] at hv hu
      omega
  have hR : #R + #U ≤ #J := by
    rw [← card_union_of_disjoint]
    · apply card_le_card
      intro v hv
      simp [R,U,J] at hv ⊢
      grind
    · apply disjoint_left.mpr
      intro v hv hu
      simp [R,U] at hv hu
      omega
  have hs : T ⊆ L.image (· + y) ∪ R ∪ V.image (· + y) := by
    intro v hv
    obtain ⟨hv,hr⟩ := mem_row.mp hv
    obtain ⟨h₁,h₂⟩ := mem_Ioo.mp hv
    have he : v-y+y = v := by omega
    have hcast : ((v-y : ℕ) : ZMod k) = r := by
      rw [Nat.cast_sub (by omega : y ≤ v),hr,add_sub_cancel_right]
    by_cases ha : v ∈ A
    · by_cases hb : v-y ∈ A
      · refine mem_union_right _ (mem_image.mpr ⟨v-y,mem_row.mpr ⟨?_,hcast⟩,he⟩)
        exact (mem_link_iff_add hA).mpr ⟨hb,by rwa [he]⟩
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨v-y,mem_filter.mpr ⟨mem_row.mpr ⟨mem_holes.mpr ⟨by omega,hb⟩,hcast⟩,by omega⟩,he⟩))
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_row.mpr ⟨mem_holes.mpr ⟨by omega,ha⟩,hr⟩,h₁⟩))
  have hc := (card_le_card hs).trans (card_union_le ..)
  have hu := card_union_le (L.image (· + y)) R
  have hi : #(L.image (· + y)) ≤ #L := card_image_le
  have hj : #(V.image (· + y)) ≤ #V := card_image_le
  change #T + #P + #Q + #U ≤ #B + #J + #V
  omega

end EvenCubes.Counts
