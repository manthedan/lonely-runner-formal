module

public import IntervalCubes.RecLinks

/-! A bound uniform in the total, using only a constant number of
degeneracies per fixed generator and orientation. -/

@[expose] public section

namespace IntervalCubes.Rec

open Finset
open scoped Pointwise

variable {m : ℕ} [NeZero m] {V : Finset (ZMod m)} {v : ZMod m} {A : Finset ℕ}

def overlap (V : Finset (ZMod m)) (v : ZMod m) := #(V ∩ (V + {v}))

omit [NeZero m] in
lemma overlap_shift (V : Finset (ZMod m)) (x y : ZMod m) :
    #((V + {x}) ∩ (V + {x + y})) = overlap V y := by
  unfold overlap
  rw [← card_add_singleton (V ∩ (V + {y})) x, inter_add_singleton, add_assoc,
    singleton_add_singleton, add_comm y x]

omit [NeZero m] in
lemma overlap_neg (V : Finset (ZMod m)) (x : ZMod m) : overlap V (-x) = overlap V x := by
  rw [← overlap_shift V x (-x), add_neg_cancel, inter_comm]
  rw [show V + ({0} : Finset (ZMod m)) = V from add_zero V]; rfl

lemma orient (hv : v ∈ core A m) :
    overlap (core A m) v ≤ #(short A v) + #(short A (-v)) := by
  let U := short A v ∪ (short A (-v)).image Neg.neg
  have sub : core A m ∩ (core A m + {v}) ⊆ U + {v} := by
    intro x hx
    obtain ⟨hx,h⟩ := mem_inter.mp hx
    obtain ⟨w,hw,y,hy,rfl⟩ := mem_add.mp h
    have he := mem_singleton.mp hy
    subst y
    refine mem_add.mpr ⟨w,?_,v,mem_singleton_self _,rfl⟩
    by_cases hlt : w.val + v.val < m
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,hx,hlt⟩)
    refine mem_union_right _ (mem_image.mpr ⟨-w,mem_filter.mpr
      ⟨core_neg hw, by simpa [neg_add, add_comm] using core_neg hx, ?_⟩,neg_neg w⟩)
    have hn : w.val + v.val ≠ m := by
      intro he
      have hpos := (core_mem hx).1
      simp [ZMod.val_add, he] at hpos
    rw [neg_val hw, neg_val hv]
    have := (core_mem hw).2.1
    have := (core_mem hv).2.1
    omega
  have h := card_le_card sub
  rw [card_add_singleton] at h
  exact h.trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))

lemma overlap_le (hm : m ∈ A) (hv : v ∈ core A m) :
    overlap (core A m) v ≤ #(fibre A m v.val) + #(fibre A m (-v).val) + 6 := by
  have := orient hv
  have := short_bound hm hv
  have := short_bound hm (core_neg hv)
  omega

omit [NeZero m] in
lemma count_first (D : Finset (ZMod m)) (f : ZMod m → ℕ)
    (hf : Function.Injective f) :
    ∑ v ∈ D, #(fibre A m (f v)) ≤ #(layer A m) := by
  have h := sum_card_fiberwise_eq_card_filter (layer A m) (D.image f) Prod.fst
  rw [sum_image hf.injOn] at h
  exact h.le.trans (card_filter_le ..)

lemma overlap_sum (hm : m ∈ A) (D : Finset (ZMod m)) (hd : D ⊆ core A m) :
    ∑ v ∈ D, overlap (core A m) v ≤ 2 * #(layer A m) + 6 * #D := by
  have h := sum_le_sum (s := D) fun v hv => overlap_le hm (hd hv)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h
  have h₁ := count_first (A := A) D _ (ZMod.val_injective m)
  have h₂ := count_first (A := A) D (fun x => (-x).val)
    ((ZMod.val_injective m).comp neg_injective)
  omega

lemma triple_cover (V : Finset (ZMod m)) (x y : ZMod m) :
    3 * #V ≤ m + overlap V x + overlap V y + overlap V (x+y) := by
  let B := V + {x}
  let C := V + {x+y}
  have h := card_le_univ ((V ∪ B) ∪ C)
  rw [ZMod.card] at h
  have hI : #((V ∪ B) ∩ C) ≤ #(V ∩ C) + #(B ∩ C) := by
    rw [union_inter_distrib_right]
    exact card_union_le ..
  have := card_inter_add_card_union V B
  have := card_inter_add_card_union (V ∪ B) C
  have hb : #B = #V := card_add_singleton V x
  have hc : #C = #V := card_add_singleton V (x+y)
  have hbc : #(B ∩ C) = overlap V y := overlap_shift V x y
  change 3 * #V ≤ m + #(V ∩ B) + overlap V y + #(V ∩ C)
  omega

noncomputable def sparse (V : Finset (ZMod m)) (K : ℝ) :=
  V.filter (fun v => (overlap V v : ℝ) < K)

lemma sparse_free (V : Finset (ZMod m)) (K : ℝ) (hv : (m : ℝ) / 3 + K < #V) :
    Disjoint (sparse V K) (sparse V K + sparse V K) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
  have hc : 3 * (#V : ℝ) ≤ m + (overlap V a : ℝ) + overlap V b + overlap V (a+b) := by
    exact_mod_cast triple_cover V a b
  linarith [(mem_filter.mp ha).2, (mem_filter.mp hb).2, (mem_filter.mp hx).2]

lemma sparse_loss (hm : m ∈ A) {K : ℝ} (hK : 10^12 ≤ K)
    (hp : (#(layer A m) : ℝ) ≤ 0.001 * K^2) :
    (#(link A m) : ℝ) - #(sparse (core A m) K) < 0.003 * K := by
  let V := core A m
  let D := V \ sparse V K
  have h₁ : (#D : ℝ) * K ≤ 2 * (#(layer A m) : ℝ) + 6 * #D := by
    calc
      _ = ∑ _v ∈ D, K := by simp
      _ ≤ ∑ v ∈ D, (overlap V v : ℝ) := by
        refine sum_le_sum fun v hv => le_of_not_gt fun h => ?_
        obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
        exact hn (mem_filter.mpr ⟨hv,h⟩)
      _ ≤ _ := by exact_mod_cast overlap_sum hm D sdiff_subset
  have h₂ : (#D : ℝ) + 1 < 0.003 * K := by
    by_contra! bad
    have hx : 0 ≤ ((#D : ℝ) + 1 - 0.003 * K) * (K - 6) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have he : (#D : ℝ) + #(sparse V K) = #V := by
    exact_mod_cast card_sdiff_add_card_eq_card (filter_subset _ V)
  have h₃ : (#(link A m) : ℝ) ≤ #V + (1 : ℝ) := by exact_mod_cast core_loss A m
  change (#(link A m) : ℝ) - #(sparse V K) < 0.003 * K
  linarith

lemma clean_link (hm : m ∈ A) {K : ℝ} (hK : 10^12 ≤ K)
    (hp : (#(layer A m) : ℝ) ≤ 0.001 * K^2)
    (ha : (m : ℝ) / 3 + 1.9 * K < #(link A m)) : Clean A K m := by
  let V := core A m
  have hloss := sparse_loss hm hK hp
  have hs : (m : ℝ) / 3 + K < #(sparse V K) := by unfold V; linarith
  have hv : (m : ℝ) / 3 + K < #V :=
    hs.trans_le (Nat.cast_le.mpr (card_le_card (filter_subset _ V)))
  refine ⟨NeZero.pos _, sparse V K, sparse_free V K hv, ?_, ?_, hs, hloss⟩
  · intro v h
    obtain ⟨hv,hr⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨core_neg hv, by rwa [overlap_neg]⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (mem_filter.mp (mem_filter.mp hv).1).2.1

end IntervalCubes.Rec
