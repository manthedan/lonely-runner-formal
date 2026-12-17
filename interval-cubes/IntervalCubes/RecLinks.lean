module

public import IntervalCubes.Definitions

/-! The symmetric link with its midpoint deleted. A pair is oriented
according to whether the sum of its representatives is below the modulus. -/

@[expose] public section

namespace IntervalCubes.Rec

open Finset

def total (t : ℕ × ℕ × ℕ) : ℕ := t.1 + t.2.1 + t.2.2

def layer (A : Finset ℕ) (m : ℕ) := (cubes A).filter (fun t => total t = m)

def fibre (A : Finset ℕ) (m x : ℕ) := (layer A m).filter (fun t => t.1 = x)

variable {A : Finset ℕ} {m : ℕ}

lemma link_lower (hm : 0 < m) :
    2 * #(A ∩ Icc 1 m) ≤ #(link A m) + m + 1 := by
  let B := A ∩ Ico 1 m
  let C := B.image (fun x => m - x)
  have hB : A ∩ Icc 1 m ⊆ insert m B := by
    simp only [B, subset_iff, mem_insert, mem_inter, mem_Icc, mem_Ico]
    grind
  have hC : #C = #B := by
    apply card_image_iff.mpr
    simp only [Set.InjOn, mem_coe, B, mem_inter, mem_Ico]
    omega
  have hU : B ∪ C ⊆ Ico 1 m := by
    simp only [B, C, subset_iff, mem_union, mem_inter, mem_image, mem_Ico]
    grind
  have hI : B ∩ C ⊆ link A m := by
    simp only [B, C, link, subset_iff, mem_filter, mem_inter, mem_image, mem_Ico]
    grind
  have h₁ := (card_le_card hB).trans (card_insert_le ..)
  have h₂ := card_le_card hU
  rw [Nat.card_Ico] at h₂
  have := card_inter_add_card_union B C
  have := card_le_card hI
  omega

variable [NeZero m]

def core (A : Finset ℕ) (m : ℕ) [NeZero m] : Finset (ZMod m) :=
  univ.filter fun v => v.val ∈ link A m ∧ v.val + v.val ≠ m

variable {v w : ZMod m}

lemma core_mem (hv : v ∈ core A m) :
    0 < v.val ∧ v.val < m ∧ v.val ∈ A ∧ m - v.val ∈ A ∧ v.val + v.val ≠ m := by
  simp only [core, link, mem_filter, mem_univ, true_and, mem_Ico] at hv
  exact ⟨hv.1.1.1, hv.1.1.2, hv.1.2.1, hv.1.2.2, hv.2⟩

lemma neg_val (hv : v ∈ core A m) : (-v).val = m - v.val := by
  have : NeZero v := ⟨(ZMod.val_ne_zero v).mp (core_mem hv).1.ne'⟩
  exact ZMod.val_neg_of_ne_zero v

lemma core_neg (hv : v ∈ core A m) : -v ∈ core A m := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := core_mem hv
  simp only [core, link, mem_filter, mem_univ, true_and, mem_Ico, neg_val hv,
    Nat.sub_sub_self h2.le]
  exact ⟨⟨⟨by omega, by omega⟩, h4, h3⟩, by omega⟩

lemma core_loss (A : Finset ℕ) (m : ℕ) [NeZero m] : #(link A m) ≤ #(core A m) + 1 := by
  have hs : link A m ⊆ insert (m / 2) ((core A m).image ZMod.val) := by
    intro i hi
    rw [mem_insert]
    by_cases he : i + i = m
    · exact .inl (by omega)
    have lt : i < m := (mem_Ico.mp (mem_filter.mp hi).1).2
    have e : (i : ZMod m).val = i := ZMod.val_natCast_of_lt lt
    exact .inr (mem_image.mpr ⟨i, by simp [core, e, hi, he], e⟩)
  exact (card_le_card hs).trans ((card_insert_le ..).trans (Nat.add_le_add_right card_image_le 1))

def short (A : Finset ℕ) (v : ZMod m) :=
  (core A m).filter fun w => w + v ∈ core A m ∧ w.val + v.val < m

lemma proper_mem (hm : m ∈ A) (hv : v ∈ core A m) (hw : w ∈ short A v)
    (h₁ : w.val ≠ v.val) (h₂ : w.val ≠ m - 2 * v.val)
    (h₃ : w.val ≠ (m - v.val) / 2) :
    (v.val, w.val, m - (w.val + v.val)) ∈ fibre A m v.val := by
  obtain ⟨hw, hc, hlt⟩ := mem_filter.mp hw
  obtain ⟨hx, _, hxa, hxb, hxx⟩ := core_mem hv
  obtain ⟨hy, _, hya, hyb, hyy⟩ := core_mem hw
  obtain ⟨_, _, hza, hzb, hzz⟩ := core_mem hc
  rw [ZMod.val_add_of_lt hlt] at hza hzb hzz
  have hxz : v.val + (m - (w.val + v.val)) = m - w.val := by omega
  have hyz : w.val + (m - (w.val + v.val)) = m - v.val := by omega
  have hsum : v.val + w.val + (m - (w.val + v.val)) = m := by omega
  simp only [fibre, layer, total, cubes, mem_filter, mem_product, hsum, hxz, hyz]
  refine ⟨⟨⟨⟨hxa, hya, hzb⟩, hx, hy, by omega, by rwa [add_comm], hyb, hxb, hm, ?_⟩, trivial⟩, trivial⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or, not_false_eq_true, and_true]
  omega

lemma short_bound (hm : m ∈ A) (hv : v ∈ core A m) :
    #(short A v) ≤ #(fibre A m v.val) + 3 := by
  let F := (fibre A m v.val).image (fun t => t.2.1)
  have hs : (short A v).image ZMod.val ⊆
      insert v.val (insert (m - 2 * v.val) (insert ((m - v.val) / 2) F)) := by
    intro i hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi
    simp only [mem_insert]
    refine or_iff_not_imp_left.mpr fun h₁ => or_iff_not_imp_left.mpr fun h₂ =>
      or_iff_not_imp_left.mpr fun h₃ => ?_
    exact mem_image.mpr ⟨_, proper_mem hm hv hw h₁ h₂ h₃, rfl⟩
  have h := card_le_card hs
  rw [card_image_of_injective _ (ZMod.val_injective m)] at h
  have hF : #F ≤ #(fibre A m v.val) := card_image_le
  have := card_insert_le ((m - v.val) / 2) F
  have := card_insert_le (m - 2 * v.val) (insert ((m - v.val) / 2) F)
  have := card_insert_le v.val (insert (m - 2 * v.val) (insert ((m - v.val) / 2) F))
  omega

end IntervalCubes.Rec
