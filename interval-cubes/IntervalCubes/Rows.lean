module

public import IntervalCubes.Atoms

/-! Consider the image S of the original sum-free set after quotienting by
the sumset stabilizer. The equality S + S = Sᶜ makes the row structure
rigid. For any proper nontrivial subgroup there are at least two partially
filled cosets. If the total number of holes were smaller than the subgroup
order, each partial coset would be the double of the same thin coset. -/

@[expose] public section

open Finset
open scoped Pointwise

namespace IntervalCubes.Kneser

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {S X Y H : Finset G} {a b t : G}

structure Critical (S : Finset G) : Prop where
  size : 3 * #S = Fintype.card G + 1
  sums : S + S = Sᶜ
  rigid : ∀ t ∈ period S, t = 0

lemma Critical.free (h : Critical S) (ha : a ∈ S) (hb : b ∈ S) : a+b ∉ S :=
  mem_compl.mp (h.sums ▸ (show a+b ∈ S+S from mem_add.mpr ⟨a,ha,b,hb,rfl⟩))

def PartialRow (S Y : Finset G) (a : G) : Prop :=
  a ∈ S ∧ ∃ t ∈ period Y, a+t ∉ S

lemma PartialRow.decomp (h : Critical S) (ha : PartialRow S Y a) :
    ∃ b c, PartialRow S Y b ∧ PartialRow S Y c ∧ a-(b+c) ∈ period Y := by
  obtain ⟨ha,t,ht,hnt⟩ := ha
  obtain ⟨b,hb,c,hc,he⟩ := mem_add.mp (show a+t ∈ S+S by rw [h.sums]; exact mem_compl.mpr hnt)
  refine ⟨b,c,⟨hb,-t,period_neg ht,fun hh => h.free hh hc ?_⟩,
    ⟨hc,-t,period_neg ht,fun hh => h.free hb hh ?_⟩,?_⟩
  · rwa [add_right_comm,he,add_neg_cancel_right]
  · rwa [← add_assoc,he,add_neg_cancel_right]
  · rw [he,show a-(a+t) = -t by abel]
    exact period_neg ht

lemma Critical.two (h : Critical S) (hy : 2 ≤ #(period Y))
    (hp : #(period Y) < Fintype.card G) :
    ∃ a b, PartialRow S Y a ∧ PartialRow S Y b ∧ b-a ∉ period Y := by
  obtain ⟨x,hx,y,hy',hne⟩ := one_lt_card.mp hy
  have hn : x-y ∉ period S := fun he => hne (sub_eq_zero.mp (h.rigid _ he))
  rw [mem_period] at hn
  push Not at hn
  obtain ⟨a,ha,hat⟩ := hn
  have pa : PartialRow S Y a := ⟨ha,x-y,period_sub hx hy',hat⟩
  by_contra! he
  obtain ⟨b,c,pb,pc,hd⟩ := pa.decomp h
  have aj : a ∈ period Y := by
    have hh := period_neg (period_add hd (period_add (he a b pa pb) (he a c pa pc)))
    convert hh using 1
    abel
  have sub : S ⊆ period Y := by
    intro z hz
    have pz : PartialRow S Y z := ⟨hz,a,aj,h.free hz ha⟩
    simpa using period_add (he a z pa pz) aj
  have cs := card_le_card (add_subset_add sub sub)
  rw [h.sums,period_idem] at cs
  have dvd : #(period Y) ∣ Fintype.card G := by
    rw [← card_univ]
    exact period_dvd (by simp [subset_iff])
  have := card_add_card_compl S
  have := h.size
  exact hp.ne' (Nat.eq_of_dvd_of_lt_two_mul (by omega) dvd (by omega))

def row (S Y : Finset G) (a : G) : Finset G := S ∩ ({a} + period Y)

lemma pair_row (h : Critical S) (ha : a ∈ S) {c : G} (hd : a-(b+c) ∈ period Y) :
    #(row S Y b) + #(row S Y c) ≤ #(period Y) := by
  let Z := (row S Y c).image (fun z => a-z)
  have ez : #Z = #(row S Y c) := card_image_of_injective _ sub_right_injective
  have hdis : Disjoint (row S Y b) Z := by
    refine disjoint_left.mpr fun z hz hz' => ?_
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz'
    exact h.free (mem_inter.mp hz).1 (mem_inter.mp hw).1 (by simpa)
  have sub : row S Y b ∪ Z ⊆ {b} + period Y := by
    refine union_subset inter_subset_right fun z hz => ?_
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
    apply in_coset.mpr
    convert period_sub hd (in_coset.mp (mem_inter.mp hw).2) using 1
    abel
  have := card_le_card sub
  rwa [card_union_of_disjoint hdis,ez,card_singleton_add] at this

lemma two_rows (hb : b ∈ S) (hc : a ∈ S) (hn : b-a ∉ period Y) :
    2 * #(period Y) + #S ≤ #(S + period Y) + (#(row S Y b) + #(row S Y a)) := by
  let U := ({b} : Finset G) + period Y
  let V := ({a} : Finset G) + period Y
  have hd : Disjoint U V := coset_disjoint (fun e => hn (in_coset.mp (e ▸ in_own b Y)))
  have hi : (U ∪ V) ∩ S ⊆ row S Y b ∪ row S Y a := by
    intro z hz
    simp only [mem_union,mem_inter] at hz
    rcases hz with ⟨hz|hz,hs⟩
    · exact mem_union_left _ (mem_inter.mpr ⟨hs,hz⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨hs,hz⟩)
  have hc' := card_le_card (union_subset (union_subset
    (add_subset_add (singleton_subset_iff.mpr hb) Subset.rfl)
    (add_subset_add (singleton_subset_iff.mpr hc) Subset.rfl)) (extend S (zero_period Y)))
  have := (card_le_card hi).trans (card_union_le ..)
  have he := card_union_add_card_inter (U ∪ V) S
  rw [card_union_of_disjoint hd,show #U = _ from card_singleton_add b (period Y),
    show #V = _ from card_singleton_add a (period Y)] at he
  change #(U ∪ V ∪ S) ≤ _ at hc'
  omega

lemma Critical.expand (h : Critical S) (hy : 2 ≤ #(period Y))
    (hp : #(period Y) < Fintype.card G) : #S + #(period Y) ≤ #(S + period Y) := by
  by_contra! hn
  have f : ∀ a, PartialRow S Y a →
      ∃ b, a-(b+b) ∈ period Y ∧ b ∈ S ∧ 2 * #(row S Y b) ≤ #(period Y) := by
    intro a pa
    obtain ⟨b,c,pb,pc,hd⟩ := pa.decomp h
    have hc : c-b ∈ period Y := by
      by_contra he
      have := two_rows pc.1 pb.1 he
      have := pair_row h pa.1 hd
      omega
    have hh : a-(b+b) ∈ period Y := by
      convert period_add hd hc using 1
      abel
    exact ⟨b,hh,pb.1,by simpa [two_mul] using pair_row h pa.1 hh⟩
  obtain ⟨a,b,pa,pb,hab⟩ := h.two hy hp
  obtain ⟨x,hx,hs,h1⟩ := f a pa
  obtain ⟨y,hy,ht,h2⟩ := f b pb
  have hn' : y-x ∉ period Y := by
    intro he
    apply hab
    convert period_add (period_sub hy hx) (period_add he he) using 1
    abel
  have := two_rows ht hs hn'
  omega

end IntervalCubes.Kneser
