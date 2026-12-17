module

public import CoprimeThirds.ForcedCycles

/-! # Primitivity from two rotations

Small blocks cannot cross the boundary of the long cycle, since a power
fixes every point outside and has long orbits inside. Large blocks all
meet the long cycle. Thus either the block size or the number of blocks
divides both exceptional set sizes.
-/

@[expose] public section
open Equiv Equiv.Perm Finset MulAction
open scoped Pointwise
namespace CoprimeThirds.Forced

variable {n b r q : ℕ} {σ : Perm (Fin n)} {H : Subgroup (Perm (Fin n))}

/-- Label every point by its unique block. The fibers have constant size
and translation by any subgroup element respects labels. -/
private theorem block_map (htrans : IsPretransitive H (Fin n))
    (himp : ¬ IsPreprimitive H (Fin n)) :
    ∃ (b : ℕ) (f : Fin n → Set (Fin n)), 1 < b ∧ b < n ∧ b ∣ n ∧
      (∀ x, #{y | f y = f x} = b) ∧ ∀ σ ∈ H, ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x := by
  classical
  have hex : ∃ B : Set (Fin n), IsBlock H B ∧ ¬ IsTrivialBlock B := by
    by_contra! h
    exact himp ⟨fun {B} => h B⟩
  obtain ⟨B,hB,hnt⟩ := hex
  obtain ⟨hsub,hne⟩ := not_or.mp hnt
  have hnt' := Set.not_subsingleton_iff.mp hsub
  have hp := (hB.isBlockSystem hnt'.nonempty).1.2
  choose f hf hu using hp
  refine ⟨B.ncard,f,Set.one_lt_ncard_iff_nontrivial.mpr hnt',?_,?_,?_,?_⟩
  · simpa [Set.ncard_univ] using Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr hne)
  · simpa using hB.ncard_dvd_card hnt'.nonempty
  · intro x
    have he : (↑({y | f y = f x} : Finset (Fin n)) : Set (Fin n)) = f x := by
      ext y
      simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h ▸ (hf y).2, fun h => (hu y _ ⟨(hf x).1, h⟩).symm⟩
    rw [← Set.ncard_coe_finset,he]
    obtain ⟨g,hg⟩ := (hf x).1
    rw [← hg,Set.ncard_smul_set]
  · intro σ hmem k x
    let g : H := ⟨σ ^ k, H.zpow_mem hmem k⟩
    change f (g • x) = g • f x
    apply Eq.symm
    apply hu
    refine ⟨?_, Set.smul_mem_smul_set_iff.mpr (hf x).2⟩
    obtain ⟨t,ht⟩ := (hf x).1
    exact ⟨g*t, (mul_smul g t B).trans (congrArg (g • ·) ht)⟩

open scoped Classical

variable {f : Fin n → Set (Fin n)}

/-- The number of blocks visited by a cycle divides the cycle length.
A power taking one point to another bijects the corresponding fibers. -/
private theorem image_dvd
    (hf : ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x)
    {s : Finset (Fin n)} (hs : σ.IsCycleOn s) (hp : s.Nonempty) :
    (s.image f).card ∣ s.card := by
  obtain ⟨x,hx⟩ := hp
  refine ⟨#{y ∈ s | f y = f x}, ?_⟩
  conv_lhs => rw [card_eq_sum_card_image f]
  rw [← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro B hB
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hB
  obtain ⟨k,hk⟩ := hs.2 hy hx
  apply card_equiv (σ ^ k)
  intro z
  have hmem : (σ ^ k) z ∈ s ↔ z ∈ s := by
    constructor
    · intro hz
      have h : (σ ^ (-k)) ((σ ^ k) z) ∈ s := by
        change _ ∈ (↑s : Set (Fin n))
        rw [← hs.range_zpow hz]
        exact Set.mem_range_self _
      simpa using h
    · intro hz
      change _ ∈ (↑s : Set (Fin n))
      rw [← hs.range_zpow hz]
      exact Set.mem_range_self _
  rw [mem_filter,mem_filter,hmem,← hk,hf,hf]
  exact and_congr_right' (MulAction.injective (σ ^ k)).eq_iff.symm

private theorem preimage_card
    (hb : ∀ x, #{y | f y = f x} = b) (s : Finset (Fin n)) :
    #{x | f x ∈ s.image f} = (s.image f).card * b := by
  have hmap : Set.MapsTo f ↑({x | f x ∈ s.image f} : Finset (Fin n)) ↑(s.image f) :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hmap, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro B hB
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hB
  rw [← hb x]
  congr 1
  ext y
  simp only [mem_filter,mem_univ,true_and]
  exact and_iff_right_of_imp (fun he => he.symm ▸ mem_image_of_mem f hx)

private lemma block_count (hb : ∀ x, #{y | f y = f x} = b) :
    n = #(univ.image f) * b := by
  simpa using preimage_card hb univ

private lemma Rotation.divisor {S : Finset (Fin n)} (h : Rotation σ S r)
    (hr : 0 < r) (hrq : r ≤ q) (hn : 2*q + q*(2*q+1) < n)
    (hb : ∀ x, #{y | f y = f x} = b)
    (hf : ∀ (k : ℤ) x, f ((σ ^ k) x) = (σ ^ k) • f x) :
    (if b ≤ 2*q then b else #(univ.image f)) ∣ 2*r := by
  have hs : r * (2*q+1) ≤ #S := by
    have := Nat.mul_le_mul_right (2*q+1) hrq
    rw [h.size]
    omega
  have hdn : (if b ≤ 2*q then b else #(univ.image f)) ∣ n := by
    split
    · exact dvd_of_mul_left_eq _ (block_count hb).symm
    · exact dvd_of_mul_right_eq _ (block_count hb).symm
  rw [← Nat.dvd_sub_iff_right (by omega : 2*r ≤ n) hdn, ← h.size]
  split
  next hsmall =>
    have he : ({x | f x ∈ S.image f} : Finset (Fin n)) = S := by
      ext x
      rw [mem_filter,and_iff_right (mem_univ x)]
      refine ⟨fun hx => ?_, mem_image_of_mem _⟩
      obtain ⟨y,hy,he⟩ := mem_image.mp hx
      by_contra hxs
      let g := fun k : ℕ => (σ ^ (r*k)) y
      have hsub : (range (2*q+1)).image g ⊆ ({z | f z = f x} : Finset (Fin n)) := by
        intro z hz
        obtain ⟨k,_,rfl⟩ := mem_image.mp hz
        have hf' (t : Fin n) : f ((σ ^ (r*k)) t) = (σ ^ (r*k)) • f t := by
          simpa only [zpow_natCast] using hf ↑(r*k) t
        rw [mem_filter,and_iff_right (mem_univ _)]
        unfold g
        rw [hf',he,← hf',h.fixed hxs]
      have hc := card_le_card hsub
      rw [card_image_of_injOn (h.inj hr hy hs),card_range,hb] at hc
      omega
    exact dvd_of_mul_left_eq _ (by rw [← preimage_card hb,he])
  next hlarge =>
    have he : univ.image f = S.image f := by
      apply Subset.antisymm _ (image_mono f (subset_univ _))
      intro B hB
      obtain ⟨x,_,rfl⟩ := mem_image.mp hB
      by_contra hbad
      have hsub : ({y | f y = f x} : Finset (Fin n)) ⊆ Sᶜ := fun y hy => mem_compl.mpr fun hy' =>
        hbad (mem_image.mpr ⟨y,hy',(mem_filter.mp hy).2⟩)
      have hc := card_le_card hsub
      rw [hb,card_compl,Fintype.card_fin,h.size] at hc
      omega
    rw [he]
    exact image_dvd hf h.cycle (card_pos.mp (by rw [h.size]; omega))

lemma primitive {τ : Perm (Fin n)} {S T : Finset (Fin n)}
    (ht : IsPretransitive H (Fin n)) (ho : Odd n) (hq : q.Prime) (hq' : 5 ≤ q)
    (hn : 2*q + q*(2*q+1) < n) (hσ : σ ∈ H) (hτ : τ ∈ H)
    (h3 : Rotation σ S 3) (hqrot : Rotation τ T q) :
    IsPreprimitive H (Fin n) := by
  by_contra himp
  obtain ⟨b,f,hb,hlt,hbn,hcard,hf⟩ := block_map ht himp
  let d := if b ≤ 2*q then b else #(univ.image f)
  have hdn : d ∣ n := by
    unfold d
    split
    · exact hbn
    · exact dvd_of_mul_right_eq _ (block_count hcard).symm
  have hd : 1 < d := by
    unfold d
    split
    · exact hb
    · by_contra! h
      have hh := Nat.mul_le_mul_right b h
      rw [← block_count hcard,one_mul] at hh
      omega
  have hd3 : d ∣ 6 := h3.divisor (by decide) (by omega : 3 ≤ q) hn hcard (hf σ hσ)
  have hdq : d ∣ 2*q := hqrot.divisor hq.pos le_rfl hn hcard (hf τ hτ)
  have hodd := ho.of_dvd_nat hdn
  rw [Nat.odd_iff] at hodd
  have he : d = 3 := by
    have := Nat.le_of_dvd (by decide : 0 < 6) hd3
    interval_cases d <;> first | rfl | omega
  rw [he] at hdq
  have hq3 := (Nat.prime_three.dvd_mul.mp hdq).resolve_left (by decide)
  exact (show q ≠ 3 by omega) (hq.eq_one_or_self_of_dvd 3 hq3 |>.resolve_left (by decide)).symm

end CoprimeThirds.Forced
