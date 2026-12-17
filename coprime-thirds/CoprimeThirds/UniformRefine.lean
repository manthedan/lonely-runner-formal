module

public import CoprimeThirds.UniformParts

/-! # Bounded partitions adapted to a finite list of sets and to primes -/

@[expose] public section
namespace CoprimeThirds.Removal
open Finset Finpartition

variable {α : Type} [DecidableEq α] [Fintype α]
variable {m : ℕ} [NeZero m]

def Respects (P : Finpartition (univ : Finset α)) (F : Finset (Finset α)) : Prop :=
  ∀ x y, P.part x = P.part y → ∀ U ∈ F, x ∈ U ↔ y ∈ U

lemma respects_atomise (F : Finset (Finset α)) : Respects (atomise univ F) F := by
  intro x y h U hu
  let P := atomise (univ : Finset α) F
  have hx : x ∈ P.part x := P.mem_part_self.mpr (mem_univ x)
  have hy : y ∈ P.part x := h.symm ▸ P.mem_part_self.mpr (mem_univ y)
  obtain ⟨Q,_,he⟩ := (mem_atomise.mp (P.part_mem.mpr (mem_univ x))).2
  rw [← he] at hx hy
  simp only [mem_filter] at hx hy
  exact (hx.2 U hu).symm.trans (hy.2 U hu)

omit [NeZero m] in
private lemma large_atom (L : ℕ) (a : ℝ) (ha : 0 < a) (F : Finset (Finset (ZMod m)))
    (hF : #F ≤ L) (T : Finset (ZMod m)) (ht : a * m < #T) :
    ∃ R ∈ (atomise T F).parts, a / 2^L * m ≤ (#R : ℝ) := by
  let P := atomise T F
  by_contra! h
  have hle : #P.parts ≤ 2^L :=
    (card_atomise_le).trans (Nat.pow_le_pow_right (by decide) hF)
  have hsum := sum_le_card_nsmul P.parts (fun S => (#S : ℝ)) (a / 2^L * m)
    (fun S hs => (h S hs).le)
  rw [← Nat.cast_sum, P.sum_card_parts, nsmul_eq_mul] at hsum
  apply ht.not_ge
  refine hsum.trans ?_
  calc
    _ ≤ (2:ℝ)^L * (a / 2^L * m) := by gcongr; exact_mod_cast hle
    _ = a * m := by field_simp

/-- The bound on the size of the partition is independent of the group. -/
lemma refine_sets (B L : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ K : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ (m : ℕ) [NeZero m], ∀ F : Finset (Finset (ZMod m)),
      #F ≤ L → ∃ P : Finpartition (univ : Finset (ZMod m)), #P.parts ≤ K ∧
        Respects P F ∧ ∃ E : Finset (ZMod m), (#E : ℝ) ≤ a * m ∧
        ∀ x ∉ E, b * m ≤ (#(P.part x) : ℝ) ∧ Adapted B (P.part x) := by
  let b : ℝ := (a / 2^L / Nat.factorial B)^3
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (1/b)
  refine ⟨2^(L+N),b,hb,?_⟩
  intro m inst F hF
  have hm := NeZero.pos m
  have hmain : ∀ j i : ℕ, N = i + j → ∀ D : Finset (Finset (ZMod m)), #D ≤ i →
      ∀ T : Finset (ZMod m), (#T : ℝ) + i * (b * m) ≤ m →
        (∀ U ∈ D, ∀ x ∈ T, x ∉ U) →
        (∀ x ∉ T, ∃ R ∈ D, x ∈ R ∧ b * m ≤ (#R : ℝ) ∧ Adapted B R ∧
          ∀ z ∈ R, z ∉ T ∧ ∀ U ∈ F ∪ D, z ∈ U ↔ x ∈ U) →
        ∃ P : Finpartition (univ : Finset (ZMod m)), #P.parts ≤ 2^(L+N) ∧
          Respects P F ∧ ∃ E : Finset (ZMod m), (#E : ℝ) ≤ a * m ∧
          ∀ x ∉ E, b * m ≤ (#(P.part x) : ℝ) ∧ Adapted B (P.part x) := by
    intro j
    induction j with
    | zero =>
      intro i hji D hd T ht hD hdT
      have hn : 1 < (i:ℝ) * b := (div_lt_iff₀ hb).mp (hN.trans_le (by exact_mod_cast (show N ≤ i by omega)))
      have he := mul_lt_mul_of_pos_right hn (by positivity : 0 < (m:ℝ))
      exfalso
      linarith [Nat.cast_nonneg (α:=ℝ) #T]
    | succ j ih =>
    intro i hji D hd T ht hD hdT
    have hin : i < N := by
      by_contra! hi
      have hn : 1 < (i:ℝ) * b := (div_lt_iff₀ hb).mp (hN.trans_le (by exact_mod_cast hi))
      have he := mul_lt_mul_of_pos_right hn (by positivity : 0 < (m:ℝ))
      linarith [Nat.cast_nonneg (α:=ℝ) #T]
    by_cases hT : (#T : ℝ) ≤ a * m
    · let P := atomise (univ : Finset (ZMod m)) (F ∪ D)
      refine ⟨P, card_atomise_le.trans (Nat.pow_le_pow_right (by decide)
        ((card_union_le ..).trans (Nat.add_le_add hF (hd.trans hin.le)))),
        fun x y he U hu => respects_atomise _ x y he _ (mem_union_left D hu), T,hT,?_⟩
      intro x hx
      obtain ⟨R,hr,hxR,hR,hA,hc⟩ := hdT x hx
      have he : P.part x = R := by
        ext z
        rw [P.mem_part_iff_part_eq_part (mem_univ z) (mem_univ x)]
        constructor
        · exact fun hz => (respects_atomise _ z x hz R (mem_union_right F hr)).mpr hxR
        intro hz
        have hj : z ∈ P.part x := by
          obtain ⟨Q,_,he⟩ := (mem_atomise.mp (P.part_mem.mpr (mem_univ x))).2
          have hx' := P.mem_part_self.mpr (mem_univ x)
          rw [← he] at hx' ⊢
          simp only [mem_filter] at hx' ⊢
          exact ⟨mem_univ _, fun U hu =>
            (hx'.2 U hu).trans ((hc z hz).2 U hu).symm⟩
        exact P.part_eq_of_mem (P.part_mem.mpr (mem_univ _)) hj
      rwa [he, and_iff_left hA]
    obtain ⟨R,hR,hr⟩ := large_atom L a ha _ hF T (lt_of_not_ge hT)
    obtain ⟨S,hs,hsize,hA⟩ := extract B (a/2^L) (by positivity) R hr
    have hst := hs.trans ((atomise T F).subset hR)
    have hcard := congrArg (Nat.cast : ℕ → ℝ) (card_sdiff_add_card_eq_card hst)
    rw [Nat.cast_add] at hcard
    change b * m ≤ (#S : ℝ) at hsize
    refine ih (i+1) (by omega) (insert S D) ((card_insert_le ..).trans (Nat.succ_le_succ hd))
      (T \ S) (by push_cast; linarith) ?_ ?_
    · intro U hu x hx
      rcases mem_insert.mp hu with rfl|hu
      · exact (mem_sdiff.mp hx).2
      exact hD U hu x (mem_sdiff.mp hx).1
    intro x hx
    by_cases hxs : x ∈ S
    · refine ⟨S,mem_insert_self ..,hxs,hsize,hA,?_⟩
      intro z hz
      refine ⟨by simp [hz], ?_⟩
      intro U hu
      rcases mem_union.mp hu with hu|hu
      · obtain ⟨Q,_,he⟩ := (mem_atomise.mp hR).2
        have hz' := hs hz
        have hx' := hs hxs
        rw [← he] at hz' hx'
        simp only [mem_filter] at hz' hx'
        exact (hz'.2 U hu).symm.trans (hx'.2 U hu)
      rcases mem_insert.mp hu with rfl|hu
      · simp [hz,hxs]
      -- Old selected parts are disjoint from the remaining set.
      simp [hD _ hu z (hst hz), hD _ hu x (hst hxs)]
    · obtain ⟨A,hA',hxa,hc,ha',he⟩ := hdT x (fun h => hx (mem_sdiff.mpr ⟨h,hxs⟩))
      refine ⟨A,mem_insert_of_mem hA',hxa,hc,ha',?_⟩
      intro z hz
      obtain ⟨hnt,hz'⟩ := he z hz
      refine ⟨fun h => hnt (mem_sdiff.mp h).1,?_⟩
      intro U hu
      rcases mem_union.mp hu with hu|hu
      · exact hz' U (mem_union_left _ hu)
      rcases mem_insert.mp hu with rfl|hu
      · simp [hxs,show z ∉ U from fun h => hnt (hst h)]
      exact hz' U (mem_union_right _ hu)
  exact hmain N 0 (by simp) ∅ (by simp) univ (by simp [ZMod.card]) (by simp) (by simp)


end CoprimeThirds.Removal
