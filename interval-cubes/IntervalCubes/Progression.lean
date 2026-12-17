module

public import IntervalCubes.ProgStep
public import IntervalCubes.Definitions

/-! Determination of the start and length of the critical progression. -/

@[expose] public section
open Finset
open scoped Pointwise
namespace IntervalCubes.Kneser

variable {d : ℕ} [NeZero d] {S : Finset (ZMod d)} {t u : ZMod d}

private lemma single_run (h : Critical S) (hu : u*t = 1)
    (hs : #(S ∪ (S + {t})) ≤ #S + 1) :
    ∃ L R : ℕ, L ≤ R ∧ R < d ∧ #S ≤ R + 1 - L ∧
      (∀ v ∈ S, (u*v).val ∈ Icc L R) ∧ (∀ n ∈ Icc L R, (n : ZMod d)*t ∈ S) := by
  let V := S.image (fun v => (u*v).val)
  have hunit := IsUnit.of_mul_eq_one _ hu
  have hc : #V = #S := card_image_of_injective _ (fun _ _ he =>
    hunit.mul_right_inj.mp (ZMod.val_injective d he))
  have hsiz := h.size
  rw [ZMod.card] at hsiz
  have hne : V.Nonempty := card_pos.mp (by omega)
  let L := V.min' hne
  let R := V.max' hne
  have hL : L ∈ V := min'_mem V hne
  have hR : R ∈ V := max'_mem V hne
  have sub : V ⊆ Icc L R := fun x hx =>
    mem_Icc.mpr ⟨min'_le _ _ hx, le_max' _ _ hx⟩
  have hLR := (mem_Icc.mp (sub hL)).2
  have hRd : R < d := by
    obtain ⟨v, -, he⟩ := mem_image.mp hR
    exact he ▸ ZMod.val_lt _
  have rep : ∀ n ∈ V, (n : ZMod d)*t ∈ S := by
    intro n hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
    rwa [ZMod.natCast_zmod_val, mul_comm u v, mul_assoc, hu, mul_one]
  have hLpos : 0 < L := by
    by_contra! he
    have hz : (0 : ZMod d) ∈ S := by simpa [show L = 0 by omega] using rep L hL
    exact h.free hz hz (by simpa)
  have hstart : (L : ZMod d)*t ∈ S \ (S + {t}) := by
    refine mem_sdiff.mpr ⟨rep _ hL, ?_⟩
    intro h'
    obtain ⟨v,hv,w,hw,he⟩ := mem_add.mp h'
    rw [mem_singleton.mp hw] at he
    have he' : u*v = ((L-1 : ℕ) : ZMod d) := by
      rw [Nat.cast_sub hLpos, Nat.cast_one, eq_sub_of_add_eq he]
      rw [mul_sub, mul_left_comm u, hu, mul_one]
    have hlt : L-1 < d := by omega
    have hh := (mem_Icc.mp (sub (mem_image_of_mem (fun v => (u*v).val) hv))).1
    rw [he', ZMod.val_natCast_of_lt hlt] at hh
    omega
  have hcard : #(S \ (S + {t})) ≤ 1 := by
    have he := card_sdiff_add_card S (S + {t})
    rw [card_add_singleton] at he
    omega
  refine ⟨L, R, hLR, hRd, ?_, fun v hv => sub (mem_image_of_mem _ hv), ?_⟩
  · simpa [hc, Nat.card_Icc] using card_le_card sub
  · intro n hn
    obtain ⟨hLn, hnR⟩ := mem_Icc.mp hn
    refine Nat.decreasingInduction' (motive := fun k => (k : ZMod d)*t ∈ S) ?_ hnR (rep _ hR)
    intro k hk hnk hnext
    by_contra hbad
    have hn' : ((k+1 : ℕ) : ZMod d)*t ∈ S \ (S + {t}) := by
      refine mem_sdiff.mpr ⟨hnext, ?_⟩
      intro hh
      obtain ⟨v,hv,w,hw,he⟩ := mem_add.mp hh
      rw [mem_singleton.mp hw, Nat.cast_succ, add_mul, one_mul] at he
      exact hbad ((add_right_cancel he) ▸ hv)
    have he := card_le_one_iff.mp hcard hstart hn'
    have hinj := IsUnit.of_mul_eq_one u ((mul_comm t u).trans hu)
    have he' := congrArg ZMod.val (hinj.mul_left_inj.mp he)
    rw [ZMod.val_natCast_of_lt (show L < d by omega),
      ZMod.val_natCast_of_lt (show k+1 < d by omega)] at he'
    omega

private lemma run_bounds (h : Critical S) {L R : ℕ} (hl : L ≤ R) (hr : R < d)
    (hs : #S ≤ R + 1 - L) (hin : ∀ n ∈ Icc L R, (n : ZMod d)*t ∈ S) :
    d < 3 * L ∧ 3 * R < 2 * d := by
  have hL := hin L (mem_Icc.mpr ⟨le_rfl,hl⟩)
  have hR := hin R (mem_Icc.mpr ⟨hl,le_rfl⟩)
  have h₁ : R < L+L := by
    by_contra! he
    have hm := hin (L+L) (mem_Icc.mpr ⟨by omega,he⟩)
    rw [Nat.cast_add, add_mul] at hm
    exact h.free hL hL hm
  have h₂ : R+R < L+d := by
    by_contra! he
    have hm := hin (L+d-R) (mem_Icc.mpr ⟨by omega,by omega⟩)
    apply h.free hm hR
    rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel (by omega), Nat.cast_add,
      ZMod.natCast_self, add_zero]
    exact hL
  have hsize := h.size
  rw [ZMod.card] at hsize
  omega

/-- A one-point boundary gives the open middle third in a unit coordinate. -/
theorem progression (S : Finset (ZMod d)) (h : Critical S)
    (hstep : 2 ≤ #S → ∃ t : ZMod d, t ≠ 0 ∧ #(S ∪ (S + {t})) ≤ #S + 1) :
    ∃ u : ℕ, Nat.Coprime u d ∧ u < d ∧ ∀ v ∈ S, arc d u v.val := by
  have hn : ∃ t : ZMod d, t ≠ 0 ∧ #(S ∪ (S + {t})) ≤ #S + 1 := by
    by_cases hs : 2 ≤ #S
    · exact hstep hs
    have hsz := h.size
    rw [ZMod.card] at hsz
    have : Fact (1 < d) := ⟨by omega⟩
    refine ⟨1, one_ne_zero, (card_union_le _ _).trans ?_⟩
    rw [card_add_singleton]
    omega
  obtain ⟨t,ht,hs⟩ := hn
  obtain ⟨u,hu⟩ := step_generates h ht hs
  obtain ⟨L,R,hL,hR,hsz,he,hi⟩ := single_run h hu hs
  obtain ⟨h₁,h₂⟩ := run_bounds h hL hR hsz hi
  refine ⟨u.val, (ZMod.isUnit_iff_coprime _ _).mp ?_, u.val_lt, ?_⟩
  · rw [ZMod.natCast_zmod_val]
    exact IsUnit.of_mul_eq_one t hu
  · intro v hv
    have hb := mem_Icc.mp (he v hv)
    rw [ZMod.val_mul] at hb
    unfold arc
    omega

end IntervalCubes.Kneser
