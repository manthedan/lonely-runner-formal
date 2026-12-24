module

public import Paper2UniformShift.Forest
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Joins in a window

A window of length `ℓ` with `n` runners contains at most `(n - 1)₊` joins. If this is an equality for
every window at a given time, the joins at that time are exactly the short consecutive pairs. -/

@[expose] public section
noncomputable section

namespace Paper2

section
variable {ι : Type*} (v : ι → ℤ) (α : ι → ℝ)

/-- The backward distance in `[0,1)` from the point `z` to runner `i`. -/
def back (z : ℝ) (i : ι) (t : ℝ) : ℝ := Int.fract (z - pos v α i t)

/-- The time at which the displacement from `i` to `j`, followed linearly from time `t`, is `b`. -/
def joinTime (b : ℝ) (i j : ι) (t : ℝ) : ℝ := t + (b - disp v α i j t) / (v j - v i)

/-- `(i, j)` is a join at time `t` for the length `b`: the pair is at distance less than `ℓ`, and `j`
is the successor of `i` when the displacement is `b`. -/
def Join (ℓ b : ℝ) (i j : ι) (t : ℝ) : Prop :=
  i ≠ j ∧ disp v α i j t < ℓ ∧ Succ v α i j (joinTime v α b i j t)

/-- No two runners coincide or are at displacement exactly `ℓ`. -/
def Regular (ℓ t : ℝ) : Prop := ∀ i j, i ≠ j → disp v α i j t ≠ 0 ∧ disp v α i j t ≠ ℓ

variable {v α}

theorem disp_nonneg (i j : ι) (t : ℝ) : 0 ≤ disp v α i j t := Int.fract_nonneg _
theorem disp_lt_one (i j : ι) (t : ℝ) : disp v α i j t < 1 := Int.fract_lt_one _
theorem disp_self (i : ι) (t : ℝ) : disp v α i i t = 0 := by simp [disp]
theorem back_nonneg (z : ℝ) (i : ι) (t : ℝ) : 0 ≤ back v α z i t := Int.fract_nonneg _
theorem back_lt_one (z : ℝ) (i : ι) (t : ℝ) : back v α z i t < 1 := Int.fract_lt_one _

theorem back_pos (i j : ι) (t : ℝ) : back v α (pos v α j t) i t = disp v α i j t := rfl

theorem back_eq_add {z : ℝ} {i j : ι} {t : ℝ} (h : back v α z j t + disp v α i j t < 1) :
    back v α z i t = back v α z j t + disp v α i j t := by
  refine fract_eq_of (⌊z - pos v α j t⌋ + ⌊pos v α j t - pos v α i t⌋) ?_
    (add_nonneg (back_nonneg _ _ _) (disp_nonneg _ _ _)) h
  have h1 := Int.floor_add_fract (z - pos v α j t)
  have h2 := Int.floor_add_fract (pos v α j t - pos v α i t)
  simp only [back, disp]; push_cast; linarith

theorem disp_eq_add {i j m : ι} {t : ℝ} (h : disp v α j m t + disp v α i j t < 1) :
    disp v α i m t = disp v α j m t + disp v α i j t := back_eq_add h

theorem disp_comm {i j : ι} {t : ℝ} (h : disp v α i j t ≠ 0) :
    disp v α j i t = 1 - disp v α i j t := by
  refine fract_eq_of (-⌊pos v α j t - pos v α i t⌋ - 1) ?_ (by linarith [disp_lt_one (v := v) (α := α) i j t])
    (by linarith [lt_of_le_of_ne (disp_nonneg (v := v) (α := α) i j t) h.symm])
  have h2 := Int.floor_add_fract (pos v α j t - pos v α i t)
  simp only [disp]; push_cast; linarith

/-- Difference of displacements from one runner. -/
theorem disp_eq_sub {i j m : ι} {t : ℝ} (h : disp v α i j t ≤ disp v α i m t) :
    disp v α j m t = disp v α i m t - disp v α i j t := by
  refine fract_eq_of (⌊pos v α m t - pos v α i t⌋ - ⌊pos v α j t - pos v α i t⌋) ?_ (by linarith)
    (by linarith [disp_lt_one (v := v) (α := α) i m t, disp_nonneg (v := v) (α := α) i j t])
  have h1 := Int.floor_add_fract (pos v α m t - pos v α i t)
  have h2 := Int.floor_add_fract (pos v α j t - pos v α i t)
  simp only [disp]; push_cast; linarith

/-- The successor of `p` exists at every regular time. -/
theorem exists_succ [Fintype ι] {ℓ t : ℝ} (hreg : Regular v α ℓ t) {p q : ι} (hpq : q ≠ p) :
    ∃ r, r ≠ p ∧ Succ v α p r t ∧ ∀ m, m ≠ p → disp v α p r t ≤ disp v α p m t := by
  classical
  obtain ⟨r, hr, hmin⟩ := (Finset.univ.erase p).exists_min_image (fun m => disp v α p m t)
    ⟨q, by simp [hpq]⟩
  have hrp : r ≠ p := (Finset.mem_erase.1 hr).1
  have hmin' : ∀ m, m ≠ p → disp v α p r t ≤ disp v α p m t := fun m hm => hmin m (by simp [hm])
  refine ⟨r, hrp, fun m hmp hmr => lt_of_le_of_ne (hmin' m hmp) fun h => ?_, hmin'⟩
  have := disp_eq_sub (hmin' m hmp)
  rw [h, sub_self] at this
  exact (hreg r m hmr.symm).1 this

end

section windows
variable {ι : Type*} [Fintype ι] (v : ι → ℤ) (α : ι → ℝ)

open Classical in
/-- The runners in the window `(z - ℓ, z]` at time `t`. -/
def win (ℓ z t : ℝ) : Finset ι := Finset.univ.filter fun i => back v α z i t < ℓ

open Classical in
/-- The joins for the length `b` with both ends in the window `(z - ℓ, z]`. -/
def joins (ℓ b z t : ℝ) : Finset (ι × ι) := Finset.univ.filter fun e =>
  back v α z e.2 t + disp v α e.1 e.2 t < ℓ ∧ Join v α ℓ b e.1 e.2 t

variable {v α} {ℓ b t : ℝ}

theorem mem_win {z : ℝ} {i : ι} : i ∈ win v α ℓ z t ↔ back v α z i t < ℓ := by
  classical simp [win]

theorem mem_joins {z : ℝ} {e : ι × ι} : e ∈ joins v α ℓ b z t ↔
    back v α z e.2 t + disp v α e.1 e.2 t < ℓ ∧ Join v α ℓ b e.1 e.2 t := by
  classical simp [joins]

theorem back_of_mem_joins (hℓb : ℓ < b) (hb : b < 1) {z : ℝ} {e : ι × ι}
    (he : e ∈ joins v α ℓ b z t) : back v α z e.1 t = back v α z e.2 t + disp v α e.1 e.2 t :=
  back_eq_add ((mem_joins.1 he).1.trans (hℓb.trans hb))

theorem mem_win_of_mem_joins (hℓb : ℓ < b) (hb : b < 1) {z : ℝ} {e : ι × ι}
    (he : e ∈ joins v α ℓ b z t) : e.1 ∈ win v α ℓ z t ∧ e.2 ∈ win v α ℓ z t := by
  have h1 := (mem_joins.1 he).1
  refine ⟨mem_win.2 ((back_of_mem_joins hℓb hb he).trans_lt h1), mem_win.2 ?_⟩
  linarith [disp_nonneg (v := v) (α := α) e.1 e.2 t]

/-- The joins of a window are fewer than the runners of any non-empty part of the window that contains
all their ends. -/
theorem joins_card_succ_le (hv : Function.Injective v) (hℓb : ℓ < b) (hb : b < 1)
    (hreg : Regular v α ℓ t) (z : ℝ) {S : Finset ι} (hS : S.Nonempty) (hSW : S ⊆ win v α ℓ z t)
    (hE : ∀ e ∈ joins v α ℓ b z t, e.1 ∈ S ∧ e.2 ∈ S) :
    (joins v α ℓ b z t).card + 1 ≤ S.card := by
  classical
  have hmem := fun e he => back_of_mem_joins (e := e) (z := z) (v := v) (α := α) (t := t) hℓb hb he
  exact forest_lemma (α := α) hv hb S hS (fun i => z - back v α z i t)
    (t := t) (fun i _ => ⟨⌊z - pos v α i t⌋, by
      have := Int.floor_add_fract (z - pos v α i t)
      simp only [back]; linarith⟩)
    (fun i hi j hj => by
      have h1 := mem_win.1 (hSW hi)
      have h2 := mem_win.1 (hSW hj)
      have h3 := back_nonneg (v := v) (α := α) z i t
      have h4 := back_nonneg (v := v) (α := α) z j t
      rw [abs_lt]; constructor <;> linarith)
    (joins v α ℓ b z t) hE
    (fun e he => by
      have h1 := (mem_joins.1 he).2.1
      have h2 := lt_of_le_of_ne (disp_nonneg (v := v) (α := α) e.1 e.2 t) (hreg _ _ h1).1.symm
      simp only [hmem e he]; linarith)
    (fun e he => by
      have h1 := (mem_joins.1 he).2.2.2
      have h2 : z - back v α z e.2 t - (z - back v α z e.1 t) = disp v α e.1 e.2 t := by
        rw [hmem e he]; ring
      simpa only [h2, joinTime] using h1)

/-- **Lemma 2.2, consequence.** A window of length `ℓ < b` with `n` runners contains at most
`(n - 1)₊` joins for the length `b`. -/
theorem joins_card_le (hv : Function.Injective v) (hℓb : ℓ < b) (hb : b < 1)
    (hreg : Regular v α ℓ t) (z : ℝ) :
    (joins v α ℓ b z t).card ≤ (win v α ℓ z t).card - 1 := by
  rcases (win v α ℓ z t).eq_empty_or_nonempty with h0 | hne
  · have : joins v α ℓ b z t = ∅ := Finset.eq_empty_of_forall_notMem fun e he => by
      have := (mem_win_of_mem_joins hℓb hb he).1; rw [h0] at this; simp at this
    simp [this]
  have := joins_card_succ_le hv hℓb hb hreg z hne subset_rfl fun e he =>
    mem_win_of_mem_joins hℓb hb he
  omega

/-- If every window has the maximal number of joins, then each runner has at most one join
starting at it. -/
theorem join_unique (hv : Function.Injective v) (hℓ : 0 < ℓ) (hℓb : ℓ < b) (hb : b < 1)
    (hreg : Regular v α ℓ t)
    (heq : ∀ z, (joins v α ℓ b z t).card = (win v α ℓ z t).card - 1) {p j₁ j₂ : ι}
    (h₁ : Join v α ℓ b p j₁ t) (h₂ : Join v α ℓ b p j₂ t) : j₁ = j₂ := by
  classical
  by_contra hne
  have dn := fun i j => disp_nonneg (v := v) (α := α) i j t
  -- the runners in `[X_p, X_p + ℓ)` and the joins between them
  set S : Finset ι := Finset.univ.filter fun i => disp v α p i t < ℓ
  set E : Finset (ι × ι) := Finset.univ.filter fun e =>
    disp v α p e.1 t + disp v α e.1 e.2 t < ℓ ∧ Join v α ℓ b e.1 e.2 t
  have hmem : ∀ e ∈ E, disp v α p e.2 t = disp v α e.1 e.2 t + disp v α p e.1 t := by
    intro e he
    have h := (Finset.mem_filter.1 he).2.1
    exact disp_eq_add (by linarith)
  have hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S := by
    intro e he
    have h := (Finset.mem_filter.1 he).2.1
    refine ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [dn e.1 e.2]⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hmem e he]; linarith⟩⟩
  have hpS : p ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [disp_self]; exact hℓ⟩
  have hj₁ : j₁ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, h₁.2.1⟩
  have hj₂ : j₂ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, h₂.2.1⟩
  have key := forest_lemma (α := α) hv hb S ⟨p, hpS⟩ (fun i => pos v α p t + disp v α p i t)
    (t := t) (fun i _ => ⟨-⌊pos v α i t - pos v α p t⌋, by
      have := Int.floor_add_fract (pos v α i t - pos v α p t)
      simp only [disp]; push_cast; linarith⟩)
    (fun i hi j hj => by
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 := (Finset.mem_filter.1 hj).2
      have h3 := dn p i
      have h4 := dn p j
      rw [abs_lt]; constructor <;> linarith)
    E hE
    (fun e he => by
      have h1 := (Finset.mem_filter.1 he).2.2.1
      have h2 := lt_of_le_of_ne (dn e.1 e.2) (hreg _ _ h1).1.symm
      simp only [hmem e he]; linarith)
    (fun e he => by
      have h1 := (Finset.mem_filter.1 he).2.2.2.2
      have h2 : pos v α p t + disp v α p e.2 t - (pos v α p t + disp v α p e.1 t)
          = disp v α e.1 e.2 t := by rw [hmem e he]; ring
      simpa only [h2, joinTime] using h1)
  -- the window `(X_p, X_p + ℓ]` contains the same runners except `p`
  set z := pos v α p t + ℓ with hz
  have hback : ∀ i, disp v α p i t ≤ ℓ → i ≠ p → back v α z i t = ℓ - disp v α p i t := by
    intro i hi hip
    have h0 := lt_of_le_of_ne (dn p i) (hreg p i hip.symm).1.symm
    refine fract_eq_of (-⌊pos v α i t - pos v α p t⌋) ?_ (by linarith) (by linarith)
    have := Int.floor_add_fract (pos v α i t - pos v α p t)
    simp only [disp, hz]; push_cast; linarith
  have hback' : ∀ i, back v α z i t < ℓ → disp v α p i t < ℓ ∧ i ≠ p := by
    intro i hi
    have hip : i ≠ p := by
      rintro rfl
      have : back v α z i t = ℓ := fract_eq_of 0 (by simp [hz]) hℓ.le (hℓb.trans hb)
      linarith
    refine ⟨?_, hip⟩
    by_contra hc
    have hlt : ℓ < disp v α p i t := lt_of_le_of_ne (not_lt.1 hc) (hreg p i hip.symm).2.symm
    have : back v α z i t = 1 + ℓ - disp v α p i t := by
      refine fract_eq_of (-⌊pos v α i t - pos v α p t⌋ - 1) ?_ ?_ (by linarith)
      · have := Int.floor_add_fract (pos v α i t - pos v α p t)
        simp only [disp, hz]; push_cast; linarith
      · linarith [disp_lt_one (v := v) (α := α) p i t]
    linarith [disp_lt_one (v := v) (α := α) p i t]
  have hW : S.erase p ⊆ win v α ℓ z t := by
    intro i hi
    obtain ⟨hip, hiS⟩ := Finset.mem_erase.1 hi
    have h1 := (Finset.mem_filter.1 hiS).2
    rw [mem_win, hback i h1.le hip]
    linarith [lt_of_le_of_ne (dn p i) (hreg p i hip.symm).1.symm]
  have hJ : insert (p, j₁) (insert (p, j₂) (joins v α ℓ b z t)) ⊆ E := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [disp_self]; simpa using h₁.2.1, h₁⟩
    rcases Finset.mem_insert.1 he with rfl | he
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [disp_self]; simpa using h₂.2.1, h₂⟩
    obtain ⟨h1, h2⟩ := mem_joins.1 he
    obtain ⟨h3, h4⟩ := hback' e.2 (by linarith [dn e.1 e.2])
    rw [hback e.2 h3.le h4] at h1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, h2⟩
    have h5 : disp v α p e.1 t = disp v α p e.2 t - disp v α e.1 e.2 t := by
      have h7 := Int.floor_add_fract (pos v α e.2 t - pos v α p t)
      have h8 := Int.floor_add_fract (pos v α e.2 t - pos v α e.1 t)
      refine fract_eq_of (⌊pos v α e.2 t - pos v α p t⌋ - ⌊pos v α e.2 t - pos v α e.1 t⌋) ?_
        (by linarith) (by linarith [dn e.1 e.2])
      simp only [disp]; push_cast; linarith
    linarith
  have hnot : ∀ j, (p, j) ∉ joins v α ℓ b z t := by
    intro j hj
    have h1 := (mem_joins.1 hj).1
    have h2 : back v α z p t = back v α z j t + disp v α p j t := back_eq_add (by simp only at h1; linarith)
    exact (hback' p (by simp only at h1; linarith)).2 rfl
  have c1 := Finset.card_le_card hJ
  rw [Finset.card_insert_of_notMem (by simp [hne, hnot]), Finset.card_insert_of_notMem (hnot _),
    heq z] at c1
  have c2 := Finset.card_le_card hW
  rw [Finset.card_erase_of_mem hpS] at c2
  have c3 : ({p, j₁, j₂} : Finset ι).card ≤ S.card := Finset.card_le_card (by
    intro i; simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption)
  rw [Finset.card_eq_three.2 ⟨p, j₁, j₂, h₁.1, h₂.1, hne, rfl⟩] at c3
  omega

/-- If every window has the maximal number of joins, then the joins are exactly the consecutive pairs
at distance less than `ℓ`: adjacency at the present displacement agrees with adjacency at
displacement `b`. -/
theorem succ_iff_succ (hv : Function.Injective v) (hℓ : 0 < ℓ) (hℓb : ℓ < b) (hb : b < 1)
    (hreg : Regular v α ℓ t)
    (heq : ∀ z, (joins v α ℓ b z t).card = (win v α ℓ z t).card - 1) {p r : ι} (hpr : p ≠ r)
    (hlt : disp v α p r t < ℓ) :
    Succ v α p r t ↔ Succ v α p r (joinTime v α b p r t) := by
  classical
  have dn := fun i j => disp_nonneg (v := v) (α := α) i j t
  have hun := fun {p j₁ j₂} => join_unique (p := p) (j₁ := j₁) (j₂ := j₂) hv hℓ hℓb hb hreg heq
  -- a short consecutive pair is a join
  have fwd : ∀ r, p ≠ r → disp v α p r t < ℓ → Succ v α p r t → Join v α ℓ b p r t := by
    intro r hpr hlt hs
    set z := pos v α r t with hz
    have hinj : Set.InjOn Prod.fst (joins v α ℓ b z t : Set (ι × ι)) := by
      rintro ⟨i, j⟩ hi ⟨i', j'⟩ hi' h
      simp only at h; subst h
      exact Prod.ext rfl (hun (mem_joins.1 hi).2 (mem_joins.1 hi').2)
    have himg : (joins v α ℓ b z t).image Prod.fst ⊆ (win v α ℓ z t).erase r := by
      intro i hi
      obtain ⟨⟨i', j⟩, hj, rfl⟩ := Finset.mem_image.1 hi
      obtain ⟨h1, h2⟩ := mem_joins.1 hj
      simp only at h1 h2
      have h3 : back v α z i' t = back v α z j t + disp v α i' j t := back_eq_add (by linarith)
      refine Finset.mem_erase.2 ⟨?_, mem_win.2 (by linarith)⟩
      rintro rfl
      rw [hz, back_pos, back_pos, disp_self] at h3
      exact (hreg _ _ h2.1).1 (by linarith [dn i' j, dn j i'])
    have hrW : r ∈ win v α ℓ z t := mem_win.2 (by rw [hz, back_pos, disp_self]; exact hℓ)
    have hcard := Finset.eq_of_subset_of_card_le himg (by
      rw [Finset.card_erase_of_mem hrW, Finset.card_image_of_injOn hinj, heq z])
    have hpW : p ∈ (win v α ℓ z t).erase r :=
      Finset.mem_erase.2 ⟨hpr, mem_win.2 (by rw [hz, back_pos]; exact hlt)⟩
    rw [← hcard] at hpW
    obtain ⟨⟨p', j⟩, hj, rfl⟩ := Finset.mem_image.1 hpW
    obtain ⟨h1, h2⟩ := mem_joins.1 hj
    simp only at h1 h2 hs hpr hlt ⊢
    by_cases hjr : j = r
    · rwa [← hjr]
    · have h3 : back v α z p' t = back v α z j t + disp v α p' j t := back_eq_add (by linarith)
      have h4 := hs j h2.1.symm hjr
      rw [hz, back_pos, back_pos] at h3
      linarith [dn j r]
  refine ⟨fun hs => (fwd r hpr hlt hs).2.2, fun hs => ?_⟩
  obtain ⟨q, hqp, hq, hmin⟩ := exists_succ hreg hpr.symm
  have h1 := fwd q hqp.symm ((hmin r hpr.symm).trans_lt hlt) hq
  rwa [hun ⟨hpr, hlt, hs⟩ h1]

end windows

end Paper2
