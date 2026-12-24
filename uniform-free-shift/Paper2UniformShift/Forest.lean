module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # The joins form a forest (Lemma 2.2)

`forest_card` is the combinatorial statement; `forest_lemma` applies it to runners on the circle
with the weight `(b - |δ|) / |v_p - v_q|`, the time in which a gap expands to the length `b`. -/

@[expose] public section

namespace Paper2

/-- A set of ordered pairs in which every pair `e` is the strict maximiser of `ω` among all pairs
crossing some partition that separates its ends has fewer elements than there are points. -/
theorem forest_card {ι : Type*} [DecidableEq ι] (ω : ι → ι → ℝ) (hω : ∀ p q, ω p q = ω q p)
    (S : Finset ι) (hS : S.Nonempty) (E : Finset (ι × ι)) (hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S)
    (hE' : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (hmax : ∀ e ∈ E, ∃ A : Finset ι, e.1 ∈ A ∧ e.2 ∉ A ∧
      ∀ p ∈ S, ∀ q ∈ S, p ∈ A → q ∉ A → (p, q) ≠ e → ω p q < ω e.1 e.2) :
    E.card + 1 ≤ S.card := by
  induction S using Finset.strongInduction generalizing E with
  | H S ih =>
    rcases E.eq_empty_or_nonempty with rfl | hne
    · simpa using hS.card_pos
    -- a pair with the least weight is the only one crossing its partition
    obtain ⟨e, he, hmin⟩ := E.exists_min_image (fun e => ω e.1 e.2) hne
    obtain ⟨A, h1, h2, h3⟩ := hmax e he
    set S₁ := S.filter (· ∈ A)
    set S₂ := S.filter (· ∉ A)
    set E₁ := E.filter fun f => f.1 ∈ A ∧ f.2 ∈ A
    set E₂ := E.filter fun f => f.1 ∉ A ∧ f.2 ∉ A
    have m1 : e.1 ∈ S₁ := Finset.mem_filter.2 ⟨(hE e he).1, h1⟩
    have m2 : e.2 ∈ S₂ := Finset.mem_filter.2 ⟨(hE e he).2, h2⟩
    have s1 : S₁ ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h =>
      h2 (Finset.mem_filter.1 (h ▸ (hE e he).2 : e.2 ∈ S₁)).2⟩
    have s2 : S₂ ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h =>
      (Finset.mem_filter.1 (h ▸ (hE e he).1 : e.1 ∈ S₂)).2 h1⟩
    have sub : ∀ (S' : Finset ι) (E' : Finset (ι × ι)), S' ⊂ S → S'.Nonempty → E' ⊆ E →
        (∀ f ∈ E', f.1 ∈ S' ∧ f.2 ∈ S') → E'.card + 1 ≤ S'.card := by
      intro S' E' hS' hne' hEE hES
      refine ih S' hS' hne' E' hES (fun f hf h => hE' f (hEE hf) (hEE h)) fun f hf => ?_
      obtain ⟨B, b1, b2, b3⟩ := hmax f (hEE hf)
      exact ⟨B, b1, b2, fun p hp q hq => b3 p (hS'.1 hp) q (hS'.1 hq)⟩
    have c1 := sub S₁ E₁ s1 ⟨_, m1⟩ (Finset.filter_subset _ _) fun f hf => by
      obtain ⟨hf, hA⟩ := Finset.mem_filter.1 hf
      exact ⟨Finset.mem_filter.2 ⟨(hE f hf).1, hA.1⟩, Finset.mem_filter.2 ⟨(hE f hf).2, hA.2⟩⟩
    have c2 := sub S₂ E₂ s2 ⟨_, m2⟩ (Finset.filter_subset _ _) fun f hf => by
      obtain ⟨hf, hA⟩ := Finset.mem_filter.1 hf
      exact ⟨Finset.mem_filter.2 ⟨(hE f hf).1, hA.1⟩, Finset.mem_filter.2 ⟨(hE f hf).2, hA.2⟩⟩
    have cS : S₁.card + S₂.card = S.card := Finset.card_filter_add_card_filter_not _
    have cE : E ⊆ insert e (E₁ ∪ E₂) := by
      intro f hf
      by_cases hfe : f = e
      · exact hfe ▸ Finset.mem_insert_self _ _
      refine Finset.mem_insert_of_mem (Finset.mem_union.2 ?_)
      by_cases k1 : f.1 ∈ A <;> by_cases k2 : f.2 ∈ A
      · exact .inl (Finset.mem_filter.2 ⟨hf, k1, k2⟩)
      · exact absurd (hmin f hf) (not_le.2 (h3 _ (hE f hf).1 _ (hE f hf).2 k1 k2 hfe))
      · refine absurd (hmin f hf) (not_le.2 ?_)
        have : ω f.2 f.1 < ω e.1 e.2 := h3 _ (hE f hf).2 _ (hE f hf).1 k2 k1 fun h =>
          hE' e he (by rw [← h]; exact hf)
        rwa [hω] at this
      · exact .inr (Finset.mem_filter.2 ⟨hf, k1, k2⟩)
    have := (Finset.card_le_card cE).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
    omega

/-! ### Moving points -/

variable {ι : Type*}

/-- The position `α_i + v_i t` of runner `i`, as a real number. -/
def pos (v : ι → ℤ) (α : ι → ℝ) (i : ι) (t : ℝ) : ℝ := α i + v i * t

/-- The forward displacement in `[0,1)` from runner `i` to runner `j`. -/
noncomputable def disp (v : ι → ℤ) (α : ι → ℝ) (i j : ι) (t : ℝ) : ℝ :=
  Int.fract (pos v α j t - pos v α i t)

/-- `j` is the successor of `i` at time `t`, and no third runner is on the closed arc from `i`
to `j`. -/
def Succ (v : ι → ℤ) (α : ι → ℝ) (i j : ι) (t : ℝ) : Prop :=
  ∀ m, m ≠ i → m ≠ j → disp v α i j t < disp v α i m t

theorem fract_eq_of {x y : ℝ} (n : ℤ) (h : x = y + n) (h0 : 0 ≤ y) (h1 : y < 1) :
    Int.fract x = y := Int.fract_eq_iff.2 ⟨h0, h1, n, by linarith⟩

/-- **Lemma 2.2, expanding-gap forest lemma.** Let `S` be a set of runners whose positions at time
`t` have lifts `u` with pairwise distances less than `b < 1`. Let `E` be a set of joins: ordered
pairs `(i, j)` with `u i < u j` such that `j` is the successor of `i` at the time when their
displacement, followed linearly, equals `b`. Then `|E| ≤ |S| - 1`. As `S` is arbitrary, the joins
contain no cycle. -/
theorem forest_lemma [DecidableEq ι] {v : ι → ℤ} {α : ι → ℝ} (hv : Function.Injective v)
    {b t : ℝ} (hb : b < 1) (S : Finset ι) (hS : S.Nonempty) (u : ι → ℝ)
    (hu : ∀ i ∈ S, ∃ n : ℤ, u i = pos v α i t + n) (hub : ∀ i ∈ S, ∀ j ∈ S, |u i - u j| < b)
    (E : Finset (ι × ι)) (hE : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S) (hlt : ∀ e ∈ E, u e.1 < u e.2)
    (hjoin : ∀ e ∈ E, Succ v α e.1 e.2 (t + (b - (u e.2 - u e.1)) / (v e.2 - v e.1))) :
    E.card + 1 ≤ S.card := by
  refine forest_card (fun p q => (b - |u p - u q|) / |(v p : ℝ) - v q|)
    (fun p q => by rw [abs_sub_comm (u p), abs_sub_comm (v p : ℝ)]) S hS E hE
    (fun e he h => lt_asymm (hlt e he) (hlt _ h)) ?_
  rintro ⟨i, j⟩ he
  obtain ⟨hi, hj⟩ := hE _ he
  have hij := hlt _ he
  have hjn := hjoin _ he
  simp only at hi hj hij hjn
  have hvij : (v j : ℝ) - v i ≠ 0 := by
    have : v j ≠ v i := fun h => (hv h ▸ hij).false
    exact sub_ne_zero.2 (by exact_mod_cast this)
  set h : ℝ := (b - (u j - u i)) / (v j - v i) with hh
  have hx : 0 < b - (u j - u i) := by
    have := hub j hj i hi; rw [abs_lt] at this; linarith
  have hb0 : 0 < b := by linarith
  set u' : ι → ℝ := fun p => u p + v p * h with hu'
  have hij' : u' j - u' i = b := by
    have : (v j - v i : ℝ) * h = b - (u j - u i) := by rw [hh]; field_simp
    simp only [hu']; linarith
  -- displacements from `i` at the later time, read off from the lifts
  have hdisp : ∀ p ∈ S, 0 ≤ u' p - u' i → u' p - u' i < 1 →
      disp v α i p (t + h) = u' p - u' i := by
    intro p hp h0 h1
    obtain ⟨n, hn⟩ := hu p hp
    obtain ⟨m, hm⟩ := hu i hi
    refine fract_eq_of (m - n) ?_ h0 h1
    simp only [hu', hn, hm, pos]; push_cast; ring
  have hdij : disp v α i j (t + h) = b := by
    rw [hdisp j hj (by linarith) (by linarith), hij']
  refine ⟨S.filter fun p => u' p ≤ u' i, by simp [hi], by simp [hj]; linarith, ?_⟩
  intro p hp q hq hpA hqA hne
  have hpA' : u' p ≤ u' i := (Finset.mem_filter.1 hpA).2
  have hqA' : u' i < u' q := by
    by_contra hc; exact hqA (Finset.mem_filter.2 ⟨hq, not_lt.1 hc⟩)
  -- points on the left are at or before `i`, points on the right at or after `j`
  have hp' : p ≠ i → u' p < u' i := by
    intro hpi
    refine lt_of_le_of_ne hpA' fun h0 => ?_
    have hpj : p ≠ j := by rintro rfl; linarith
    have h1 := hjn p hpi hpj
    rw [hdij, hdisp p hp (by linarith) (by linarith)] at h1
    linarith
  have hq' : q ≠ j → u' j < u' q := by
    intro hqj
    by_contra h0
    have hqi : q ≠ i := by rintro rfl; linarith
    have h1 := hjn q hqi hqj
    rw [hdij, hdisp q hq (by linarith) (by linarith)] at h1
    linarith
  have hfar : b < u' q - u' p := by
    by_cases h1 : p = i
    · have h2 : q ≠ j := fun h2 => hne (by rw [h1, h2])
      subst h1; linarith [hq' h2]
    · by_cases h2 : q = j
      · subst h2; linarith [hp' h1]
      · linarith [hp' h1, hq' h2]
  have hpq : 0 < b - |u p - u q| := by linarith [hub p hp q hq]
  have h1 : b - |u p - u q| < ((v q : ℝ) - v p) * h := by
    have h2 : u' q - u' p = (u q - u p) + ((v q : ℝ) - v p) * h := by simp only [hu']; ring
    have h3 := neg_abs_le (u p - u q)
    linarith
  have h2 : ((v q : ℝ) - v p) * h ≤ |(v p : ℝ) - v q| * |h| := by
    rw [abs_sub_comm, ← abs_mul]; exact le_abs_self _
  have h3 : 0 < |(v p : ℝ) - v q| := by
    refine abs_pos.2 fun h0 => ?_
    rw [h0, abs_zero, zero_mul] at h2; linarith
  have h4 : (b - |u i - u j|) / |(v i : ℝ) - v j| = |h| := by
    rw [hh, abs_div, abs_of_pos hx, abs_sub_comm (v i : ℝ), abs_sub_comm (u i),
      abs_of_pos (by linarith : 0 < u j - u i)]
  rw [h4, div_lt_iff₀ h3]
  linarith

end Paper2
