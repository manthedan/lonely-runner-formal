module

public import IntervalCubes.GapBlocks
public import IntervalCubes.GapScale

/-! Extract three distinct frequencies with comparable gaps. -/

@[expose] public section

namespace IntervalCubes

open Finset

variable {A : Finset ℕ} {K : ℝ} {T H : ℕ} {M : Finset ℕ}

namespace Gap

lemma three {R : Finset ℕ} (hR : 2 < #R) (f : ℕ → ℝ) (hf : Set.InjOn f R) :
    ∃ i j k, i ∈ R ∧ j ∈ R ∧ k ∈ R ∧ f i < f j ∧ f j < f k := by
  have hne := card_pos.mp (show 0 < #R by omega)
  obtain ⟨i,hi,hmin⟩ := exists_min_image R f hne
  obtain ⟨k,hk,hmax⟩ := exists_max_image R f hne
  have hns : ¬ R ⊆ {i,k} := by
    intro h
    have h' := (card_le_card h).trans (card_insert_le i {k})
    rw [card_singleton] at h'
    omega
  obtain ⟨j,hj,hn⟩ := not_subset.mp hns
  simp only [mem_insert,mem_singleton,not_or] at hn
  exact ⟨i,j,k,hi,hj,hk,lt_of_le_of_ne (hmin j hj) (fun h => hn.1 (hf hj hi h.symm)),
    lt_of_le_of_ne (hmax j hj) (fun h => hn.2 (hf hj hk h))⟩

lemma close_to_top (W : Window A K T H M) {m : ℕ} (hm : m ∈ M) :
    3 * T ≤ 4 * m ∧ m ≤ T := by
  obtain ⟨h,h'⟩ := W.near m hm
  have hH : 30 * H ≤ T := by
    exact_mod_cast (show 30 * (H : ℝ) ≤ T by linarith [W.top,W.lo])
  omega

lemma width_bound (W : Window A K T H M) {x y β : ℝ} (hx : β ≤ x)
    (hy : y ≤ β + 1 / (3 * T : ℝ)) : (y - x) * T ≤ 1 / 3 := by
  have ht : 0 < (T : ℝ) := by linarith [W.top,W.big]
  have h : y - β ≤ 1 / (3 * T : ℝ) := by linarith
  rw [le_div_iff₀ (by positivity)] at h
  linarith [mul_le_mul_of_nonneg_right hx ht.le]

end Gap

open Gap

theorem gaps (W : Window A K T H M) (d u : ℕ → ℕ)
    (D : ∀ m ∈ M, Model A K m (d m) (u m))
    (large : ∀ m ∈ M, Odd m → K / 100 < (d m : ℝ))
    (β : ℝ) (B : Finset ℕ) (hB : (H : ℝ) / 14000 ≤ B.card)
    (hb : ∀ m ∈ B, m ∈ M ∧ Odd m ∧ β ≤ freq d u m ∧
      freq d u m ≤ β + 1 / (3 * T : ℝ)) :
    ∃ i j k, i ∈ M ∧ j ∈ M ∧ k ∈ M ∧ Spacing K T d u i j k := by
  let t (m : ℕ) : ℤ := ↑(u m * (m / d m))
  have hH : 90000000000 ≤ H := by
    exact_mod_cast (show 90000000000 ≤ (H : ℝ) by linarith [W.big,W.hi])
  have hc : H ≤ 14000 * #B := by
    exact_mod_cast (show (H : ℝ) ≤ 14000 * #B by linarith)
  have hdata : ∀ m ∈ B, T < m + H ∧ m ≤ T ∧ 0 ≤ (freq d u m - β) * m ∧
      (freq d u m - β) * m ≤ 1/3 ∧ (t m : ℝ) = freq d u m * m := by
    intro m hm
    obtain ⟨hM,_,hl,hu⟩ := hb m hm
    obtain ⟨h₁,h₂⟩ := W.near m hM
    have h₃ := sub_nonneg.mpr hl
    refine ⟨h₁,h₂,by positivity,?_,?_⟩
    · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h₂) h₃).trans
        (width_bound W le_rfl hu)
    · have e : (d m : ℝ) * ↑(m / d m : ℕ) = m := by
        exact_mod_cast Nat.mul_div_cancel' (D m hM).dvd
      have hd : 0 < (d m : ℝ) := by
        exact_mod_cast (show 0 < d m by have := (D m hM).order; omega)
      unfold t freq
      rw [Int.cast_natCast,Nat.cast_mul]
      field_simp
      linear_combination u m * e
  obtain ⟨R,r,a,b,C,F,hR,hr,hb₀,hb₁,hline⟩ := block _ _ hH hc hdata
  have sub : R ⊆ M := fun m hm => (hb m (hR hm)).1
  have hinj : Set.InjOn (freq d u) R := by
    intro x hx y hy he
    by_contra hn
    obtain ⟨hx₁,hx₂,_⟩ := hline x hx
    obtain ⟨hy₁,hy₂,_⟩ := hline y hy
    have hd : 10000000000 < d x := by
      have hl := large x (sub hx) (hb x (hR hx)).2.1
      exact_mod_cast (show 10000000000 < (d x : ℝ) by linarith [W.big])
    exact unequal hx₂ hy₂ hx₁ hy₁ hb₁ hn (D x (sub hx)) (D y (sub hy)) hd he
  obtain ⟨i,j,k,hi,hj,hk,hij,hjk⟩ := three hr _ hinj
  have hik := hij.trans hjk
  let E := (b : ℝ) * F - a * (C : ℝ)
  have he : ∀ x ∈ R, ∀ y ∈ R, freq d u y < freq d u x →
      |E| ≤ (freq d u x - freq d u y) * (T : ℝ)^2 ∧
      (freq d u x - freq d u y) * (T : ℝ)^2 ≤ 200000 * |E| := by
    intro x hx y hy h
    obtain ⟨hx₁,hx₂,hx₃⟩ := hline x hx
    obtain ⟨hy₁,hy₂,hy₃⟩ := hline y hy
    have hn : r x ≠ r y := by
      intro e
      rw [e] at hx₂
      have heq := Nat.add_right_cancel (hx₂.trans hy₂.symm)
      exact h.ne (congrArg _ heq.symm)
    exact scaled h (close_to_top W (sub hx)) (close_to_top W (sub hy))
      hx₁ hy₁ hn (determinant hx₂ hy₂ hx₃ hy₃)
  have hw := width_bound W (hb i (hR hi)).2.2.1 (hb k (hR hk)).2.2.2
  have ht : 0 < (T : ℝ) := by linarith [W.top,W.big]
  refine ⟨i,j,k,sub hi,sub hj,sub hk,hij,hjk,hw,?_,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [(he k hk i hi hik).2, (he j hj i hi hij).1]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
    linarith only [(he k hk i hi hik).2, (he k hk j hj hjk).1]
  · have sp := sep hik le_rfl (D i (sub hi)) (D k (sub hk))
      (W.near _ (sub hi)).2 (W.near _ (sub hk)).2
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact sp.1
    · exact (sep hij (by linarith) (D i (sub hi)) (D _ (sub hj))
        (W.near _ (sub hi)).2 (W.near _ (sub hj)).2).2
    · exact sp.2

end IntervalCubes
