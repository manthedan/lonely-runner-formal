module

public import UniformCount.OptionalSums
public import UniformCount.RowOrDescent

/-! The disjoint pool test. A valid partial family P can be extended by
any currently available exchange. The distribution may depend on that family. -/

public section
namespace UniformCount
open Finset
variable {G V I : Type} [AddCommGroup G] [DecidableEq G] [Fintype G] [DecidableEq I]
  {N d k C D M : ℕ}

private theorem combine_halves (a : I → G) (T S : Finset I) (hd : Disjoint T S)
    (ht : Fintype.card G < 2*(optional a T).card) (hs : Fintype.card G < 2*(optional a S).card)
    (x : G) : x ∈ optional a (T ∪ S) := by
  let f : G → G := fun y => x - y
  have hf : Function.Injective f := fun _ _ h => sub_right_injective h
  have h : (optional a T ∩ (optional a S).image f).Nonempty := by
    apply card_pos.mp
    have he := card_union_add_card_inter (optional a T) ((optional a S).image f)
    rw [card_image_of_injective _ hf] at he
    have := card_le_univ (optional a T ∪ (optional a S).image f)
    omega
  obtain ⟨y,hy⟩ := h
  obtain ⟨hy,hz⟩ := mem_inter.mp hy
  obtain ⟨t,ht',rfl⟩ := mem_image.mp hy
  obtain ⟨z,hz,he⟩ := mem_image.mp hz
  obtain ⟨s,hs',rfl⟩ := mem_image.mp hz
  have h₁ := mem_powerset.mp ht'
  have h₂ := mem_powerset.mp hs'
  refine mem_image.mpr ⟨t ∪ s,mem_powerset.mpr (union_subset_union h₁ h₂),?_⟩
  rw [sum_union (hd.mono h₁ h₂), ← he]
  exact sub_add_cancel ..

theorem optional_cover (hn : ∀ x : G, N • x = 0)
    (hd : d ≤ 3) (hD : 1 ≤ D) (hk : k/200+2 ≤ N)
    (hC : Fintype.card G * (200^d * (2*D)) ≤ C * (k+200)^d) (hM : C*M < k)
    (a : I → G) (P : Finset I → Prop) (U : Finset I → Finset I)
    (h₀ : P ∅) (hu : ∀ T, P T → T.card ≤ 4*k → ∀ i ∈ U T, i ∉ T ∧ P (insert i T))
    (hg : ∀ T, P T → T.card ≤ 4*k →
      N^d ≤ D * Nat.card (AddSubgroup.closure (↑((U T).image a) : Set G)))
    (step : ∀ T, P T → T.card ≤ 4*k → ∀ Y : Finset G, Y.Nonempty →
      2*Y.card ≤ Fintype.card G →
      ∃ i ∈ U T, Y.card ≤ M*(Y.filter fun y => y+a i ∉ Y).card) :
    ∃ T, P T ∧ T.card ≤ 4*k ∧ ∀ x, x ∈ optional a T := by
  obtain ⟨T,hT,ht,hhalf⟩ := optional_half hn hd hD hk hC hM a P U h₀
    (fun T hp h => hu T hp (by omega)) (fun T hp h => hg T hp (by omega))
    (fun T hp h => step T hp (by omega))
  let Q (S : Finset I) := P (T ∪ S) ∧ Disjoint T S
  let W (S : Finset I) := U (T ∪ S)
  have bound (S : Finset I) (hs : S.card ≤ 2*k) : (T ∪ S).card ≤ 4*k := by
    have := card_union_le T S
    omega
  obtain ⟨S,⟨hp,hd'⟩,hs,hhalf'⟩ := optional_half hn hd hD hk hC hM a Q W (by simp [Q,hT])
    (by
      intro S hS hs i hi
      obtain ⟨hne, hgood⟩ := hu _ hS.1 (bound S hs) i hi
      rw [mem_union, not_or] at hne
      exact ⟨hne.2, by rw [union_insert]; exact hgood,
        disjoint_insert_right.mpr ⟨hne.1,hS.2⟩⟩)
    (fun S hp h => hg _ hp.1 (bound S h))
    (fun S hp h => step _ hp.1 (bound S h))
  exact ⟨_,hp,bound S hs,combine_halves a T S hd' hhalf hhalf'⟩

theorem pool_test [AddCommGroup V] [Finite V] {n b r L : ℕ} [NeZero n] (hb : 0 < b)
    (hn : ∀ v : V, n • v = 0) (π : G →+ V) (hker : ∀ x, π x = 0 → b • x = 0)
    (hd : d ≤ 3) (hD : 1 ≤ D) (hk : k/200+2 ≤ b*n)
    (hC : Fintype.card G * (200^d * (2*D)) ≤ C * (k+200)^d)
    (hr : 0 < r) (hL : 0 < L) (hM : C*(4*r*L) < k)
    (a : I → G) (P : Finset I → Prop) (U : Finset I → Finset I)
    (h₀ : P ∅) (hu : ∀ T, P T → T.card ≤ 4*k → ∀ i ∈ U T, i ∉ T ∧ P (insert i T))
    (hg : ∀ T, P T → T.card ≤ 4*k → (U T).Nonempty ∧
      (b*n)^d ≤ D * Nat.card (AddSubgroup.closure (↑((U T).image a) : Set G)))
    (w : Finset I → I → ℝ) (hw : ∀ T, ∀ i ∈ U T, 0 < w T i) :
    (∃ T, P T ∧ T.card ≤ 4*k ∧ ∀ x, x ∈ optional a T) ∨
    ∃ T, P T ∧ T.card ≤ 4*k ∧ ∃ S ⊆ U T,
      L * (∑ i ∈ U T \ S, w T i) < ∑ i ∈ U T, w T i ∧
      ((∃ K : AddSubgroup G, 2 * Nat.card K ≤ Nat.card G ∧ ∀ i ∈ S, a i ∈ K) ∨
       ∃ f : V →+ ZMod n, r ≤ b * Nat.card (f.comp π).range ∧
         ∀ i ∈ S, ∃ t : ℤ, f (π (a i)) = t ∧ r*t.natAbs ≤ b*n) := by
  apply or_iff_not_imp_right.mpr
  intro h
  apply optional_cover (N := b*n) _ hd hD hk hC hM a P U h₀ hu
    (fun T hp hT => (hg T hp hT).2)
  · intro T hp ht Y _ hy
    by_contra! hfail
    obtain ⟨S,hs,hw',halt⟩ := row_or_descent hb hn π hker Y hy (U T)
      (hg T hp ht).1 a (w T) (hw T) (by positivity : (0 : ℝ) < 1/L) hr (by
        intro i hi
        rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)]
        rw [mul_right_comm _ _ (L : ℝ)]
        exact_mod_cast hfail i hi)
    refine h ⟨T,hp,ht,S,hs,?_,halt⟩
    rwa [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity), mul_comm _ (L : ℝ)] at hw'
  · intro x
    rw [mul_smul]
    exact hker _ (by rw [map_nsmul,hn])

end UniformCount
