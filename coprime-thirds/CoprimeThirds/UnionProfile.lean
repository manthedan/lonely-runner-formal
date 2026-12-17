module

public import CoprimeThirds.UnitRows
public import CoprimeThirds.Fifteen
public import CoprimeThirds.Endpoint

/-! A stronger score at modulus 3q gives a strict inequality at every
intermediate entry. Only 3q coordinates are needed for rigidity. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {q : ℕ}

lemma L_increase {Q x : ℝ} (hQ : 2 ≤ Q) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    L Q x ≤ L (Q+1) x ∧ (0 < x → x < 1 → L Q x < L (Q+1) x) := by
  have h₁ : Q*x-1 ≤ (Q+1)*x-1 := by linarith [hx.1]
  have h₂ : (Q*x-1)/(Q-1) ≤ ((Q+1)*x-1)/(Q+1-1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hx.2]
  refine ⟨min_le_min h₁ h₂,fun hp hl => lt_min ((min_le_left ..).trans_lt ?_)
    ((min_le_right ..).trans_lt ?_)⟩
  · linarith
  · rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith only [hl]

variable [NeZero q]

lemma force_rows (hq : q.Prime) (hQ : (2:ℝ) ≤ q) (hs : Sorted q q)
    (F : ZMod 3 → ZMod q → ℝ) (hu : ∀ i, UnitRow (F i))
    (hv : ∀ i j : ZMod 3, Nat.Coprime (i.val.gcd j.val) 3 →
      ∀ x y : ZMod q, x ≠ 0 ∨ y ≠ 0 →
      L (q+1) (F i x) + L (q+1) (F j y) + L (q+1) (F (i+j) (x+y)) ≤ 1)
    (he : 1 + 2/(q:ℝ) ≤ mean (F 0) + mean (F 1) + mean (F (-1))) :
    ∀ i : ZMod 3, i ≠ 0 → ∀ x : ZMod q, x ≠ 0 → F i x = 0 := by
  let M := fun i => mean (F i)
  have hu' (i : ZMod 3) (x : ZMod q) := L_increase hQ (hu i x)
  have hweak (i j : ZMod 3) (hij : Nat.Coprime (i.val.gcd j.val) 3)
      (x y : ZMod q) (hxy : x ≠ 0 ∨ y ≠ 0) :
      L q (F i x) + L q (F j y) + L q (F (i+j) (x+y)) ≤ 1 :=
    (add_le_add (add_le_add (hu' i x).1 (hu' j y).1) (hu' (i+j) (x+y)).1).trans
      (hv i j hij x y hxy)
  have hm (i j : ZMod 3) (hij : Nat.Coprime (i.val.gcd j.val) 3) :
      L q (M i) + L q (M j) + L q (M (i+j)) ≤ 1 :=
    (unordered hq hQ hs _ _ _ (hu i) (hu j) (hu (i+j)) 0 0 (hweak i j hij)).1
  have hle (i : ZMod 3) : M i ≤ 1 := by
    unfold M mean
    rw [ZMod.card,div_le_iff₀ (by linarith : 0 < (q : ℝ)),one_mul]
    simpa [ZMod.card] using sum_le_card_nsmul univ (F i) 1 (fun x _ => (hu i x).2)
  have h₁ := hm 0 1 (by decide)
  have h₂ := hm 0 (-1) (by decide)
  have h₃ := hm 1 1 (by decide)
  have h₄ := hm (-1) (-1) (by decide)
  rw [zero_add] at h₁ h₂
  rw [show (1 : ZMod 3)+1 = -1 by decide] at h₃
  rw [show (-1 : ZMod 3)+ -1 = 1 by decide] at h₄
  obtain ⟨ht,htr⟩ := three hQ (hle 0) (hle 1) (hle (-1)) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have heq := ht.antisymm he
  obtain ⟨he',ha,hb,ht₁,ht₂⟩ := htr heq
  have bin (i j : ZMod 3) (hij : Nat.Coprime (i.val.gcd j.val) 3)
      (ht : L q (M i) + L q (M j) + L q (M (i+j)) = 1) :
      ∀ x, F i x = 0 ∨ F i x = 1 := by
    apply binary hq hQ hs _ _ _ (hu i) (hu j) (hu (i+j)) (hweak i j hij) _ ht
    intro x y hxy hx hx'
    exact (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le ((hu' i x).2 hx hx')
      (hu' j y).1) (hu' _ _).1).trans_le (hv i j hij x y hxy)
  have bz := bin 0 1 (by decide) (by rw [zero_add]; linarith)
  have bo := bin 1 0 (by decide) (by rw [add_zero]; linarith)
  have bn := bin (-1) 0 (by decide) (by rw [add_zero]; linarith)
  have hx : (#(ones (F 0)) : ℝ) = q * M 0 := binary_mean bz
  have hy : (#(ones (F 1)) : ℝ) = q * M 1 := binary_mean bo
  have hp : 0 < (q : ℝ) := by linarith
  have htot : #(ones (F 0)) + 2 * #(ones (F 1)) = q + 2 := by
    rw [← he'] at heq
    have h' := congrArg ((q : ℝ) * ·) heq
    rw [mul_add _ 1,mul_one,mul_div_cancel₀ _ hp.ne'] at h'
    exact_mod_cast (show (#(ones (F 0)) : ℝ) + 2 * #(ones (F 1)) = q + 2 by
      linarith only [h',hx,hy])
  have occ (i : ZMod 3) (hi : i ≠ 0) (x y : ZMod q)
      (hx : F 0 x = 1) (hy : F i y = 1) (hz : F i (x+y) = 1) : x = 0 ∧ y = 0 := by
    by_contra! hn
    have hij := (by decide : ∀ j : ZMod 3, j ≠ 0 → Nat.Coprime ((0 : ZMod 3).val.gcd j.val) 3) i hi
    have hl : L q 1 = 1 := by
      rw [high hQ (by rw [div_le_iff₀ hp]; linarith),mul_one,div_self (by linarith)]
    have h := hweak 0 i hij x y (by tauto)
    rw [zero_add,hx,hy,hz,hl] at h
    norm_num at h
  have hx1 : 1 ≤ #(ones (F 0)) := by
    exact_mod_cast (show (1:ℝ) ≤ #(ones (F 0)) by rw [hx,mul_comm]; exact (div_le_iff₀ hp).mp ha)
  have hy1 : 1 ≤ #(ones (F 1)) := by
    exact_mod_cast (show (1:ℝ) ≤ #(ones (F 1)) by rw [hy,mul_comm]; exact (div_le_iff₀ hp).mp hb)
  have hall := row_diff hq _ _ htot hx1 hy1 fun x hx y hy hz =>
    occ 1 one_ne_zero x y (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
  have h0 : F 0 0 = 1 := by
    have hall' := eq_univ_of_card (s := ones (F 0)) (hall.trans (ZMod.card q).symm)
    exact (mem_filter.mp (show 0 ∈ ones (F 0) by rw [hall']; simp)).2
  intro i hi x hne
  have hh : F i x = 0 ∨ F i x = 1 := by
    rcases (by decide : ∀ i : ZMod 3, i ≠ 0 → i = 1 ∨ i = -1) i hi with rfl|rfl
    · exact bo _
    · exact bn _
  exact hh.resolve_right fun h => hne (occ i hi 0 x h0 h (by rwa [zero_add])).2

theorem union_profile (hq : q.Prime) (h5 : 5 ≤ q) (f : ZMod (3*q) → ℝ)
    (hu : UnitRow f) (hv : ∀ i j : ZMod (3*q), Nat.Coprime (i.val.gcd j.val) (3*q) →
      L (q+1) (f i) + L (q+1) (f j) + L (q+1) (f (i+j)) ≤ 1)
    (he : (q:ℝ)+2 ≤ ∑ i, f i) : ∀ i, ¬ 3 ∣ i.val → ¬ q ∣ i.val → f i = 0 := by
  have hc := (Nat.coprime_primes Nat.prime_three hq).mpr (by omega)
  let e := (ZMod.chineseRemainder hc).symm
  let F := fun (i : ZMod 3) (x : ZMod q) => f (e (i,x))
  have hs := sorted_prime hq h5 le_rfl (fun h => endpoint_all h)
  have he' : 1 + 2/(q:ℝ) ≤ mean (F 0) + mean (F 1) + mean (F (-1)) := by
    have h := e.toEquiv.sum_comp f
    rw [Fintype.sum_prod_type,show (univ : Finset (ZMod 3)) = {0,1,-1} by decide,
      sum_insert (by decide),sum_insert (by decide),sum_singleton,← add_assoc] at h
    unfold mean
    rw [← add_div,← add_div,ZMod.card]
    change 1 + 2/(q:ℝ) ≤ _ / (q:ℝ)
    have hq0 : (0:ℝ) < q := by exact_mod_cast hq.pos
    rw [le_div_iff₀ hq0,add_mul,div_mul_cancel₀ _ hq0.ne',one_mul]
    exact he.trans_eq h.symm
  have hr := force_rows hq (by exact_mod_cast hq.two_le) hs F (fun _ _ => hu _)
    (by
      intro i j hij x y hxy
      have h := hv _ _ (lift_primitive hc hq hij hxy)
      unfold F e
      rwa [← map_add] at h) he'
  intro i hi hi'
  have hi₃ : (i.val : ZMod 3) ≠ 0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff]
  have hiq : (i.val : ZMod q) ≠ 0 := by rwa [ne_eq,ZMod.natCast_eq_zero_iff]
  have h := hr _ hi₃ _ hiq
  have hh : e (i.val,i.val) = i := by
    apply e.symm.injective
    rw [RingEquiv.symm_apply_apply]
    conv_rhs => rw [← ZMod.natCast_zmod_val i,map_natCast]
    rfl
  unfold F at h
  rwa [hh] at h

end CoprimeThirds.Rank
