module

public import CoprimeThirds.CompactGap
public import CoprimeThirds.EndpointUpper

/-! Equality for abstract profiles on an arbitrary fixed squarefree
modulus. This formulation also applies to limits of profiles. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank.Nine
open Finset
variable {m p : ℕ}

def Extremal (f : ZMod m → ℝ) : Prop :=
  (∀ i : ZMod m, ∃ j : ZMod m, Nat.Coprime (i.val.gcd j.val) m ∧
    L 6 (f i) + L 6 (f j) + L 6 (f (i+j)) = 1) ∧
  ∃ a b : ℝ, 1/6 ≤ a ∧ 1/6 ≤ b ∧ a + 2*b = 4/3 ∧
    ∀ i : ZMod m, f i = if 3 ∣ i.val then a else b

lemma start (f : ZMod 3 → ℝ) (hu : UnitRow f) (hv : Constraints 6 f)
    (he : (4:ℝ)/9*3 ≤ ∑ i, f i) : Extremal f := by
  rw [show (univ : Finset (ZMod 3)) = {0,1,-1} by decide,
    sum_insert (by decide),sum_insert (by decide),sum_singleton] at he
  have h₁ := hv 0 1 (by decide)
  have h₂ := hv 0 (-1) (by decide)
  have h₃ := hv 1 1 (by decide)
  have h₄ := hv (-1) (-1) (by decide)
  rw [zero_add] at h₁ h₂
  rw [show (1 : ZMod 3)+1 = -1 by decide] at h₃
  rw [show (-1 : ZMod 3)+ -1 = 1 by decide] at h₄
  obtain ⟨ht,htr⟩ := three (by norm_num : (2:ℝ) ≤ 6)
    (hu 0).2 (hu 1).2 (hu (-1)).2 (by linarith) (by linarith)
    (by linarith) (by linarith)
  obtain ⟨hb,ha,hb',ht₁,ht₂⟩ := htr (by linarith)
  have cases₃ : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = -1 := by decide
  constructor
  · intro i
    rcases cases₃ i with rfl|rfl|rfl
    · exact ⟨1,by decide,by rw [zero_add]; linarith⟩
    · exact ⟨0,by decide,by rw [add_zero]; linarith⟩
    · exact ⟨0,by decide,by rw [add_zero]; linarith⟩
  refine ⟨_,_,ha,hb',by linarith,fun i => ?_⟩
  rcases cases₃ i with rfl|rfl|rfl
  · rw [ite_eq_left (by decide)]
  · rw [ite_eq_right (by decide)]
  · rw [ite_eq_right (by decide),hb]

variable [NeZero m] [NeZero p]

private lemma flat_value {f : ZMod p → ℝ} (hf : Flat f) (x : ZMod p) : f x = mean f := by
  have he : f = fun _ => f x := funext fun y => hf y x
  unfold mean
  conv_rhs => rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, ZMod.card, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast NeZero.ne p

def RigidAt (d : ℕ) [NeZero d] : Prop :=
  ∀ f : ZMod d → ℝ, UnitRow f → Constraints 6 f → 4/9*d ≤ ∑ i, f i → Extremal f

lemma descend_rigid (h3 : 3 ∣ m) (hc : Nat.Coprime m p) (hp : p.Prime)
    (h7 : 7 ≤ p) (ih : RigidAt m) : RigidAt (m*p) := by
  intro f hu hv he
  let e := (ZMod.chineseRemainder hc).symm
  let F := fun (i : ZMod m) (x : ZMod p) => f (e (i,x))
  let M := fun i => mean (F i)
  have hQ : (2:ℝ) ≤ 6 := by norm_num
  have hp' : (6:ℝ) < p := by exact_mod_cast (show 6 < p by omega)
  have hs := sorted_of_endpoint h7 (hp.odd_of_ne_two (by omega)) hQ hp'.le (endpoint_all h7)
  have hm (i j : ZMod m) (hij : Nat.Coprime (i.val.gcd j.val) m) :
      Conclusion 6 (F i) (F j) (F (i+j)) := by
    apply unordered hp hQ hs _ _ _ (fun _ => hu _) (fun _ => hu _) (fun _ => hu _) 0 0
    intro x y hxy
    have hh := hv _ _ (lift_primitive hc hp hij hxy)
    unfold e
    rwa [← map_add] at hh
  have hm' : UnitRow M := by
    intro i
    unfold M mean
    rw [ZMod.card]
    refine ⟨div_nonneg (sum_nonneg fun _ _ => (hu _).1) (by positivity),
      (div_le_iff₀ (by linarith : 0 < (p:ℝ))).mpr ?_⟩
    simpa [ZMod.card] using sum_le_card_nsmul univ (F i) 1 (fun _ _ => (hu _).2)
  have he' : 4/9*(m:ℝ) ≤ ∑ i, M i := by
    unfold M mean F
    rw [← sum_div,ZMod.card,← Fintype.sum_prod_type',
      le_div_iff₀ (by linarith : 0 < (p:ℝ))]
    change _ ≤ ∑ x, f (e.toEquiv x)
    rw [e.toEquiv.sum_comp]
    rw [Nat.cast_mul] at he
    linarith
  obtain ⟨ht,a,b,ha,hb,hab,hM⟩ := ih M hm' (fun i j h => (hm i j h).1) he'
  have val (i : ZMod m) (x : ZMod p) : f (e (i,x)) = M i := by
    obtain ⟨j,hij,h⟩ := ht i
    exact flat_value (((hm i j hij).2 (by rwa [ZMod.card]) h).1) x
  constructor
  · intro z
    obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective z
    obtain ⟨j,hij,h⟩ := ht i
    have : Fact p.Prime := ⟨hp⟩
    refine ⟨e (j,1),lift_primitive hc hp hij (.inr one_ne_zero),?_⟩
    rwa [← map_add,Prod.mk_add_mk,val,val,val]
  refine ⟨a,b,ha,hb,hab,?_⟩
  intro z
  obtain ⟨⟨i,x⟩,rfl⟩ := e.surjective z
  rw [val,hM]
  have hz : (e (i,x)).val % m = i.val := by
    have hh : ZMod.chineseRemainder hc (e (i,x)) = (i,x) := RingEquiv.apply_symm_apply _ _
    rw [← ZMod.natCast_zmod_val (e (i,x)),map_natCast] at hh
    exact (ZMod.val_natCast ..).symm.trans (congrArg (fun t => ZMod.val t.1) hh)
  simp only [← hz,Nat.dvd_mod_iff h3]

theorem rigid (h3 : 3 ∣ m) (ho : Odd m) (h5 : ¬ 5 ∣ m) (hsq : Squarefree m) :
    RigidAt m := by
  revert m
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro inst h3 ho h5 hsq
    by_cases h : m = 3
    · subst m
      intro f hu hv he
      exact start f hu hv (by norm_num at he ⊢; exact he)
    have hm := NeZero.pos m
    let p := (m/3).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdiv := (Nat.dvd_div_iff_mul_dvd h3).mp (Nat.minFac_dvd (m/3))
    have hpd : p ∣ m := (dvd_mul_left p 3).trans hdiv
    have h7 : 7 ≤ p := by
      have h2 := Nat.odd_iff.mp ho
      have hp2 : p ≠ 2 := by intro he; rw [he] at hpd; omega
      have hp5 : p ≠ 5 := by intro he; rw [he] at hpd; contradiction
      have hp3 : p ≠ 3 := by
        intro he
        change 3*p ∣ m at hdiv
        rw [he] at hdiv
        exact (by simpa using hsq 3 hdiv)
      have := hp.two_le
      have := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
      omega
    let k := m/p
    have hk := Nat.div_lt_self hm hp.one_lt
    have heq : k*p = m := Nat.div_mul_cancel hpd
    have hkn : k ∣ m := Nat.div_dvd_of_dvd hpd
    have h3k : 3 ∣ k := (Nat.dvd_div_iff_mul_dvd hpd).mpr (by rwa [mul_comm])
    have : NeZero k := ⟨(Nat.pos_of_dvd_of_pos hkn hm).ne'⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hc := Nat.coprime_of_squarefree_mul (show Squarefree (k*p) by rwa [heq])
    have hr := descend_rigid h3k hc hp h7 (ih k hk h3k (ho.of_dvd_nat hkn)
      (fun h => h5 (h.trans hkn)) (hsq.squarefree_of_dvd hkn))
    simpa only [heq] using hr

end CoprimeThirds.Rank.Nine
