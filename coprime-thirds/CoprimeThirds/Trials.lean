module

public import CoprimeThirds.Definitions
public import CoprimeThirds.MultiplesAux

/-! # Independent prime-divisibility tests on odd labels -/

@[expose] public section

namespace CoprimeThirds
open Finset

noncomputable section

variable {α : Type} [DecidableEq α]

def Trials (P : Finset ℕ) (U : Finset α) (E : ℕ → Finset α) : Prop :=
  ∀ S ⊆ P, (((U.filter fun x => ∀ p ∈ S, x ∈ E p).card) : ℝ) =
    U.card * ∏ p ∈ S, (1 / (p : ℝ))

def odds (n : ℕ) [NeZero n] := univ.filter fun x : ZMod n => ¬2 ∣ x.val

def hits (n : ℕ) [NeZero n] (p : ℕ) := univ.filter fun x : ZMod n => p ∣ x.val

variable {P : Finset ℕ} {U : Finset α} {E : ℕ → Finset α} {p : ℕ}

theorem Trials.card_hit (h : Trials P U E) (hp : p ∈ P) :
    ((U ∩ E p).card : ℝ) = U.card * (1 / (p : ℝ)) := by
  have eq : (U.filter fun x => ∀ q ∈ ({p} : Finset ℕ), x ∈ E q) = U ∩ E p := by
    ext x
    simp
  simpa only [eq, prod_singleton] using h {p} (singleton_subset_iff.mpr hp)

theorem Trials.hit (h : Trials P U E) (hp : p ∈ P) :
    Trials (P.erase p) (U ∩ E p) E := by
  intro S hS
  have hnot : p ∉ S := fun hs => (mem_erase.mp (hS hs)).1 rfl
  have eq : ((U ∩ E p).filter fun x => ∀ q ∈ S, x ∈ E q) =
      U.filter fun x => ∀ q ∈ insert p S, x ∈ E q := by
    ext x
    simp [and_assoc]
  rw [eq,h _ (insert_subset_iff.mpr ⟨hp,hS.trans (erase_subset _ _)⟩),
    prod_insert hnot,h.card_hit hp,mul_assoc]

theorem Trials.miss (h : Trials P U E) (hp : p ∈ P) :
    Trials (P.erase p) (U \ E p) E := by
  intro S hS
  let f := fun x => ∀ q ∈ S, x ∈ E q
  have he : ((U \ E p).filter f).card + ((U ∩ E p).filter f).card = (U.filter f).card := by
    have e₁ : (U \ E p).filter f = (U.filter f) \ E p := by ext; simp; tauto
    have e₂ : (U ∩ E p).filter f = U.filter f ∩ E p := by ext; simp; tauto
    rw [e₁,e₂,card_sdiff_add_card_inter]
  have he' := congrArg (Nat.cast (R := ℝ)) he
  have hc := congrArg (Nat.cast (R := ℝ)) (card_sdiff_add_card_inter U (E p))
  push_cast at he' hc
  unfold f at he'
  rw [h _ (hS.trans (erase_subset _ _)), h.hit hp S hS, ← hc, add_mul] at he'
  exact add_right_cancel he'

variable {n : ℕ} [NeZero n]

theorem full_trials (n : ℕ) [NeZero n] :
    Trials n.primeFactors univ (hits n) := by
  intro S hS
  let d := ∏ p ∈ S, p
  have hd : d ∣ n := (prod_dvd_prod_of_subset _ _ (fun p => p) hS).trans
    (Nat.prod_primeFactors_dvd _)
  have hdpos := Nat.pos_of_dvd_of_pos hd (NeZero.pos n)
  let : NeZero d := ⟨hdpos.ne'⟩
  have eq : (univ.filter fun x : ZMod n => ∀ p ∈ S, x ∈ hits n p) =
      univ.filter fun x : ZMod n => ZMod.castHom hd (ZMod d) x = 0 := by
    ext x
    simp only [hits,mem_filter,mem_univ,true_and,ZMod.castHom_apply,ZMod.cast_eq_val,
      ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      by_cases hx : x.val = 0
      · rw [hx]; exact dvd_zero _
      have hs : S ⊆ x.val.primeFactors := fun p hp =>
        (Nat.prime_of_mem_primeFactors (hS hp)).mem_primeFactors (h p hp) hx
      exact (prod_dvd_prod_of_subset _ _ (fun p => p) hs).trans (Nat.prod_primeFactors_dvd _)
    · exact fun he p hp => (dvd_prod_of_mem (fun p => p) hp).trans he
  rw [eq,card_cast_fiber,card_univ,ZMod.card,Nat.cast_div hd (by positivity)]
  simp [d,div_eq_mul_inv]

theorem odds_trials (he : 2 ∣ n) : Trials (oddPrimes n) (odds n) (hits n) := by
  have e : odds n = univ \ hits n 2 := by ext; simp [odds,hits]
  rw [e]
  exact (full_trials n).miss (Nat.prime_two.mem_primeFactors he (NeZero.ne n))

theorem odds_card (he : 2 ∣ n) : (odds n).card = n/2 := by
  have hc : (hits n 2).card = n / 2 := by
    have e : hits n 2 = univ.filter fun x : ZMod n => ZMod.castHom he (ZMod 2) x = 0 := by
      ext x
      simp only [mem_filter,hits,ZMod.castHom_apply,ZMod.cast_eq_val,ZMod.natCast_eq_zero_iff]
    rw [e,card_cast_fiber]
  have e : odds n = univ \ hits n 2 := by ext; simp [odds,hits]
  rw [e,card_sdiff_of_subset (subset_univ _),hc,card_univ,ZMod.card]
  omega

end
end CoprimeThirds
