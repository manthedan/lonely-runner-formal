module

public import CoprimeThirds.Descent

/-! # Equality under refinement

Each class is the first entry of a tight constraint. Refinement by a
prime larger than the score parameter forces three constant rows. Taking
the second new coordinate equal to one supplies a tight constraint for
every child of the first class, so the argument can be iterated. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Rank
open Finset

variable {n m p : ℕ} [NeZero n] [NeZero m] [NeZero p] {Q : ℝ} {A : Finset (ZMod n)}

def Tight (Q : ℝ) (A : Finset (ZMod n)) (hd : m ∣ n) : Prop :=
  ∀ i : ZMod m, ∃ j : ZMod m, Nat.Coprime (i.val.gcd j.val) m ∧
    L Q (density A hd i) + L Q (density A hd j) + L Q (density A hd (i+j)) = 1

private lemma flat_value {f : ZMod p → ℝ} (hf : Flat f) (x : ZMod p) : f x = mean f := by
  have he : f = fun _ => f x := funext fun y => hf y x
  unfold mean
  conv_rhs => rw [he]
  rw [sum_const, card_univ, nsmul_eq_mul, ZMod.card, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast NeZero.ne p

lemma tight_three (hd : 3 ∣ n) (hQ : 2 ≤ Q) (h : Valid Q A hd)
    (he : 3 * (A.card : ℝ) = (1 + 2/Q)*n) :
    Tight Q A hd := by
  have h₁ : density A hd 0 + density A hd 1 + density A hd (-1) = 1 + 2/Q := by
    rw [total, div_eq_iff (divisor_pos hd).ne']
    have h₂ : 3 * (↑(n/3 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
    linarith [congrArg ((1 + 2/Q) * ·) h₂]
  obtain ⟨_,_,_,hB,hC⟩ := (terminal hd hQ h).2 h₁
  intro i
  rcases (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = -1) i with rfl|rfl|rfl
  · refine ⟨1,by decide,?_⟩
    rw [zero_add]; linarith
  · refine ⟨0,by decide,?_⟩
    rw [add_zero]; linarith
  · refine ⟨0,by decide,?_⟩
    rw [add_zero]; linarith

lemma tight_prime (hd : m*p ∣ n) (hm : m ∣ n) (hc : Nat.Coprime m p)
    (hp : p.Prime) (hQ : 2 ≤ Q) (hpQ : Q < p) (hs : Sorted p Q)
    (h : Valid Q A hd) (ht : Tight Q A hm) :
    Tight Q A hd ∧ ∀ z, density A hd z =
      density A hm (ZMod.castHom (dvd_mul_right m p) (ZMod m) z) := by
  let f := (ZMod.chineseRemainder hc).symm
  have hstep (i : ZMod m) (x : ZMod p) :
      density A hd (f (i,x)) = density A hm i ∧
      ∃ t : ZMod (m*p), Nat.Coprime ((f (i,x)).val.gcd t.val) (m*p) ∧
        L Q (density A hd (f (i,x))) + L Q (density A hd t) +
          L Q (density A hd (f (i,x) + t)) = 1 := by
    obtain ⟨j,hij,he⟩ := ht i
    have hs' := (prime_step hd hc hp hQ hs h hij).2 (by rwa [ZMod.card])
    rw [liftRow_mean A hd hc hm, liftRow_mean A hd hc hm, liftRow_mean A hd hc hm] at hs'
    obtain ⟨hi,hj,hk⟩ := hs' he
    have val (a : ZMod m) (z : ZMod p) (ha : Flat (liftRow A hd hc a)) :
        density A hd (f (a,z)) = density A hm a :=
      (flat_value ha z).trans (liftRow_mean A hd hc hm a)
    have h1 : (1 : ZMod p) ≠ 0 := by
      have : Fact p.Prime := ⟨hp⟩
      exact one_ne_zero
    refine ⟨val i x hi, f (j,1),lift_primitive hc hp hij (.inr h1),?_⟩
    rw [← map_add,Prod.mk_add_mk,val _ _ hi,val _ _ hj,val _ _ hk]
    exact he
  have hex (z : ZMod (m*p)) : ∃ i x, z = f (i,x) := by
    obtain ⟨⟨i,x⟩,rfl⟩ := f.surjective z
    exact ⟨i,x,rfl⟩
  constructor
  · intro z
    obtain ⟨i,x,rfl⟩ := hex z
    exact (hstep i x).2
  intro z
  obtain ⟨i,x,rfl⟩ := hex z
  have hfst : ZMod.castHom (dvd_mul_right m p) (ZMod m) (f (i,x)) = i :=
    by
      have h₁ := (ZMod.chineseRemainder hc).apply_symm_apply (i,x)
      change ZMod.chineseRemainder hc (f (i,x)) = (i,x) at h₁
      rw [← ZMod.natCast_zmod_val (f (i,x)),map_natCast] at h₁ ⊢
      exact congrArg Prod.fst h₁
  rw [hfst]
  exact (hstep i x).1


omit [NeZero n] [NeZero m] [NeZero p] in
private lemma tight_transfer {d : ℕ} (hm : m ∣ n) (hp : p ∣ n) (hd : d ∣ n)
    (hmp : m ∣ p) (hpd : p ∣ d) (h₁ : ∀ z, density A hp z =
      density A hm (ZMod.castHom hmp (ZMod m) z))
    (h₂ : ∀ z, density A hd z = density A hp (ZMod.castHom hpd (ZMod p) z)) :
    ∀ z, density A hd z = density A hm (ZMod.castHom (hmp.trans hpd) (ZMod m) z) := by
  intro z
  rw [h₂,h₁,← RingHom.comp_apply,ZMod.castHom_comp]

omit [NeZero n] [NeZero m] in
private lemma tight_eq {a b : ℕ} (he : a = b) (hm : m ∣ n) (ha : a ∣ n) (hb : b ∣ n)
    (hma : m ∣ a) (hmb : m ∣ b)
    (ht : Tight Q A ha) (hf : ∀ z, density A ha z =
      density A hm (ZMod.castHom hma (ZMod m) z)) :
    Tight Q A hb ∧ ∀ z, density A hb z = density A hm (ZMod.castHom hmb (ZMod m) z) := by
  subst b
  exact ⟨ht,hf⟩

omit [NeZero m] in
/-- Any chain of new coordinates strictly above the score parameter
preserves the density in each original class. -/
theorem refine_tight (hm : m ∣ n) (hQ : 2 ≤ Q) (ht : Tight Q A hm)
    (d : ℕ) (hd : m*d ∣ n) (hsq : Squarefree (m*d))
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → Sorted p Q ∧ Q < p)
    (h : Valid Q A hd) : Tight Q A hd ∧ ∀ z, density A hd z =
      density A hm (ZMod.castHom (dvd_mul_right m d) (ZMod m) z) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases he : d = 1
    · subst d
      exact tight_eq (mul_one m).symm hm hm hd dvd_rfl (dvd_mul_right m 1) ht
        (fun z => by rw [ZMod.castHom_self,RingHom.id_apply])
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ((dvd_mul_left d m).trans hd) (NeZero.pos n)
    let p := d.minFac
    have hp : p.Prime := Nat.minFac_prime he
    have hpd : p ∣ d := Nat.minFac_dvd _
    let : NeZero p := ⟨hp.ne_zero⟩
    let k := d/p
    have hk : k < d := Nat.div_lt_self hd0 hp.one_lt
    have hkd : k ∣ d := Nat.div_dvd_of_dvd hpd
    have heq : m*k*p = m*d := by rw [mul_assoc,Nat.div_mul_cancel hpd]
    have hprod : m*k*p ∣ n := heq.symm ▸ hd
    have hsq' : Squarefree (m*k*p) := heq.symm ▸ hsq
    have hvalid : Valid Q A hprod := by simpa only [heq] using h
    have hkm : m*k ∣ n := (dvd_mul_right _ _).trans hprod
    let : NeZero (m*k) := ⟨(Nat.pos_of_dvd_of_pos hkm (NeZero.pos n)).ne'⟩
    have hc := Nat.coprime_of_squarefree_mul hsq'
    obtain ⟨hsp,hpQ⟩ := hs p hp hpd
    obtain ⟨ht',h₁⟩ := ih k hk hkm (hsq'.squarefree_of_dvd (dvd_mul_right _ _))
      (fun r hr hrd => hs _ hr (hrd.trans hkd)) (prime_descent hprod hc hp hQ hsp hvalid hkm)
    obtain ⟨ht'',h₂⟩ := tight_prime hprod hkm hc hp hQ hpQ hsp hvalid ht'
    have h₃ := tight_transfer hm hkm hprod (dvd_mul_right _ _) (dvd_mul_right _ _) h₁ h₂
    exact tight_eq heq hm hprod hd ((dvd_mul_right m k).trans (dvd_mul_right _ p))
      (dvd_mul_right _ _) ht'' h₃

theorem equality_profile (hd : 3 ∣ n) (hQ : 2 ≤ Q)
    (hs : ∀ p ∈ n.primeFactors.erase 3, Sorted p Q) (h : Valid Q A n.prod_primeFactors_dvd)
    (he : 3 * (A.card : ℝ) = (1 + 2/Q)*n)
    {d : ℕ} (hm : 3*d ∣ n) (hsq : Squarefree (3*d))
    (hlarge : ∀ p : ℕ, p.Prime → p ∣ d → Q < p) :
    Tight Q A hm ∧ ∀ z, density A hm z =
      density A hd (ZMod.castHom (dvd_mul_right 3 d) (ZMod 3) z) := by
  have ht := tight_three hd hQ (retain hd Nat.prime_three.squarefree hQ (A := A)
    (fun p hp hh => hs p (mem_erase.mpr ⟨by rintro rfl; exact hh dvd_rfl,hp⟩)) h) he
  let : NeZero (3*d) := ⟨hsq.ne_zero⟩
  refine refine_tight hd hQ ht d hm hsq ?_ (retain hm hsq hQ ?_ h)
  · intro p hp hpd
    have hpn := hpd.trans ((dvd_mul_left _ _).trans hm)
    have hn : p ≠ 3 := by
      rintro rfl
      exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt dvd_rfl hpd
        (Nat.coprime_of_squarefree_mul hsq)
    exact ⟨hs _ (mem_erase.mpr ⟨hn,hp.mem_primeFactors hpn (NeZero.ne n)⟩),hlarge _ hp hpd⟩
  intro p hp hh
  exact hs _ (mem_erase.mpr ⟨by rintro rfl; exact hh (dvd_mul_right _ _),hp⟩)

end CoprimeThirds.Rank
