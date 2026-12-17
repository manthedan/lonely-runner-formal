module

public import CoprimeThirds.MomentBase

/-! # Sieve in a single arithmetic progression

At each prime the Chinese remainder theorem identifies the removed
multiples with one progression of the new modulus. Subtracting the two
sieved counts doubles the previous absolute error. -/

@[expose] public section
noncomputable section
namespace CoprimeThirds.Sieve
open Finset

def sift (N L a : ℕ) (P : Finset ℕ) :=
  (range N).filter fun y => y%L = a%L ∧ ∀ p ∈ P, ¬p ∣ y

def mass (P : Finset ℕ) := ∏ p ∈ P, (1-1/(p:ℝ))

private lemma base {N L a : ℕ} (hL : 0 < L) :
    |(#(sift N L a ∅) : ℝ) - N / (L:ℝ)| ≤ 1 := by
  have hl : N/L ≤ #(sift N L a ∅) := by
    rw [← card_range (N/L)]
    apply card_le_card_of_injOn (fun i => a%L + L*i)
    · intro i hi
      have h := Nat.mul_le_mul_left L (show i+1 ≤ N/L from mem_range.mp hi)
      rw [Nat.mul_add,mul_one] at h
      have h' := Nat.mul_div_le N L
      have hmod := Nat.mod_lt a hL
      refine mem_filter.mpr ⟨mem_range.mpr ?_,?_,by simp⟩
      · change a%L + L*i < N
        omega
      simp
    intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel h)
  have hu : #(sift N L a ∅) ≤ N/L + 1 := by
    rw [← card_range (N/L + 1)]
    apply card_le_card_of_injOn (fun i => i/L)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (mem_filter.mp hi).1).le))
    intro x hx y hy h
    have hx' := (mem_filter.mp hx).2.1
    have hy' := (mem_filter.mp hy).2.1
    rw [← Nat.mod_add_div x L,← Nat.mod_add_div y L,show x/L = y/L from h,hx',hy']
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hm : N < (N/L+1)*L := by
    have := Nat.mod_add_div N L
    have := Nat.mod_lt N hL
    rw [add_mul,one_mul,mul_comm (N/L)]
    omega
  have h₁ : (N:ℝ) < ((#(sift N L a ∅) : ℝ) + 1)*L := by
    exact_mod_cast hm.trans_le (Nat.mul_le_mul_right L (Nat.add_le_add_right hl 1))
  have h₂ : (#(sift N L a ∅) : ℝ)*L ≤ (N:ℝ)+L := by
    have h := Nat.mul_le_mul_right L hu
    rw [add_mul,one_mul] at h
    exact_mod_cast h.trans (Nat.add_le_add_right (Nat.div_mul_le_self N L) L)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

private lemma split (N L a p : ℕ) (P : Finset ℕ) (hco : L.Coprime p) :
    #(sift N L a (insert p P)) + #(sift N (L*p) (Nat.chineseRemainder hco a 0).val P) =
      #(sift N L a P) := by
  let b := Nat.chineseRemainder hco a 0
  have he (y : ℕ) : y%(L*p) = b.val%(L*p) ↔ y%L = a%L ∧ p ∣ y := by
    change y ≡ b.val [MOD L*p] ↔ _
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hco]
    simp only [Nat.ModEq, show b.val%L = a%L from b.property.1,
      show b.val%p = 0%p from b.property.2, Nat.zero_mod,Nat.dvd_iff_mod_eq_zero]
  have h₁ : sift N L a (insert p P) = (sift N L a P).filter (fun y => ¬p ∣ y) := by
    ext x
    simp only [sift,mem_filter,forall_mem_insert]
    tauto
  have h₂ : sift N (L*p) b.val P = (sift N L a P).filter (fun y => p ∣ y) := by
    ext x
    simp only [sift,mem_filter,he]
    tauto
  rw [h₁,h₂,add_comm]
  exact card_filter_add_card_filter_not ..

theorem estimate {N L a : ℕ} (hL : 0 < L) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ ¬p ∣ L) :
    |(#(sift N L a P) : ℝ) - (N:ℝ)/L * mass P| ≤ 2^#P := by
  induction P using Finset.induction_on generalizing L a with
  | empty => simpa [mass] using base (a := a) (N := N) hL
  | @insert p P hp ih =>
    obtain ⟨hpp,hpL⟩ := hP p (mem_insert_self ..)
    have hco : L.Coprime p := (hpp.coprime_iff_not_dvd.mpr hpL).symm
    have ht (q : ℕ) (hq : q ∈ P) := hP q (mem_insert_of_mem hq)
    have ht' (q : ℕ) (hq : q ∈ P) : q.Prime ∧ ¬q ∣ L*p := by
      obtain ⟨hqp,hqL⟩ := ht q hq
      refine ⟨hqp, fun hd => ?_⟩
      have he := (Nat.prime_dvd_prime_iff_eq hqp hpp).mp ((hqp.dvd_mul.mp hd).resolve_left hqL)
      exact hp (he ▸ hq)
    let b := Nat.chineseRemainder hco a 0
    have hh := ih (a := a) hL ht
    have hh' := ih (a := b.val) (Nat.mul_pos hL hpp.pos) ht'
    have hcard : (#(sift N L a (insert p P)) : ℝ) + #(sift N (L*p) b.val P) =
        #(sift N L a P) := by exact_mod_cast split N L a p P hco
    have hm : mass (insert p P) = (1 - 1/(p:ℝ)) * mass P := prod_insert hp
    rw [eq_sub_iff_add_eq.mpr hcard,hm,card_insert_of_notMem hp,pow_succ]
    rw [show ((#(sift N L a P):ℝ) - #(sift N (L*p) b.val P)) -
        (N:ℝ)/L * ((1 - 1/(p:ℝ))*mass P) =
        ((#(sift N L a P):ℝ) - (N:ℝ)/L*mass P) -
        ((#(sift N (L*p) b.val P):ℝ) - (N:ℝ)/(↑(L*p:ℕ):ℝ)*mass P) by
      simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]; ring]
    exact (abs_sub ..).trans (by linarith only [hh,hh'])

end CoprimeThirds.Sieve
