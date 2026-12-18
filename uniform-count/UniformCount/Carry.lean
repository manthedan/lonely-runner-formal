module

public import UniformCount.BooleanBinomial
public import UniformCount.Marks
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity

/-! Carries for the three coordinates of a prime-power quotient. -/

public section
namespace UniformCount
open Finset

/-- At a multiple of `n = p^k`, the binomial coefficient of order `n`
recovers the quotient modulo `p`. -/
private theorem choose_mul_carry {p n : ℕ} (hp : p.Prime) (k : ℕ) (hn : n = p^k) (x : ℕ) :
    ((x * n).choose n : ZMod p) = x := by
  have hpos : 0 < n := hn ▸ pow_pos hp.pos _
  induction x with
  | zero => simp [Nat.choose_eq_zero_of_lt hpos]
  | succ x ih =>
    rw [Nat.succ_mul, Nat.add_choose_eq, Nat.cast_sum,
        sum_eq_add_of_mem (n, 0) (0, n) (by simp) (by simp) (by simp [hpos.ne'])]
    · simp [ih]
    · rintro ⟨i, j⟩ hij ⟨hi, hj⟩
      rw [mem_antidiagonal] at hij
      have h₀ : j ≠ 0 := by
        rintro rfl
        exact hi (Prod.ext (by simpa using hij) rfl)
      have h₁ : j ≠ n := by
        rintro rfl
        exact hj (Prod.ext (by simpa using hij) rfl)
      have hz : (n.choose j : ZMod p) = 0 := by
        subst n
        exact (ZMod.natCast_eq_zero_iff _ _).mpr (hp.dvd_choose_pow h₀ h₁)
      rw [Nat.cast_mul, hz, mul_zero]

private theorem smul_carry {p n : ℕ} (hp : p.Prime) (k : ℕ) (hn : n = p^k)
    {G : Type} [AddCommGroup G] {ι : ZMod p →+ G} {g : G} {c : ZMod p}
    (hg : n • g = ι c) (x : ℕ) (hx : (x : ZMod n) = 0) :
    x • g = ι ((x.choose n : ZMod p) * c) := by
  rw [ZMod.natCast_eq_zero_iff] at hx
  obtain ⟨t, rfl⟩ := hx
  rw [Nat.mul_comm n, mul_smul, hg, ← map_nsmul, nsmul_eq_mul, choose_mul_carry hp k hn]

/-- Lift the three basis vectors and keep the residual kernel mark of each
entry. On a projected zero sum, each coordinate total contributes its carry. -/
theorem carry_polynomial {p n r : ℕ} (hp : p.Prime) (k : ℕ) (hn : n = p^k)
    {G : Type} [AddCommGroup G] (ι : ZMod p →+ G)
    (π : G →+ ZMod n × ZMod n × ZMod n) (hs : Function.Surjective π)
    (he : π.ker = ι.range) (a : Fin r → G) :
    ∃ (A : Type) (_ : AddCommMonoid A) (b : Fin r → A) (F : A → ZMod p),
      DiffDegree n F ∧ F 0 = 0 ∧ ∀ s : Finset (Fin r), ∑ i ∈ s, π (a i) = 0 →
        ∑ i ∈ s, a i = ι (F (∑ i ∈ s, b i)) := by
  have hpos : 0 < n := hn ▸ pow_pos hp.pos _
  let : NeZero n := ⟨hpos.ne'⟩
  have mark (g : G) (h : π g = 0) : ∃ c, ι c = g := by
    rwa [← AddMonoidHom.mem_ker, he, AddMonoidHom.mem_range] at h
  have lift (v : ZMod n × ZMod n × ZMod n) : ∃ g c, π g = v ∧ n • g = ι c := by
    obtain ⟨g, hg⟩ := hs v
    obtain ⟨c, hc⟩ := mark (n • g) (by ext <;> simp [map_nsmul, nsmul_eq_mul])
    exact ⟨g, c, hg, hc.symm⟩
  obtain ⟨g₁, c₁, h₁, hc₁⟩ := lift (1, 0, 0)
  obtain ⟨g₂, c₂, h₂, hc₂⟩ := lift (0, 1, 0)
  obtain ⟨g₃, c₃, h₃, hc₃⟩ := lift (0, 0, 1)
  let x := fun i => (π (a i)).1.val
  let y := fun i => (π (a i)).2.1.val
  let z := fun i => (π (a i)).2.2.val
  have decomp (i : Fin r) : ∃ c, a i = x i • g₁ + y i • g₂ + z i • g₃ + ι c := by
    obtain ⟨c, hc⟩ := mark (a i - (x i • g₁ + y i • g₂ + z i • g₃)) (by
      rw [map_sub, sub_eq_zero]
      ext <;> simp [map_nsmul, h₁, h₂, h₃, nsmul_eq_mul, x, y, z])
    exact ⟨c, by rw [hc, add_sub_cancel]⟩
  choose d hd using decomp
  let A := ℕ × ℕ × ℕ × ZMod p
  let b : Fin r → A := fun i => (x i, y i, z i, d i)
  let F : A → ZMod p := fun t =>
    (t.1.choose n : ZMod p) * c₁ + (t.2.1.choose n : ZMod p) * c₂ +
      (t.2.2.1.choose n : ZMod p) * c₃ + t.2.2.2
  refine ⟨A, inferInstance, b, F, ?_, ?_, ?_⟩
  · have hdeg (L : A →+ ℕ) (c : ZMod p) :
        DiffDegree n (fun t => ((L t).choose n : ZMod p) * c) :=
      ((DiffDegree.nat_choose n).comp L).mul (DiffDegree.const 0 c)
    let tail := AddMonoidHom.snd ℕ (ℕ × ℕ × ZMod p)
    let last := (AddMonoidHom.snd ℕ (ℕ × ZMod p)).comp tail
    exact (((hdeg (AddMonoidHom.fst _ _) c₁).add
      (hdeg ((AddMonoidHom.fst _ _).comp tail) c₂)).add
      (hdeg ((AddMonoidHom.fst _ _).comp last) c₃)).add
      ((DiffDegree.linear ((AddMonoidHom.snd _ _).comp last)).mono hpos)
  · simp [F, Nat.choose_eq_zero_of_lt hpos]
  intro s hz
  have hx : ((∑ i ∈ s, x i : ℕ) : ZMod n) = 0 := by
    simpa [x, Prod.fst_sum] using congrArg Prod.fst hz
  have hy : ((∑ i ∈ s, y i : ℕ) : ZMod n) = 0 := by
    simpa [y, Prod.fst_sum, Prod.snd_sum] using congrArg (fun t => t.2.1) hz
  have hz' : ((∑ i ∈ s, z i : ℕ) : ZMod n) = 0 := by
    simpa [z, Prod.snd_sum] using congrArg (fun t => t.2.2) hz
  simp only [hd, sum_add_distrib, sum_nsmul_assoc, F, b, A, Prod.fst_sum, Prod.snd_sum,
    map_add, map_sum, smul_carry hp k hn hc₁ _ hx, smul_carry hp k hn hc₂ _ hy,
    smul_carry hp k hn hc₃ _ hz']

end UniformCount
