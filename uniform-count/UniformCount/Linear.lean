module

public import UniformCount.Marks
public import UniformCount.Composite

/-! A uniform linear bound. After the first projected zero, each additional
mark costs at most another `n` positions. -/

public section
namespace UniformCount
open Finset

theorem short_zero (n r : ℕ) (hn : 0 < n) (hr : 2 * 10^114 * n ≤ r)
    (a : Fin r → ZMod n × ZMod n × ZMod n) :
    ∃ s : Finset (Fin r), s.card = n ∧ ∑ i ∈ s, a i = 0 := by
  have hb : adBound 3 = 10^114 := by decide
  obtain ⟨s, _, hc, hz⟩ := composite_zero hn a univ (by
    rw [card_univ, Fintype.card_fin, hb]
    exact hr)
  exact ⟨s, hc, hz⟩

theorem linear_count (n q m : ℕ) (hn : 0 < n) (hm : 1 ≤ m) (hmq : m ≤ q)
    (G : Type) [AddCommGroup G] [Finite G]
    (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n)
    (_hi : Function.Injective ι) (_hs : Function.Surjective π) (he : π.ker = ι.range)
    (r : ℕ) (a : Fin r → G) (hr : (m - 1 + 2 * 10^114) * n ≤ r) :
    HasNonemptyZeroSum a ∨
      ∃ A : Finset (ZMod q), m ≤ A.card ∧
        ∀ c ∈ A, ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c := by
  change Success ι a m
  induction m, hm using Nat.le_induction generalizing r with
  | base =>
    obtain ⟨s, hc, hz⟩ := short_zero n r hn (by simpa using hr) (π ∘ a)
    exact one_mark he a s (card_pos.mp (hc.symm ▸ hn)) hz
  | succ m hm ih =>
    have hh : 2 * 10^114 * n ≤ r :=
      (Nat.mul_le_mul_right n (Nat.le_add_left _ _)).trans hr
    obtain ⟨s, hc, hz⟩ := short_zero n r hn hh (π ∘ a)
    refine delete_step he a s (card_pos.mp (hc.symm ▸ hn)) hz (fun b => ih (by omega) _ b ?_)
    rw [hc]
    rw [Nat.add_mul, Nat.add_sub_cancel] at hr
    rw [Nat.add_mul, Nat.sub_mul, Nat.one_mul]
    have : n ≤ m*n := by simpa using Nat.mul_le_mul_right n hm
    omega

theorem linear_upper (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    davenport (ZMod n × ZMod n × ZMod (n*q)) ≤ (q - 1 + 2 * 10^114) * n := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (n*q) := ⟨(Nat.mul_pos hn hq).ne'⟩
  obtain ⟨ι, π, hi, hs, he⟩ := standard_exact n q hn hq
  apply davenport_le
  intro a
  exact Success.all (linear_count n q q hn hq le_rfl _ ι π hi hs he _ a le_rfl)

end UniformCount
