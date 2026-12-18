module

public import UniformCount.Standard

/-! Exact kernel sums of the initial segment with `n-1, n-1, mn-1` basis vectors. -/

public section
namespace UniformCount
open Finset

private theorem basis_last_bound {n q m : ℕ} (hn : 0 < n) (hm : 1 ≤ m) (hmq : m ≤ q)
    (s : Finset (Fin ((m+2)*n-3))) :
    (∑ i ∈ s, basisTuple n (n*q) _ i).2.2.val < n*m := by
  let k := 2*(n-1)
  let t := s.filter (fun i => k ≤ i.val ∧ i.val < k + (n*q-1))
  have ht : t.card ≤ (Ico k ((m+2)*n-3)).card := by
    apply card_le_card_of_injOn Fin.val _ Fin.val_injective.injOn
    intro i hi
    exact mem_Ico.mpr ⟨(mem_filter.mp hi).2.1, i.isLt⟩
  have hm' : 0 < n*m := Nat.mul_pos hn hm
  rw [Nat.card_Ico] at ht
  have hlen : (m+2)*n = n*m + 2*n := by rw [Nat.add_mul, Nat.mul_comm m n]
  have hlt : t.card < n*m := by unfold k at ht; omega
  simp only [Prod.snd_sum, basisTuple]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  change (t.card : ZMod (n*q)).val < n*m
  rw [ZMod.val_cast_of_lt (hlt.trans_le (Nat.mul_le_mul_left _ hmq))]
  exact hlt

private theorem basis_attains {n q m j : ℕ} (hn : 0 < n) (hmq : m ≤ q)
    (hj : 0 < j) (hjm : j < m) :
    ∃ s : Finset (Fin ((m+2)*n-3)), s.Nonempty ∧
      ∑ i ∈ s, basisTuple n (n*q) _ i = inclusion n q j := by
  have hlen : (m+2)*n-3 = n*m + 2*n-3 := by rw [Nat.add_mul, Nat.mul_comm m n]
  have hlt := Nat.mul_lt_mul_of_pos_left hjm hn
  let e : Fin (n*j) ↪ Fin ((m+2)*n-3) :=
    ⟨fun i => ⟨2*(n-1) + i.val, by omega⟩, by
      intro i j h
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  refine ⟨univ.map e, ?_, ?_⟩
  · rw [← card_pos, card_map, card_univ, Fintype.card_fin]
    exact Nat.mul_pos hn hj
  have he (i : Fin (n*j)) : basisTuple n (n*q) _ (e i) = (0, 0, 1) := by
    have hle := Nat.mul_le_mul_left n hmq
    have hv : (e i).val = 2*(n-1) + i.val := rfl
    simp only [basisTuple, hv]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  rw [sum_map, sum_congr rfl (fun i _ => he i), sum_const, card_univ, Fintype.card_fin,
    Prod.smul_mk, Prod.smul_mk, smul_zero, nsmul_eq_mul, mul_one, inclusion_nat]

/-- The sharp example realizes precisely the residues with representatives in `[1,m)`. -/
theorem sharp (n q m : ℕ) (hn : 0 < n) (hm : 1 ≤ m) (hmq : m ≤ q) :
    ∃ (ι : ZMod q →+ ZMod n × ZMod n × ZMod (n*q))
      (π : ZMod n × ZMod n × ZMod (n*q) →+ ZMod n × ZMod n × ZMod n)
      (a : Fin ((m+2)*n-3) → ZMod n × ZMod n × ZMod (n*q)),
      Function.Injective ι ∧ Function.Surjective π ∧ π.ker = ι.range ∧
      (∀ j : ℕ, ι j = (0, 0, ↑(n*j))) ∧
      (∀ x, π x = (x.1, x.2.1, (x.2.2.val : ZMod n))) ∧
      ¬ HasNonemptyZeroSum a ∧
      (∀ c : ZMod q, (∃ s : Finset (Fin ((m+2)*n-3)), s.Nonempty ∧
        ∑ i ∈ s, a i = ι c) ↔ 0 < c.val ∧ c.val < m) := by
  have hq : 0 < q := hm.trans hmq
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (n*q) := ⟨(Nat.mul_pos hn hq).ne'⟩
  have hfree : ¬ HasNonemptyZeroSum (basisTuple n (n*q) ((m+2)*n-3)) := by
    apply basisTuple_free hn (Nat.mul_pos hn hq)
    rw [Nat.add_mul, Nat.mul_comm m n]
    have := Nat.mul_le_mul_left n hmq
    omega
  refine ⟨inclusion n q, reduction n q, basisTuple n (n*q) _, inclusion_injective n q hn hq,
    reduction_surjective n q, reduction_ker n q hn hq, inclusion_nat n q, reduction_val n q,
    hfree, ?_⟩
  intro c
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨ZMod.val_pos.mpr ?_, ?_⟩
    · rintro rfl
      exact hfree ⟨s, hs, h.trans (map_zero _)⟩
    · have hlt := basis_last_bound (q := q) hn hm hmq s
      rw [h, inclusion_val] at hlt
      dsimp at hlt
      rw [ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left c.val_lt hn)] at hlt
      exact Nat.lt_of_mul_lt_mul_left hlt
  · rintro ⟨hc, hcm⟩
    simpa only [ZMod.natCast_zmod_val] using basis_attains hn hmq hc hcm

end UniformCount
