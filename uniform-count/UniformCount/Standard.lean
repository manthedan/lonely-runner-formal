module

public import UniformCount.Lower

/-! The cyclic kernel of reduction in the third coordinate. -/

@[expose] public section
namespace UniformCount

/-- The generator of the cyclic kernel is `n` times the last basis vector. -/
def inclusion (n q : ℕ) : ZMod q →+ ZMod n × ZMod n × ZMod (n*q) :=
  ZMod.lift q ⟨
    { toFun := fun j : ℤ => (0, 0, (n : ZMod (n*q)) * j)
      map_zero' := by simp
      map_add' := by intros; simp [mul_add] },
    by
      change (0, 0, (n : ZMod (n*q)) * ((q : ℤ) : ZMod (n*q))) = _
      rw [Int.cast_natCast, ← Nat.cast_mul, ZMod.natCast_self]
      rfl⟩

theorem inclusion_nat (n q j : ℕ) : inclusion n q j = (0, 0, ↑(n*j)) := by
  unfold inclusion
  rw [← Int.cast_natCast j, ZMod.lift_coe]
  change (0, 0, (n : ZMod (n*q)) * ((j : ℤ) : ZMod (n*q))) = _
  rw [Int.cast_natCast, Nat.cast_mul]

theorem inclusion_val (n q : ℕ) [NeZero q] (x : ZMod q) :
    inclusion n q x = (0, 0, ↑(n*x.val)) := by
  simpa only [ZMod.natCast_zmod_val] using inclusion_nat n q x.val

theorem inclusion_injective (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    Function.Injective (inclusion n q) := by
  have : NeZero q := ⟨hq.ne'⟩
  intro x y h
  rw [inclusion_val, inclusion_val] at h
  have hv := congrArg ZMod.val (Prod.mk.inj (Prod.mk.inj h).2).2
  rw [ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left x.val_lt hn),
      ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left y.val_lt hn)] at hv
  exact ZMod.val_injective q (Nat.mul_left_cancel hn hv)

/-- Reduction modulo `n` fixes the two short coordinates. -/
def reduction (n q : ℕ) : ZMod n × ZMod n × ZMod (n*q) →+ ZMod n × ZMod n × ZMod n where
  toFun x := (x.1, x.2.1, ZMod.castHom (dvd_mul_right n q) (ZMod n) x.2.2)
  map_zero' := by simp
  map_add' := by intros; simp

theorem reduction_val (n q : ℕ) [NeZero (n*q)] (x : ZMod n × ZMod n × ZMod (n*q)) :
    reduction n q x = (x.1, x.2.1, (x.2.2.val : ZMod n)) := by
  simp only [reduction, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply,
    ZMod.cast_eq_val]

theorem reduction_surjective (n q : ℕ) : Function.Surjective (reduction n q) := by
  rintro ⟨x, y, z⟩
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (dvd_mul_right n q) z
  exact ⟨(x, y, a), congrArg (fun t => (x, y, t)) ha⟩

theorem reduction_ker (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (reduction n q).ker = (inclusion n q).range := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero (n*q) := ⟨(Nat.mul_pos hn hq).ne'⟩
  ext x
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_range]
  constructor
  · intro h
    rw [reduction_val] at h
    obtain ⟨hx, hy, hz⟩ : x.1 = 0 ∧ x.2.1 = 0 ∧ (x.2.2.val : ZMod n) = 0 :=
      ⟨(Prod.mk.inj h).1, Prod.mk.inj (Prod.mk.inj h).2⟩
    obtain ⟨j, hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hz
    refine ⟨(j : ZMod q), ?_⟩
    rw [inclusion_nat, ← hj, ZMod.natCast_zmod_val]
    exact Prod.ext hx.symm (Prod.ext hy.symm rfl)
  · rintro ⟨c, rfl⟩
    rw [inclusion_val, reduction_val]
    dsimp
    rw [ZMod.val_cast_of_lt (Nat.mul_lt_mul_of_pos_left c.val_lt hn),
      Nat.cast_mul, ZMod.natCast_self, zero_mul]
    rfl

theorem standard_exact (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    ∃ (ι : ZMod q →+ ZMod n × ZMod n × ZMod (n*q))
      (π : ZMod n × ZMod n × ZMod (n*q) →+ ZMod n × ZMod n × ZMod n),
      Function.Injective ι ∧ Function.Surjective π ∧ π.ker = ι.range :=
  ⟨inclusion n q, reduction n q, inclusion_injective n q hn hq, reduction_surjective n q,
    reduction_ker n q hn hq⟩

end UniformCount
