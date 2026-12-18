module

public import UniformCount.FourierProjection
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index

/-! Character extension and reduction through the factorial torsion.
Duality supplies the extension without choosing successive roots. -/

public section
namespace UniformCount
variable {G V : Type} [AddCommGroup G] [AddCommGroup V] [Finite G] [Finite V]
  {b n : ℕ}

theorem extend_character (π : G →+ V) (ψ : AddChar G ℂ)
    (h : ∀ x, π x = 0 → ψ x = 1) :
    ∃ χ : AddChar V ℂ, χ.compAddMonoidHom π = ψ := by
  let r : AddChar V ℂ →+ AddChar G ℂ :=
    { toFun := fun χ => χ.compAddMonoidHom π
      map_zero' := rfl
      map_add' := by intros; rfl }
  change ψ ∈ r.range
  by_contra hn
  let q := QuotientAddGroup.mk' r.range
  have hq : q ψ ≠ 0 := by
    rw [Ne, ← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
    exact hn
  obtain ⟨θ,hθ⟩ := AddChar.exists_apply_ne_zero.mpr hq
  obtain ⟨x,hx⟩ := AddChar.doubleDualEmb_bijective.surjective (θ.compAddMonoidHom q)
  have hπ : π x = 0 := by
    apply AddChar.forall_apply_eq_zero.mp
    intro χ
    have hz : q (r χ) = 0 := by
      rw [← AddMonoidHom.mem_ker, QuotientAddGroup.ker_mk']
      exact ⟨χ, rfl⟩
    change (AddChar.doubleDualEmb x : AddChar (AddChar G ℂ) ℂ) (r χ) = 1
    rw [hx, AddChar.compAddMonoidHom_apply, hz, AddChar.map_zero_eq_one]
  apply hθ
  change θ.compAddMonoidHom q ψ = 1
  rw [← hx]
  exact h x hπ

omit [Finite G] [Finite V] in
private theorem eval_one_inj [NeZero n] :
    Function.Injective (fun x : ZMod n => AddChar.zmodAddEquiv x 1) := by
  intro x y he
  apply AddChar.zmodAddEquiv.injective
  apply AddChar.ext
  intro z
  have hz : z.val • (1 : ZMod n) = z := by simp [nsmul_eq_mul]
  rw [← hz, AddChar.map_nsmul_eq_pow, AddChar.map_nsmul_eq_pow]
  exact congrArg (· ^ z.val) he

theorem extend_row [NeZero n] (hn : ∀ v : V, n • v = 0) (π : G →+ V)
    (f : G →+ ZMod n) (h : ∀ x, π x = 0 → f x = 0) :
    ∃ L : V →+ ZMod n, ∀ x, L (π x) = f x := by
  let ψ : AddChar G ℂ :=
    { toFun := fun x => AddChar.zmodAddEquiv (f x) 1
      map_zero_eq_one' := by rw [map_zero, map_zero]; rfl
      map_add_eq_mul' := by intros; rw [map_add, map_add, AddChar.add_apply] }
  obtain ⟨χ,hχ⟩ := extend_character π ψ (by
    intro x hx
    change AddChar.zmodAddEquiv (f x) 1 = 1
    rw [h _ hx, map_zero]
    rfl)
  obtain ⟨L,hL⟩ := character_exponent hn χ
  exact ⟨L,fun x => eval_one_inj ((hL _).trans (DFunLike.congr_fun hχ x))⟩

/-- Reduction modulo n kills all b-torsion in the larger residue ring. -/
theorem reduce_row [NeZero n] (hb : 0 < b) (hn : ∀ v : V, n • v = 0)
    (π : G →+ V) (hk : ∀ x, π x = 0 → b • x = 0) (f : G →+ ZMod (b*n)) :
    ∃ L : V →+ ZMod n, ∀ x, L (π x) = ((f x).valMinAbs : ZMod n) := by
  let : NeZero (b*n) := ⟨Nat.mul_ne_zero hb.ne' (NeZero.ne n)⟩
  let r := ZMod.castHom (dvd_mul_left n b) (ZMod n)
  have h (x) (hx : π x = 0) : r (f x) = 0 := by
    have he : b • f x = 0 := by rw [← map_nsmul, hk _ hx, map_zero]
    have hd : b*n ∣ b*(f x).val := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ← nsmul_eq_mul, he]
    rw [← ZMod.natCast_zmod_val (f x), map_natCast, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mul_dvd_mul_left hb hd
  obtain ⟨L,hL⟩ := extend_row hn π (r.toAddMonoidHom.comp f) h
  refine ⟨L, fun x => (hL x).trans ?_⟩
  exact (congrArg r (ZMod.coe_valMinAbs (f x)).symm).trans (map_intCast r _)

omit [Finite G] [Finite V] in
theorem row_size [NeZero n] (π : G →+ V) (L : V →+ ZMod n) (x : G) (t : ℤ)
    (ht : t ≠ 0) (he : L (π x) = (t : ZMod n)) :
    n ≤ Nat.card (L.comp π).range * t.natAbs := by
  let f := L.comp π
  let d := Nat.card f.range
  have hd : d • f x = 0 := congrArg Subtype.val
    (addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard (f.rangeRestrict x)))
  change d • L (π x) = 0 at hd
  rw [he] at hd
  apply Nat.le_of_dvd (Nat.mul_pos (show 0 < d from Nat.card_pos) (Int.natAbs_pos.mpr ht))
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ← nsmul_eq_mul]
  rcases le_total 0 t with h | h
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg h]
    exact hd
  · rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonpos h, Int.cast_neg, smul_neg]
    exact neg_eq_zero.mpr hd

end UniformCount
