module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Invariant factors of subgroups of prime-power cubes. A coordinate of
maximal image order splits off because its order kills the whole subgroup.
This avoids a choice of coordinates in a general classification theorem. -/

public section
namespace UniformCount
variable {U : Type} [AddCommGroup U] [Finite U] {n d p k : ℕ}

private theorem split_coordinate (f : U →+ ZMod n)
    (hk : ∀ x : U, Nat.card f.range • x = 0) :
    Nonempty (f.ker × ZMod (Nat.card f.range) ≃+ U) := by
  let : Finite f.range := Finite.of_surjective _ f.rangeRestrict_surjective
  let c := Nat.card f.range
  let : NeZero c := ⟨Nat.card_pos.ne'⟩
  let e : ZMod c ≃+ f.range := zmodAddCyclicAddEquiv inferInstance
  obtain ⟨x, hx⟩ := f.rangeRestrict_surjective (e 1)
  let s : ZMod c →+ U := ZMod.lift c ⟨zmultiplesHom U x, by
    change (c : ℤ) • x = 0
    rw [natCast_zsmul]
    exact hk x⟩
  have hs (z : ZMod c) : f.rangeRestrict (s z) = e z := by
    obtain ⟨j, rfl⟩ : ∃ j : ℤ, (j : ZMod c) = z := ⟨z.val, by simp⟩
    unfold s
    rw [ZMod.lift_coe]
    change f.rangeRestrict (j • x) = _
    rw [map_zsmul, hx, ← map_zsmul, zsmul_eq_mul, mul_one]
  let F := (f.ker.subtype.comp (AddMonoidHom.fst f.ker (ZMod c))) +
    (s.comp (AddMonoidHom.snd f.ker (ZMod c)))
  have hF (u : f.ker) (z : ZMod c) : f.rangeRestrict (F (u,z)) = e z := by
    have hu : f.rangeRestrict u = 0 := Subtype.ext u.property
    change f.rangeRestrict (↑u + s z) = _
    rw [map_add, hu, zero_add, hs]
  refine ⟨AddEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · rintro ⟨u,z⟩ ⟨v,w⟩ h
    have hh := congrArg f.rangeRestrict h
    rw [hF, hF] at hh
    obtain rfl := e.injective hh
    change (↑u : U) + s z = ↑v + s z at h
    exact Prod.ext (Subtype.ext (add_right_cancel h)) rfl
  · intro y
    let z := e.symm (f.rangeRestrict y)
    have h : y - s z ∈ f.ker := by
      rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
      exact congrArg Subtype.val ((hs z).trans (e.apply_symm_apply _)).symm
    exact ⟨(⟨_, h⟩, z), sub_add_cancel _ _⟩

omit [Finite U] in
private theorem image_dvd (f : U →+ ZMod n) (hk : ∀ x : U, d • x = 0) :
    Nat.card f.range ∣ d := by
  let e : ZMod (Nat.card f.range) ≃+ f.range := zmodAddCyclicAddEquiv inferInstance
  obtain ⟨x, hx⟩ := f.rangeRestrict_surjective (e 1)
  rw [← ZMod.natCast_eq_zero_iff]
  apply e.injective
  rw [← mul_one (d : ZMod (Nat.card f.range)), ← nsmul_eq_mul, map_nsmul, ← hx,
    ← map_nsmul, hk, map_zero, map_zero]

omit [Finite U] in
private theorem compare_images (hp : p.Prime) (hn : n = p^k)
    (f g : U →+ ZMod n) (h : Nat.card f.range ≤ Nat.card g.range) :
    ∀ x, Nat.card g.range • f x = 0 := by
  let : NeZero n := ⟨by rw [hn]; exact pow_ne_zero _ hp.ne_zero⟩
  have div (u : U →+ ZMod n) : Nat.card u.range ∣ p^k := by
    exact u.range.card_addSubgroup_dvd_card.trans (dvd_of_eq ((Nat.card_zmod n).trans hn))
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow hp).mp (div f)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (div g)
  rw [hi, hj] at h
  have hfg : Nat.card f.range ∣ Nat.card g.range := by
    rw [hi, hj]
    exact pow_dvd_pow _ ((pow_le_pow_iff_right₀ hp.one_lt).mp h)
  intro x
  have hz := addOrderOf_dvd_iff_nsmul_eq_zero.mp
    ((addOrderOf_dvd_natCard (f.rangeRestrict x)).trans hfg)
  exact congrArg Subtype.val hz

private theorem pair_factors (hp : p.Prime) (hn : n = p^k)
    (hk : ∀ x : U, d • x = 0) (f g : U →+ ZMod n)
    (h : ∀ x, f x = 0 → g x = 0 → x = 0) :
    ∃ a b : ℕ, a ∣ b ∧ b ∣ d ∧ Nonempty (ZMod a × ZMod b ≃+ U) := by
  suffices step : ∀ f g : U →+ ZMod n, (∀ x, f x = 0 → g x = 0 → x = 0) →
      Nat.card g.range ≤ Nat.card f.range →
      ∃ a b : ℕ, a ∣ b ∧ b ∣ d ∧ Nonempty (ZMod a × ZMod b ≃+ U) by
    rcases le_total (Nat.card g.range) (Nat.card f.range) with he | he
    · exact step f g h he
    exact step g f (fun x hy hx => h x hx hy) he
  intro f g h hle
  have kill (x : U) : Nat.card f.range • x = 0 :=
    h _ (by rw [map_nsmul, compare_images hp hn f f le_rfl])
      (by rw [map_nsmul, compare_images hp hn g f hle])
  obtain ⟨e⟩ := split_coordinate f kill
  let r := g.comp f.ker.subtype
  have hr : Function.Injective r := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply Subtype.ext
    exact h _ (x-y).property (by change g ((x : U) - y) = 0; rw [map_sub]; exact sub_eq_zero.mpr hxy)
  let j := AddEquiv.ofBijective r.rangeRestrict
    ⟨fun _ _ he => hr (congrArg Subtype.val he), r.rangeRestrict_surjective⟩
  let t : ZMod (Nat.card r.range) ≃+ f.ker :=
    (zmodAddCyclicAddEquiv (G := r.range) inferInstance).trans j.symm
  exact ⟨_, _, image_dvd r (fun x => Subtype.ext (kill x)), image_dvd f hk,
    ⟨(t.prodCongr (AddEquiv.refl _)).trans e⟩⟩

theorem cube_factors (hp : p.Prime) (hn : n = p^k)
    (U : AddSubgroup (ZMod n × ZMod n × ZMod n)) :
    ∃ a b c : ℕ, 0 < a ∧ a ∣ b ∧ b ∣ c ∧ c ∣ n ∧
      Nonempty (ZMod a × ZMod b × ZMod c ≃+ U) := by
  let : NeZero n := ⟨by rw [hn]; exact pow_ne_zero _ hp.ne_zero⟩
  have kill (x : U) : n • x = 0 := by
    apply Subtype.ext
    change n • (x : ZMod n × ZMod n × ZMod n) = 0
    ext <;> simp [nsmul_eq_mul]
  have step (f g h : U →+ ZMod n) (hsep : ∀ x, f x = 0 → g x = 0 → h x = 0 → x = 0)
      (hg : Nat.card g.range ≤ Nat.card f.range) (hh : Nat.card h.range ≤ Nat.card f.range) :
      ∃ a b c : ℕ, 0 < a ∧ a ∣ b ∧ b ∣ c ∧ c ∣ n ∧
        Nonempty (ZMod a × ZMod b × ZMod c ≃+ U) := by
    have hk (x : U) : Nat.card f.range • x = 0 :=
      hsep _ (by rw [map_nsmul, compare_images hp hn f f le_rfl])
        (by rw [map_nsmul, compare_images hp hn g f hg])
        (by rw [map_nsmul, compare_images hp hn h f hh])
    obtain ⟨e⟩ := split_coordinate f hk
    obtain ⟨a, b, hab, hbc, ⟨t⟩⟩ := pair_factors hp hn
      (fun x : f.ker => show Nat.card f.range • x = 0 from Subtype.ext (hk x))
      (g.comp f.ker.subtype) (h.comp f.ker.subtype)
      (fun x hy hz => Subtype.ext (hsep x x.property hy hz))
    exact ⟨a, b, _, Nat.pos_of_dvd_of_pos (dvd_trans hab hbc) Nat.card_pos,
      hab, hbc, image_dvd f kill,
      ⟨(AddEquiv.prodAssoc ..).symm.trans ((t.prodCongr (AddEquiv.refl _)).trans e)⟩⟩
  let f := (AddMonoidHom.fst _ _).comp U.subtype
  let r := (AddMonoidHom.snd _ _).comp U.subtype
  let g := (AddMonoidHom.fst _ _).comp r
  let h := (AddMonoidHom.snd _ _).comp r
  have sep (x) (hx : f x = 0) (hy : g x = 0) (hz : h x = 0) : x = 0 :=
    Subtype.ext (Prod.ext hx (Prod.ext hy hz))
  rcases le_total (Nat.card g.range) (Nat.card f.range) with hgf | hfg
  · rcases le_total (Nat.card h.range) (Nat.card f.range) with hhf | hfh
    · exact step f g h sep hgf hhf
    exact step h f g (fun x z u v => sep x u v z) hfh (hgf.trans hfh)
  rcases le_total (Nat.card h.range) (Nat.card g.range) with hhg | hgh
  · exact step g f h (fun x v u z => sep x u v z) hfg hhg
  exact step h f g (fun x z u v => sep x u v z) (hfg.trans hgh) hgh

end UniformCount
