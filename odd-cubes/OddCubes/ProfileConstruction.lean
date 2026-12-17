module

public import OddCubes.StageProfile

/-! # Profiles from cleaned links

At a marking we can use its unmarked set for all earlier representatives:
it still has density above one third, and the short-prefix condition only
gets weaker. All errors are controlled by one bound depending on L.
-/

@[expose] public section
namespace OddCubes.Counts
open Finset
variable {M n x g L : ℕ} [NeZero M] [NeZero g] {A : Finset ℕ} {κ η : ℝ}
  {E : Finset (ZMod M)}

theorem eligible_cast (hx : (x : ZMod M) ∈ eligibleClasses M) : Eligible.eligible M x := by
  have hd {p : ℕ} (hp : p ∣ M) : p ∣ (x : ZMod M).val ↔ p ∣ x := by
    rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_zero_iff, ZMod.natCast_val,
      ZMod.cast_natCast hp]
  have he (s : Finset ℕ) (hs : ∀ p ∈ s, p ∣ M) :
      Eligible.hits s (x : ZMod M).val = Eligible.hits s x := filter_congr fun _ hp => hd (hs _ hp)
  obtain ⟨hb,hp,h⟩ := mem_eligibleClasses.mp hx
  refine ⟨fun p h => fun hv => hb p h ((hd (Eligible.small_spec h).2.1).mpr hv),
    fun p h hv => hp p h ((hd (mem_filter.mp h).2.2).mpr hv),?_⟩
  rw [he _ (fun _ h => (mem_filter.mp h).2),he _ (fun _ h => (Eligible.large_spec h).2.1)] at h
  exact h

theorem neg_prior {G : Finset ℕ} {u : ZMod M}
    (hu : u ∈ (marked (eligibleClasses M) G).filter (fun y => time G y < x)) :
    -u ∈ (marked (eligibleClasses M) G).filter (fun y => time G y < x) := by
  obtain ⟨hm,hl⟩ := mem_filter.mp hu
  obtain ⟨ht,hr⟩ := time_mem hm
  have he : (time G u : ZMod M) = -u ∨ -(time G u : ZMod M) = -u := by
    rcases hr with h | h
    · exact Or.inr (congrArg Neg.neg h)
    · exact Or.inl ((neg_neg _).symm.trans (congrArg Neg.neg h))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨neg_mem_eligibleClasses.mpr (mem_filter.mp hm).1,
    _,ht,he⟩,lt_of_le_of_lt (time_le ht he) hl⟩

structure Ready (M n L : ℕ) (A : Finset ℕ) (η κ : ℝ) : Prop where
  eq : M = modulus n L
  odd : Odd n
  dense : (2/3 + 100*κ)*n ≤ #A
  large : 1 ≤ κ * L
  budget : ∀ x, 2*x ≤ n → ∀ k ≤ M * (L+1), Budget k M n x A η κ
  clean : ∀ x ∈ good n A η, CleanLink n M x A κ

theorem Ready.build (a : Ready M n L A η κ) (s : Stage n x A κ η E)
    (hx : x ∈ good n A η) (hel : (x : ZMod M) ∈ eligibleClasses M) (hg : g = x.gcd M) :
    ∃ Z ⊆ link (n-x) A, (#(link (n-x) A \ Z) : ℝ) ≤ κ * n ∧
      let S := Z.image (Nat.cast : ℕ → ZMod g)
      let f := linkProfile (H n x A κ (base E)) (C n x (link (n-x) A \ Z)) κ
      Profile S f ∧ (1/3 + 4*κ)*g < ∑ i, f i ∧ 2 * #S ≤ g := by
  obtain ⟨Z,hz,hs,hd,ht⟩ := a.clean x hx
  rw [← hg] at ht
  have hgm : g ∣ M := hg ▸ Nat.gcd_dvd_right _ _
  have hgx : g ∣ x := hg ▸ Nat.gcd_dvd_left _ _
  have hle := Nat.le_of_dvd (NeZero.pos M) hgm
  have hb := a.budget x s.half g (hle.trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hp := s.profile hgm hgx hb (fun q hq hqd => by
    have hL : q ≤ L := by
      exact_mod_cast (le_of_mul_le_mul_left (hq.trans a.large) s.pos)
    have he := eligible_cast hel
    have hg' := hg
    rw [a.eq] at he hg'
    rw [hg'] at hqd
    have hv := eligible_gcd_mul a.odd s.lt he hqd hL
    rw [← hg'] at hv
    exact ⟨hv.1,a.eq.symm ▸ hv.2,a.budget x s.half _ (Nat.mul_le_mul hle (by omega))⟩)
    hz hs ht
  have hm := s.mean (g := g) hd a.dense
  have ho := Odd.of_dvd_nat a.odd s.dvd
  have hv : g ∣ (x : ZMod M).val := by
    rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_val,ZMod.cast_natCast hgm,
      ZMod.natCast_eq_zero_iff]
    exact hgx
  have hmean := lt_of_le_of_lt (show (g : ℝ)/3 ≤ (1/3+4*κ)*g by
    linarith [mul_nonneg s.pos.le (Nat.cast_nonneg g)]) hm
  exact ⟨Z,hz,hd,hp,hm,hp.support_bound (Odd.of_dvd_nat ho hgm) hmean
    (eligible_row_bound ho hel hgm hv).2⟩


theorem marked_eligible {G : Finset ℕ} {r : ZMod M} (hr : r ∈ marked (eligibleClasses M) G) :
    (time G r : ZMod M) ∈ eligibleClasses M := by
  have h := (mem_filter.mp hr).1
  rcases (time_mem hr).2 with he|he
  · rwa [he]
  rw [← he] at h
  exact neg_mem_eligibleClasses.mp h

theorem Ready.step (a : Ready M n L A η κ) (hA : Symmetric n A) (hk : 0 < κ)
    {r : ZMod M} (hr : r ∈ marked (eligibleClasses M) (good n A η))
    (hu : M < 3 * #(eligibleClasses M \ (marked (eligibleClasses M) (good n A η)).filter
      (fun y => time (good n A η) y < time (good n A η) r))) :
    HasProfile (marked (eligibleClasses M) (good n A η)) (time (good n A η)) r (4 * κ) := by
  let G := good n A η
  let x := time G r
  let g := x.gcd M
  let : NeZero g := ⟨(Nat.gcd_pos_of_pos_right x (NeZero.pos M)).ne'⟩
  let E := eligibleClasses M \ (marked (eligibleClasses M) G).filter (fun y => time G y < x)
  have hM : M ∣ n := a.eq.symm ▸ modulus_dvd n L
  have make (y : ℕ) (hy : y ∈ G) (hl : y ≤ x) : Stage n y A κ η E := by
    obtain ⟨ha,hh,_⟩ := mem_filter.mp hy
    exact ⟨hA,hh,(hA _ ha).2.1,hk,hM,fun _ h => neg_mem_unmarked (fun _ => neg_prior) h,hu,
      fun _ hv => before_marking_bad η (eligibleClasses M)
        (mem_filter.mp (time_mem hr).1).2.1 (hv.trans_le hl)⟩
  have s := make x (time_mem hr).1 le_rfl
  obtain ⟨Z,hz,hd,hp,hm,_⟩ := a.build s (time_mem hr).1 (marked_eligible hr) (g := g) rfl
  have hgm : g ∣ M := Nat.gcd_dvd_right ..
  have hgr : g ∣ r.val := by
    rw [← ZMod.natCast_eq_zero_iff,ZMod.natCast_val]
    have h0 := (ZMod.natCast_eq_zero_iff x g).mpr (Nat.gcd_dvd_left x M)
    rcases (time_mem hr).2 with h|h
    · rw [← h,ZMod.cast_natCast hgm]
      exact h0
    rw [← h,ZMod.cast_neg hgm,ZMod.cast_natCast hgm,neg_eq_zero]
    exact h0
  refine ⟨g,inferInstance,hgm,hgr,_,_,hp,hm,?_⟩
  intro u hu hy hunit
  let y := time G u
  let d := y.gcd M
  let : NeZero d := ⟨(Nat.gcd_pos_of_pos_right y (NeZero.pos M)).ne'⟩
  have hdy : d ∣ y := Nat.gcd_dvd_left ..
  have hdm : d ∣ M := Nat.gcd_dvd_right ..
  have sy := make y (time_mem hu).1 hy
  obtain ⟨W,_,hw,_,_,hs⟩ := a.build sy (time_mem hu).1 (marked_eligible hu) (g := d) rfl
  have he : (u.cast : ZMod g) = y ∨ (u.cast : ZMod g) = -(y : ZMod g) := by
    rcases (time_mem hu).2 with h|h
    · exact .inl ((congrArg (fun v : ZMod M => (v.cast : ZMod g)) h.symm).trans
        (ZMod.cast_natCast hgm _))
    exact .inr ((congrArg (fun v : ZMod M => (v.cast : ZMod g)) h.symm).trans
      ((ZMod.cast_neg hgm _).trans (congrArg Neg.neg (ZMod.cast_natCast hgm _))))
  have hyu : IsUnit (y : ZMod g) := by
    rcases he with h|h <;> rw [h] at hunit
    · exact hunit
    · simpa using hunit
  have hdiv := ((ZMod.isUnit_iff_coprime _ _).mp hyu).symm.of_dvd_right hdy
  have hb := a.budget x s.half (g*d)
    ((Nat.le_of_dvd (NeZero.pos M) (hdiv.mul_dvd_of_dvd_of_dvd hgm hdm)).trans
      (Nat.le_mul_of_pos_right _ (by omega)))
  have h := s.earlier hgm hdm hdy hy hyu hb hs hw (link (n-x) A \ Z)
  rcases he with he|he
  · rwa [he]
  rw [he]
  exact shifts_neg h

end OddCubes.Counts

namespace OddCubes
open Counts Finset

/-- Choose one budget for every link and every refinement at fixed cutoff L. -/
theorem profileConstruction : ProfileConstruction := by
  intro ε hε
  let κ := ε/100
  have hk : 0 < κ := by unfold κ; positivity
  obtain ⟨L₀,hL₀⟩ := exists_nat_gt (1/κ)
  refine ⟨L₀,fun L hL => ?_⟩
  have hl : 1 ≤ κ * L := by
    rw [mul_comm]
    exact (div_le_iff₀ hk).mp (hL₀.le.trans (Nat.cast_le.mpr hL))
  let F := L.factorial ^ 5
  let K := F * (L+1)
  have hk0 : 0 < (K : ℝ) := by unfold K F; positivity
  let ρ := κ / (8 * K)
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt ((2 + (F : ℝ))/ρ)
  refine ⟨ρ,hr,N,?_⟩
  intro n hn ho A ha hd η _ hb hc
  let M := modulus n L
  let : NeZero M := ⟨(modulus_pos n L).ne'⟩
  have hM : M ≤ F := modulus_le n L
  have a : Ready M n L A η κ := by
    refine ⟨rfl,ho,by rwa [show 100 * κ = ε by unfold κ; ring],hl,?_,hc⟩
    intro x hx k hkl
    have hx' : 2 * (x : ℝ) ≤ n := by exact_mod_cast hx
    have hm : (M : ℝ) ≤ F := Nat.cast_le.mpr hM
    have ht := (div_le_iff₀ hr).mp (hN.le.trans (Nat.cast_le.mpr hn))
    have hj : (k : ℝ) ≤ K := Nat.cast_le.mpr (hkl.trans (Nat.mul_le_mul_right _ hM))
    have he : (K : ℝ) * (2 * ρ * n) * 2 = κ * n / 2 := by
      unfold ρ
      field_simp
      ring
    unfold Budget
    calc
      _ ≤ (K : ℝ) * (2 * ρ * n) * 2 := by
        gcongr
        linarith
      _ ≤ _ := by rw [he]; linarith [mul_le_mul_of_nonneg_left hx' hk.le]
  exact fun _ hr hu => a.step ha hk hr hu

end OddCubes
