module

public import EvenCubes.Repeated
public import EvenCubes.MidpointBudget
public import EvenCubes.MidpointSieve

/-! # Charging failed tests to holes

At a fixed occupied midpoint the four other positions required by a
test are distinct from all positions required by any other test.
Reflecting the charges can cause overlap only at multiples of six. -/

@[expose] public section
namespace EvenCubes.Midpoint
open Finset

variable {n x y z u v : ℕ} {A : Finset ℕ}

def fiber (n : ℕ) (A : Finset ℕ) (y : ℕ) :=
  (repeated n A).filter fun p => p.1+p.2 = y

/-- N times the quantity W in the midpoint estimate. -/
def weight (n : ℕ) (A : Finset ℕ) : ℕ :=
  #(other n \ A) + #((other n \ A).filter fun u => 6 ∣ u)

private def Slot (y x u : ℕ) : Prop :=
  u = x ∨ u = 2*x ∨ u = y-x ∨ u = y+x

private theorem mem_slot (hy : y ∈ candidates n A) (hx : x ∈ tests n y) (hu : Slot y x u) :
    0 < u ∧ u ∈ other n := by
  obtain ⟨_,ho,h3,hle⟩ := mem_filter.mp hy
  obtain ⟨hlt,hx,h3x,_⟩ := mem_filter.mp hx
  rw [mem_range] at hlt
  simp only [other,mem_filter,mem_range]
  unfold Slot at hu
  omega

private theorem slot_unique (hy : y ∈ candidates n A) (hx : x ∈ tests n y)
    (hz : z ∈ tests n y) (hu : Slot y x u) (hv : Slot y z u) : x = z := by
  obtain ⟨_,ho,h3,hle⟩ := mem_filter.mp hy
  obtain ⟨hlt,hx,h3x,_⟩ := mem_filter.mp hx
  obtain ⟨hlt',hz,h3z,_⟩ := mem_filter.mp hz
  rw [mem_range] at hlt hlt'
  unfold Slot at hu hv
  omega

private theorem slot_reflect (hn : 6 ∣ n) (hy : y ∈ candidates n A) (hx : x ∈ tests n y)
    (hz : z ∈ tests n y) (hu : Slot y x u) (hv : Slot y z v) (he : u+v = n) : 6 ∣ u := by
  obtain ⟨_,ho,h3,hle⟩ := mem_filter.mp hy
  obtain ⟨hlt,hx,h3x,_⟩ := mem_filter.mp hx
  obtain ⟨hlt',hz,h3z,_⟩ := mem_filter.mp hz
  rw [mem_range] at hlt hlt'
  unfold Slot at hu hv
  omega

private theorem success (hy : y ∈ candidates n A) (hx : x ∈ tests n y)
    (hh : ∀ u, Slot y x u → u ∈ A) : (y-x,x) ∈ fiber n A y := by
  obtain ⟨ha,_⟩ := mem_filter.mp hy
  obtain ⟨hlt,_,_,hc⟩ := mem_filter.mp hx
  rw [mem_range] at hlt
  have hxA := hh x (.inl rfl)
  have hzA := hh (y-x) (.inr (.inr (.inl rfl)))
  have hcop : Nat.Coprime (Nat.gcd (Nat.gcd (y-x) x) x) n := by
    by_contra h
    obtain ⟨p,hp,h',hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    obtain ⟨h',hpx⟩ := Nat.dvd_gcd_iff.mp h'
    have hpy := Nat.dvd_add ((Nat.dvd_gcd_iff.mp h').1) hpx
    rw [Nat.sub_add_cancel hlt.le] at hpy
    exact Nat.not_coprime_of_dvd_of_dvd hp.one_lt hpx (Nat.dvd_gcd hpn hpy) hc
  have h2 : x+x ∈ A := hh _ (.inr (.inl (two_mul x).symm))
  have hsum : y+x ∈ A := hh _ (.inr (.inr (.inr rfl)))
  simpa [fiber,repeated,cubes,hxA,hzA,ha,h2,hsum,Nat.sub_add_cancel hlt.le] using hcop

private theorem charged (hn : 6 ∣ n) (hA : Symmetric n A) (hy : y ∈ candidates n A)
    (F : Finset ℕ) (hf : ∀ u ∈ F, u ∉ A ∧ ∃ x ∈ tests n y, Slot y x u) :
    2 * #F ≤ weight n A := by
  let G := F.image (n - ·)
  have ho (u : ℕ) (hu : u ∈ F) : 0 < u ∧ u < n ∧ ¬(u % 2 = 1 ∧ ¬3 ∣ u) := by
    obtain ⟨_,x,hx,h⟩ := hf u hu
    obtain ⟨hp,h'⟩ := mem_slot hy hx h
    exact ⟨hp,by simpa [other] using h'⟩
  have hG : #G = #F := by
    apply card_image_of_injOn
    intro u hu v hv he
    have := (ho _ hu).2.1
    have := (ho _ hv).2.1
    change n-u = n-v at he
    omega
  have hf' : F ⊆ other n \ A := by
    intro u hu
    obtain ⟨ha,x,hx,h⟩ := hf _ hu
    exact mem_sdiff.mpr ⟨(mem_slot hy hx h).2,ha⟩
  have hg' : G ⊆ other n \ A := by
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    obtain ⟨hp,hlt,hh⟩ := ho _ hu
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),by omega⟩,?_⟩
    intro h
    apply (hf u hu).1
    simpa [Nat.sub_sub_self hlt.le] using (hA _ h).2.2
  have hi : F ∩ G ⊆ (other n \ A).filter fun u => 6 ∣ u := by
    intro u hu
    obtain ⟨hu,hg⟩ := mem_inter.mp hu
    obtain ⟨v,hv,he⟩ := mem_image.mp hg
    obtain ⟨_,x,hx,hux⟩ := hf u hu
    obtain ⟨_,z,hz,hvz⟩ := hf v hv
    have := (ho v hv).2.1
    exact mem_filter.mpr ⟨hf' hu,slot_reflect hn hy hx hz hux hvz (by omega)⟩
  have h := card_union_add_card_inter F G
  unfold weight
  have := card_le_card (union_subset hf' hg')
  have := card_le_card hi
  omega

/-- Failed tests cost at most half the weighted hole count. -/
theorem tests_upper (hn : 6 ∣ n) (hA : Symmetric n A) (hy : y ∈ candidates n A) :
    2 * #(tests n y) ≤ weight n A + 2 * #(fiber n A y) := by
  classical
  let good (x : ℕ) := (y-x,x) ∈ fiber n A y
  let F := (other n \ A).filter fun u => ∃ x ∈ tests n y, Slot y x u
  have hf := charged hn hA hy F
    (fun _ h => ⟨(mem_sdiff.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
  have hg : #((tests n y).filter good) ≤ #(fiber n A y) := by
    apply card_le_card_of_injOn (fun x => (y-x,x))
    · exact fun x hx => (mem_filter.mp hx).2
    · exact fun _ _ _ _ he => congrArg Prod.snd he
  have hb : #((tests n y).filter fun x => ¬good x) ≤ #F := by
    have hex : ∀ x ∈ (tests n y).filter (fun x => ¬good x), ∃ u ∈ F, Slot y x u := by
      intro x hx
      obtain ⟨hx,hbad⟩ := mem_filter.mp hx
      have h : ¬∀ u, Slot y x u → u ∈ A := fun h => hbad (success hy hx h)
      push Not at h
      obtain ⟨u,hu,ha⟩ := h
      exact ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_slot hy hx hu).2,ha⟩,x,hx,hu⟩,hu⟩
    choose! f hF hslot using hex
    apply card_le_card_of_injOn f hF
    intro x hx z hz he
    exact slot_unique hy (mem_filter.mp hx).1 (mem_filter.mp hz).1 (hslot x hx)
      (he.symm ▸ hslot z hz)
  have := card_filter_add_card_filter_not (s := tests n y) good
  omega

end EvenCubes.Midpoint
