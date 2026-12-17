module

public import CoprimeThirds.NearKneserMixed

/-! # Identifying the high-density lifts

A deficit of at most one tenth of a subcell forces every occupied
subcell of the trimmed set to be high. The trimming cost excludes
any further high subcell. -/

@[expose] public section
namespace CoprimeThirds.Rank.Nine
open Finset

variable {n m k : ℕ} [NeZero n] [NeZero m] {A X : Finset (ZMod n)} {i : ZMod m}
  {ε : ℝ} {u : ZMod (3*m)}

omit [NeZero n] [NeZero m] in
private lemma project (hd : 3*m ∣ n) (hm : m ∣ n) (x : ZMod n) :
    ZMod.castHom (dvd_mul_left m 3) (ZMod m) (ZMod.castHom hd (ZMod (3*m)) x) =
      ZMod.castHom hm (ZMod m) x := by
  rw [← RingHom.comp_apply,ZMod.castHom_comp]

private lemma occupied (hd : 3*m ∣ n) (hm : m ∣ n) (hx : X ⊆ fiber A hm i)
    (hc : #(labels hd X) = k) (hs : 10*(k*(n/(3*m))) ≤ 10*#X + n/(3*m))
    (hu : u ∈ labels hd X) : u ∈ high A hd := by
  let f := ZMod.castHom hd (ZMod (3*m))
  let U := X.filter fun x => f x ≠ u
  have hsub : labels hd U ⊆ (labels hd X).erase u := by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2,mem_image_of_mem _ (mem_filter.mp hx).1⟩
  have hsize : #(labels hd U) + 1 ≤ k := by
    have h := card_le_card hsub
    rw [card_erase_of_mem hu] at h
    have := card_pos.mpr (show (labels hd X).Nonempty from ⟨u,hu⟩)
    omega
  have hle := Nat.mul_le_mul_right (n/m) hsize
  rw [add_mul,one_mul] at hle
  have he : n/m = 3*(n/(3*m)) := (scale hd hm).symm
  rw [he] at hle
  have hcap := labels_cap hd U
  rw [he] at hcap
  have hcount := card_filter_add_card_filter_not (s := X) (fun x => f x = u)
  have hv : #(X.filter fun x => f x = u) ≤ #(fiber A hd u) := by
    apply card_le_card
    intro x h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(mem_filter.mp (hx h)).1,h'⟩
  change _ + #U = #X at hcount
  rw [mul_left_comm _ 3, mul_left_comm k 3] at hle
  rw [mul_left_comm _ 3] at hcap
  have hfin : 9*(n/(3*m)) ≤ 10*#(fiber A hd u) := by omega
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [density,le_div_iff₀ (divisor_pos hd)]
  have : 9*(↑(n/(3*m) : ℕ) : ℝ) ≤ 10*(#(fiber A hd u) : ℝ) := by exact_mod_cast hfin
  linarith only [this]

private lemma occupied_of_high (hd : 3*m ∣ n) (hm : m ∣ n) (hsmall : ε ≤ 1/1000)
    (hx : X ⊆ fiber A hm i)
    (hcost : (#(fiber A hm i) : ℝ) ≤ #X + ε * (↑(n/m : ℕ) : ℝ))
    (hu : u ∈ high A hd) (hi : ZMod.castHom (dvd_mul_left m 3) (ZMod m) u = i) :
    u ∈ labels hd X := by
  by_contra hn
  have hsub : fiber A hd u ⊆ fiber A hm i \ X := by
    intro x h
    obtain ⟨ha,hx⟩ := mem_filter.mp h
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨ha,?_⟩,fun h' => hn (mem_image.mpr ⟨x,h',hx⟩)⟩
    rw [← project hd hm x,hx,hi]
  have hle : #(fiber A hd u) + #X ≤ #(fiber A hm i) :=
    (Nat.add_le_add_right (card_le_card hsub) _).trans_eq (card_sdiff_add_card_eq_card hx)
  have hle' : (#(fiber A hd u) : ℝ) + #X ≤ #(fiber A hm i) := by exact_mod_cast hle
  have h₁ := (mem_filter.mp hu).2
  have hpos := divisor_pos hd
  rw [density,le_div_iff₀ hpos] at h₁
  have he : (↑(n/m : ℕ) : ℝ) = 3*(↑(n/(3*m) : ℕ) : ℝ) := by exact_mod_cast (scale hd hm).symm
  have hε := mul_le_mul_of_nonneg_right hsmall (divisor_pos hm).le
  linarith only [hle',h₁,hpos,hcost,he,hε]

noncomputable def omitted (A : Finset (ZMod n)) (hd : 3*m ∣ n) :=
  A.filter fun x => ZMod.castHom hd (ZMod (3*m)) x ∉ high A hd

lemma GoodLift.count (hd : 3*m ∣ n) (hm : m ∣ n) (hsmall : ε ≤ 1/1000)
    (h : GoodLift A hd hm ε i k) :
    #(fiber (high A hd) (dvd_mul_left m 3) i) = k ∧
      (#(fiber (omitted A hd) hm i) : ℝ) ≤ ε*(↑(n/m : ℕ) : ℝ) := by
  obtain ⟨X,hx,hcost,hc,hs⟩ := h
  have hhi := fun (u : ZMod (3*m)) (hu : u ∈ labels hd X) => occupied hd hm hx hc hs hu
  constructor
  · suffices fiber (high A hd) (dvd_mul_left m 3) i = labels hd X by rw [this,hc]
    ext u
    rw [fiber,mem_filter]
    refine ⟨fun h => occupied_of_high hd hm hsmall hx hcost h.1 h.2,fun hu => ⟨hhi _ hu,?_⟩⟩
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hu
    rw [project hd hm]
    exact (mem_filter.mp (hx hx')).2
  have hsub : fiber (omitted A hd) hm i ⊆ fiber A hm i \ X := by
    intro x h
    obtain ⟨h,hi⟩ := mem_filter.mp h
    obtain ⟨h,h'⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨h,hi⟩,fun hx' => h' (hhi _ (mem_image_of_mem _ hx'))⟩
  have hle : (#(fiber (omitted A hd) hm i) : ℝ) + #X ≤ #(fiber A hm i) := by
    exact_mod_cast (Nat.add_le_add_right (card_le_card hsub) _).trans_eq
      (card_sdiff_add_card_eq_card hx)
  linarith only [hle,hcost]

end CoprimeThirds.Rank.Nine
