module

public import Gain55.Bounds
public import Gain55.Selection

@[expose] public section

/-! Weighted divisibility (14) and the transfer of prime-power caps to (26).
The transfer also works on any selected subset of the high integers. -/

open Finset
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {n : ℝ} {V : Finset ℕ} {G p k : ℕ}

/-- The weighted mass (14) in the normalization used by Section 7. -/
theorem weighted_divisibility (hn : 0 < n) (V : Finset ℕ) (Q : ℕ) :
    selMass n (weight n V) (mult Q V) =
      fracN n (mult Q V) - charge n V (mult Q V) := by
  rw [← weight_sum hn, selMass, div_eq_inv_mul]

/-- The distinct integer quotients of regular speeds. -/
def regularQuotients (V : Finset ℕ) (G : ℕ) : Finset ℕ :=
  (mult G V).image (fun v => v / G)

def highQuotients (n : ℝ) (V : Finset ℕ) (G : ℕ) : Finset ℕ :=
  (regularQuotients V G).filter (fun u => 4*n/3 < (u : ℝ))

def lowQuotients (n : ℝ) (V : Finset ℕ) (G : ℕ) : Finset ℕ :=
  (regularQuotients V G).filter (fun u => (u : ℝ) ≤ 4*n/3)

/-- The unreduced low-speed mass e_p for a prime divisor p. -/
def lowPrimeMass (n : ℝ) (V : Finset ℕ) (G p : ℕ) : ℝ :=
  selMass n (fun u => weight n V (G*u)) (mult p (lowQuotients n V G))

theorem regularQuotients_mem {u : ℕ} (hu : u ∈ regularQuotients V G) : G*u ∈ V := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
  obtain ⟨hv, hd⟩ := mem_filter.mp hv
  rw [Nat.mul_div_cancel' hd]
  exact hv

/-- Multiplication by G embeds the p-multiples among the regular quotients
into the original speeds divisible by the next power of p. -/
theorem quotient_mass_le (hn : 1 ≤ n) (hv : posSpeeds V) (hG : 0 < G)
    (hd : p^k ∣ G) {U : Finset ℕ} (hU : U ⊆ regularQuotients V G) :
    selMass n (fun u => weight n V (G*u)) (mult p U) ≤
      selMass n (weight n V) (mult (p^(k+1)) V) := by
  have hsub : (mult p U).image (fun u => G*u) ⊆ mult (p^(k+1)) V := by
    intro v hv'
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv'
    obtain ⟨hu, hp⟩ := mem_filter.mp hu
    rw [pow_succ]
    exact mem_filter.mpr ⟨regularQuotients_mem (hU hu), Nat.mul_dvd_mul hd hp⟩
  have h := sum_le_sum_of_subset_of_nonneg (f := weight n V) hsub
    (fun v hv' _ => (weight_range hn V (hv v (mem_filter.mp hv').1)).1)
  rw [sum_image (fun _ _ _ _ h' => Nat.eq_of_mul_eq_mul_left hG h')] at h
  exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (by linarith : 0 ≤ n))

/-- Second inequality of (26). The full e_p is affordable for every p,
so it may be dropped for p above the cutoff. The only cap input is (14)
bounded by a for the next power. -/
theorem weighted_cap_transfer (hn : 1 ≤ n) (hv : posSpeeds V) (hG : 0 < G)
    (hd : p^k ∣ G) {S : Finset ℕ} (hS : S ⊆ highQuotients n V G)
    {w : ℕ → ℝ} (hw : ∀ u ∈ S, w u ≤ weight n V (G*u)) {a : ℝ}
    (ha : fracN n (mult (p^(k+1)) V) - charge n V (mult (p^(k+1)) V) ≤ a)
    (cutoff : ℕ) :
    selMass n w (mult p S) + (if p ≤ cutoff then lowPrimeMass n V G p else 0) ≤ a := by
  have hn' : 0 < n := by linarith
  let L := lowQuotients n V G
  let W := fun u => weight n V (G*u)
  have hdis : Disjoint (mult p S) (mult p L) := by
    refine disjoint_left.mpr fun u hu hl => ?_
    exact (not_le.mpr (mem_filter.mp (hS (mem_filter.mp hu).1)).2)
      (mem_filter.mp (mem_filter.mp hl).1).2
  have hsub : S ∪ L ⊆ regularQuotients V G :=
    union_subset (hS.trans (filter_subset _ _)) (filter_subset _ _)
  have hu : mult p (S ∪ L) = mult p S ∪ mult p L := filter_union _ _ _
  have h := quotient_mass_le hn hv hG hd hsub
  rw [weighted_divisibility hn', hu] at h
  have hsum : selMass n W (mult p S) + lowPrimeMass n V G p ≤ a := by
    apply le_trans _ (h.trans ha)
    unfold selMass lowPrimeMass
    rw [selMass, sum_union hdis, mul_add]
  have hhi : selMass n w (mult p S) ≤ selMass n W (mult p S) :=
    mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => hw u (mem_filter.mp hu).1)
      (inv_pos.mpr hn').le
  have hlo : 0 ≤ lowPrimeMass n V G p := by
    apply mul_nonneg (inv_pos.mpr hn').le
    exact sum_nonneg fun u hu =>
      (weight_range hn V (hv _ (regularQuotients_mem
        (mem_filter.mp (mem_filter.mp hu).1).1))).1
  exact le_trans (add_le_add hhi (by split <;> first | exact le_rfl | exact hlo)) hsum

/-- The coarse cap from (10) already gives a strict form of (26), independently
of the sharper numerical bounds in Section 5. -/
theorem Almost.coarse_weighted_cap (H : Almost n V) (HG : Core n V G) (hp : p.Prime)
    {S : Finset ℕ} (hS : S ⊆ highQuotients n V G)
    {w : ℕ → ℝ} (hw : ∀ u ∈ S, w u ≤ weight n V (G*u)) (cutoff : ℕ) :
    selMass n w (mult p S) + (if p ≤ cutoff then lowPrimeMass n V G p else 0) <
      1/(p:ℝ) + 0.118 := by
  obtain ⟨k, hd, _, hq⟩ := H.first_power HG hp
  exact lt_of_le_of_lt (weighted_cap_transfer H.one H.pos HG.pos hd hS hw
    (sub_le_self _ (charge_nn _ _ _)) cutoff) hq

/-- The charge estimate (11) gives enough total high weight for the graph
argument. Scale down to any positive target m at most h − C₀. -/
theorem Almost.high_weights (H : Almost n V) (HG : Core n V G) {m : ℝ} (hm : 0 < m)
    (htarget : m ≤ fracN n (highQuotients n V G) -
      (0.110001 - J n V - 0.874 * fracN n (exc G V))) :
    ∃ w : ℕ → ℝ, selMass n w (highQuotients n V G) = m ∧
      ∀ u ∈ highQuotients n V G, w u ∈ Set.Icc (0 : ℝ) 1 ∧ w u ≤ weight n V (G*u) := by
  let U := highQuotients n V G
  let W := fun u => weight n V (G*u)
  let M := selMass n W U
  have hi : Set.InjOn (fun u => G*u) (↑U : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left HG.pos h
  have hV (u) (hu : u ∈ U) : G*u ∈ V := regularQuotients_mem (mem_filter.mp hu).1
  have hsub : U.image (fun u => G*u) ⊆ mult G V := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
    exact mem_filter.mpr ⟨hV u hu, dvd_mul_right G u⟩
  have hM : m ≤ M := by
    have he := weight_sum H.nz V (U.image (fun u => G*u))
    rw [sum_image hi, div_eq_inv_mul, fracN, card_image_of_injOn hi] at he
    unfold M selMass W
    rw [he]
    exact htarget.trans (sub_le_sub_left ((charge_mono n V hsub).trans HG.cost) _)
  have hp := hm.trans_le hM
  refine ⟨fun u => m/M * W u, ?_, ?_⟩
  · change n⁻¹ * (∑ u ∈ U, m/M * W u) = m
    rw [← mul_sum, mul_left_comm, show n⁻¹ * ∑ u ∈ U, W u = M from rfl,
      div_mul_cancel₀ m hp.ne']
  · intro u hu
    have hw := weight_range H.one V (H.pos _ (hV u hu))
    have hle : m/M * W u ≤ W u :=
      mul_le_of_le_one_left hw.1 ((div_le_one hp).mpr hM)
    exact ⟨⟨mul_nonneg (div_pos hm hp).le hw.1, hle.trans hw.2⟩, hle⟩

end LonelyRunner.Gain55
