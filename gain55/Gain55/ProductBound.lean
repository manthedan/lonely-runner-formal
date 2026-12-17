module

public import Gain55.LocalCost
public import Gain55.Discount
public import Gain55.EulerProduct

@[expose] public section

/-! Summing the ordered pairs in (31), charging their costs to vertices as in (32),
and choosing the large-prime tilts in (33) to obtain (34). -/
open Finset
noncomputable section
namespace LonelyRunner.Gain55.EulerProduct
open DoubleGap DoubleGap.CommonShift

variable {E : EulerParams} {a θ e w : ℕ → ℝ} {N : ℝ} {S P Q : Finset ℕ} {p : ℕ}
  {f : ℕ → ℕ → ℝ}

def primeEdge (E : EulerParams) (N : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  selEdge N w (fun u v => min (endpoint E N p u) (endpoint E N p v)) (mult p S)

/-- Outside the multiples the price vanishes, so only pairs of multiples contribute. -/
private theorem primeEdge_eq (hE : E.Valid a) (hp : p.Prime) :
    primeEdge E N w S p =
      selEdge N w (fun u v => min (endpoint E N p u) (endpoint E N p v)) S := by
  have h0 (k : ℕ) (hk : ¬ p ∣ k) : endpoint E N p k = 0 := by
    simp [endpoint, Nat.factorization_eq_zero_of_not_dvd hk, EulerParams.price,
      EulerParams.small, EulerParams.large]
  have hn (k : ℕ) : 0 ≤ endpoint E N p k := price_nonneg hE hp _ _
  unfold primeEdge selEdge mult
  congr 1
  rw [sum_filter]
  refine sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with hv
    · rfl
    · simp only [h0 v hv, min_eq_right (hn u), mul_zero]
  · simp [h0 u hu, min_eq_left (hn _)]

/-- Combine the selected height cost (30) with (31). -/
theorem summed_edges (hE : E.Valid a) (hN : 0 < N) (hf : EdgeBounds N f S)
    (hS : ∀ u ∈ S, 0 < u) (hw : ∀ u ∈ S, 0 ≤ w u)
    (hP : ∀ p ∈ P, p.Prime) (hd : ∀ u ∈ S, ∀ p, p.Prime → p ∣ u → p ∈ P)
    (hc : E.d0/N * ∑ u ∈ S, w u * E.L (u/N) ≤
      E.gam/N^2 * ∑ u ∈ S, ∑ v ∈ S, w u * w v * f u v * max (E.L (u/N)) (E.L (v/N))) :
    E.T * selEdge N w f S + E.d0 * selPenalty N w (fun u => E.L (u/N)) S ≤
      ∑ p ∈ P, primeEdge E N w S p := by
  rw [sum_congr rfl fun p hp => primeEdge_eq (N := N) (w := w) (S := S) hE (hP p hp)]
  have h := sum_le_sum (s := S) fun u hu => sum_le_sum (s := S) fun v hv =>
    mul_le_mul_of_nonneg_left (edge_price hE hN hf hS hP hd hu hv)
      (mul_nonneg (hw u hu) (hw v hv))
  simp only [mul_sum, ← mul_assoc, mul_add, sum_add_distrib, ← sum_mul] at h
  simp only [show ∀ b c : ℝ, b * E.gam * c = b * c * E.gam from fun b c => by ring, ← sum_mul] at h
  unfold selEdge selPenalty
  rw [← mul_sum, sum_comm (s := P)]
  simp_rw [sum_comm (s := P) (t := S)]
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (N^2)⁻¹ by positivity)
  rw [div_eq_mul_inv, div_eq_mul_inv E.gam] at hc
  linarith only [hc, h']

/-- The exponent at p, averaged over all vertices. -/
def localMass (E : EulerParams) (N : ℝ) (w θ a : ℕ → ℝ) (S : Finset ℕ) (p : ℕ) : ℝ :=
  selPenalty N w (fun u => E.expo θ a p (u.factorization p) (u/N)) S

private theorem localMass_eq (hS : ∀ u ∈ S, 0 < u) (hp : p.Prime) :
    localMass E N w θ a S p =
      selMass N (fun u => w u * (θ p + a p * (endpoint E N p u -
        (if p ≤ E.Ps then E.low1 p else E.full p 1)))) (mult p S) := by
  unfold localMass selPenalty selMass mult
  rw [sum_filter]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  by_cases h : p ∣ u
  · dsimp only
    rw [ite_eq_left h, EulerParams.expo, ite_eq_right (hp.factorization_pos_of_dvd (hS u hu).ne' h).ne']
    unfold endpoint EulerParams.price
    split <;> rfl
  · simp [h, EulerParams.expo, Nat.factorization_eq_zero_of_not_dvd h]

/-- Above the first increment, use the first endpoint and the cap on multiples of p. -/
theorem large_edge (hE : E.Valid a) (hN : 0 < N) (hS : ∀ u ∈ S, 0 < u)
    (hw : ∀ u ∈ S, 0 ≤ w u) (hp : p.Prime) (hl : E.Ps < p)
    (hcap : selMass N w (mult p S) ≤ a p) :
    primeEdge E N w S p ≤ localMass E N w θ a S p +
      (E.full p 1 * selMass N w (mult p S)^2 - selMass N w (mult p S)*θ p) := by
  let U := mult p S
  let C := endpoint E N p
  let A := E.full p 1
  let q := selMass N w U
  let r := selMass N (fun u => w u * (C u - A)) U
  have hw' (u : ℕ) (hu : u ∈ U) := hw u (mem_filter.mp hu).1
  have hr : 0 ≤ r := by
    refine mul_nonneg (inv_pos.mpr hN).le (sum_nonneg fun u hu =>
      mul_nonneg (hw' u hu) (sub_nonneg.mpr ?_))
    obtain ⟨hu, hd⟩ := mem_filter.mp hu
    unfold C A endpoint EulerParams.price
    rw [ite_eq_right hl.not_ge, ← large_one]
    exact large_mono hE p (hp.factorization_pos_of_dvd (hS u hu).ne' hd)
  have splitC : selMass N (fun u => w u * C u) U = r + q*A := by
    simp only [r, q, selMass, mul_sub, sum_sub_distrib, ← sum_mul]
    ring
  have splitH : localMass E N w θ a S p = q*θ p + a p*r := by
    rw [localMass_eq hS hp, ite_eq_right hl.not_ge]
    unfold r q C U A selMass
    simp only [mul_add, sum_add_distrib, ← sum_mul,
      show ∀ u, w u * (a p * (endpoint E N p u - E.full p 1)) =
        a p * (w u * (endpoint E N p u - E.full p 1)) from fun u => by ring, ← mul_sum]
    ring
  refine (small_prime_edge C N hw').trans ?_
  rw [splitC, splitH]
  change q * (r + q*A) ≤ q*θ p + a p*r + (A*q^2 - q*θ p)
  change q ≤ a p at hcap
  linarith [mul_le_mul_of_nonneg_right hcap hr]

private theorem small_edges (hE : E.Valid a) (hN : 0 < N) (hS : ∀ u ∈ S, 0 < u)
    (hw : ∀ u ∈ S, 0 ≤ w u) (he : ∀ p ∈ E.smallPrimes, 0 ≤ e p)
    (hcap : ∀ p ∈ E.smallPrimes, selMass N w (mult p S) + e p ≤ a p) :
    (∑ p ∈ E.smallPrimes, primeEdge E N w S p) +
      E.T * selPenalty N w (selectionDiscount N E.x0 E.ell E.reserve E.smallPrimes e) S ≤
    (∑ p ∈ E.smallPrimes, localMass E N w θ a S p) +
      ∑ p ∈ E.smallPrimes, E.residual (θ p) (a p) p := by
  refine (small_prime_total (C := endpoint E N) (A := E.low1) (θ := θ)
    hN hE.T_pos.le hw he (fun p _ => half_le_low1 E p) ?_ hcap E.x0 E.ell E.reserve).trans ?_
  · intro p hp u hu
    obtain ⟨hu, hd⟩ := mem_filter.mp hu
    have h := (mem_smallPrimes.mp hp).1
    exact (low1_le_low p _).trans (low_le_price hE h
      (h.factorization_pos_of_dvd (hS u hu).ne' hd) _)
  · rw [← sum_add_distrib]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp, hl⟩ := mem_smallPrimes.mp hp
    rw [localMass_eq hS hp, ite_eq_left hl]
    exact le_rfl

/-- Move the vertex terms of (32) into exactly the form used in (33). -/
private theorem vertex_identity :
    selMass N (fun u => w u*(∑ p ∈ P, E.expo θ a p (u.factorization p) (u/N)
        - E.d0*E.L (u/N) - E.T*E.B (u/N))) S =
      (∑ p ∈ P, localMass E N w θ a S p) -
        E.d0 * selPenalty N w (fun u => E.L (u/N)) S -
        E.T * selPenalty N w (fun u => E.B (u/N)) S := by
  unfold selMass localMass selPenalty
  simp only [mul_sub, sum_sub_distrib, mul_sum, mul_left_comm (w _) E.d0,
    mul_left_comm (w _) E.T]
  rw [sum_comm (s := P)]
  simp only [← mul_sum]
  ring

/-- Finite form of (34). Tilt witnesses are needed only at the actual masses of multiples. -/
theorem product_estimate (hE : E.Valid a) (hN : 0 < N) (hf : EdgeBounds N f S)
    (hS : ∀ u ∈ S, 0 < u) (hw : ∀ u ∈ S, w u ∈ Set.Icc (0:ℝ) 1)
    (hs : 0 < selMass N w S) (he : ∀ p ∈ E.smallPrimes, 0 ≤ e p)
    (hcap : ∀ p : ℕ, p.Prime →
      selMass N w (mult p S) + (if p ≤ E.Ps then e p else 0) ≤ a p)
    (hc : E.d0/N * ∑ u ∈ S, w u * E.L (u/N) ≤
      E.gam/N^2 * ∑ u ∈ S, ∑ v ∈ S, w u * w v * f u v * max (E.L (u/N)) (E.L (v/N)))
    (hQ : ∀ p ∈ Q, p.Prime ∧ E.Ps < p)
    (hd : ∀ u ∈ S, ∀ p, p.Prime → E.Ps < p → p ∣ u → p ∈ Q)
    {ω : ℕ → ℝ} (hω : ∀ p ∈ Q, E.OmegaLe (a p) (selMass N w S) p (ω p))
    (t : ℕ → ℝ) (ht : ∀ p, 0 ≤ t p) :
    E.T * selObjective N E.lam w (E.penalty N e) f S ≤
      selMass N w S * (Real.log (E.volume t a / selMass N w S) - E.T*E.lam) +
        (∑ p ∈ E.smallPrimes, E.residual (t p) (a p) p) + ∑ p ∈ Q, ω p := by
  let P := E.smallPrimes ∪ Q
  let q (p : ℕ) := selMass N w (mult p S)
  have hw0 (u : ℕ) (hu : u ∈ S) := (hw u hu).1
  have hq (p : ℕ) (hp : p ∈ Q) : q p ∈ Set.Icc 0 (a p) := by
    refine ⟨mul_nonneg (inv_pos.mpr hN).le
      (sum_nonneg fun u hu => hw0 u (mem_filter.mp hu).1), ?_⟩
    simpa only [ite_eq_right (hQ p hp).2.not_ge, add_zero] using hcap p (hQ p hp).1
  have hex (p : ℕ) : ∃ b : ℝ, 0 ≤ b ∧ (p ∈ E.smallPrimes → b = t p) ∧
      (p ∈ Q → E.full p 1*q p^2 - q p*b +
        selMass N w S*Real.log (E.largeFactor b (a p) p) ≤ ω p) := by
    by_cases hp : p ∈ Q
    · obtain ⟨b, hb, hb'⟩ := hω p hp _ (hq p hp)
      exact ⟨b, hb, fun h => False.elim ((hQ p hp).2.not_ge (mem_smallPrimes.mp h).2),
        fun _ => hb'⟩
    · exact ⟨t p, ht p, fun _ => rfl, fun h => False.elim (hp h)⟩
  choose θ hθ ht' hopt using hex
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_union.mp hp).elim
    (fun h => (mem_smallPrimes.mp h).1) (fun h => (hQ p h).1)
  have hdis : Disjoint E.smallPrimes Q := disjoint_left.mpr fun p hp h =>
    (hQ p h).2.not_ge (mem_smallPrimes.mp hp).2
  have hpair := summed_edges hE hN hf hS hw0 hP (fun u hu p hp h => by
    rcases le_or_gt p E.Ps with hl|hl
    · exact mem_union_left _ (mem_smallPrimes.mpr ⟨hp, hl⟩)
    · exact mem_union_right _ (hd u hu p hp hl h)) hc
  have hsmall := small_edges (θ := θ) hE hN hS hw0 he fun p hp => by
    obtain ⟨hp, hl⟩ := mem_smallPrimes.mp hp
    simpa only [ite_eq_left hl] using hcap p hp
  have hlarge := sum_le_sum (s := Q) fun p hp =>
    (large_edge (θ := θ) hE hN hS hw0 (hQ p hp).1 (hQ p hp).2 (hq p hp).2).trans
      (add_le_add_right (le_sub_iff_add_le.mpr (hopt p hp)) _)
  have hlog := euler_comparison hE hN hP subset_union_left hS hw hs (fun p _ => hθ p)
  have hfilter : P.filter (fun p => E.Ps < p) = Q := by
    ext p
    rw [mem_filter, mem_union]
    exact ⟨fun h => h.1.resolve_left fun hp => h.2.not_ge (mem_smallPrimes.mp hp).2,
      fun hp => ⟨Or.inr hp, (hQ p hp).2⟩⟩
  have hvol : E.volume θ a = E.volume t a := by
    unfold EulerParams.volume
    congr 1
    funext x
    rw [prod_congr rfl fun p hp => by rw [ht' p hp]]
  have hpen : selPenalty N w (E.penalty N e) S =
      selPenalty N w (fun u => E.B (u/N)) S -
      selPenalty N w (selectionDiscount N E.x0 E.ell E.reserve E.smallPrimes e) S := by
    simp only [selPenalty, EulerParams.penalty, mul_sub, sum_sub_distrib]
  rw [vertex_identity, hvol, hfilter, sum_union hdis] at hlog
  rw [sum_union hdis] at hpair
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum] at hlarge
  rw [sum_congr (s₁ := E.smallPrimes) (f := fun p => E.residual (θ p) (a p) p)
    rfl (fun p hp => by rw [ht' p hp])] at hsmall
  rw [selObjective, hpen]
  linarith only [hpair, hsmall, hlarge, hlog]

end LonelyRunner.Gain55.EulerProduct
