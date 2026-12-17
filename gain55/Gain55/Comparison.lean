module

public import Gain55.ProductBound
public import Gain55.Reduction
public import Gain55.ScalarLocal
public import Gain55.ScalarVolume

@[expose] public section

/-! The selected set satisfies (34). The scalar comparison and (35) then contradict (29). -/

open MeasureTheory Finset
noncomputable section
namespace LonelyRunner.Gain55

variable {n : ℝ} {V : Finset ℕ}

/-- The inequality (34) for the row data: for every selection on a row, every finite set Q of
primes above P_s that contains those dividing a selected integer, and all upper bounds ω on Ω_p(s)
at the mass s of the selection. The left side is T(𝓗 - 𝓑 - λs). -/
def ProductBound : Prop :=
  ∀ (n : ℝ) (V : Finset ℕ) (G : ℕ) (c : ℝ × ℝ) (w : ℕ → ℝ) (S : Finset ℕ), ∀ r ∈ boxRows,
    RowSelection n V G r c w S → ∀ (Q : Finset ℕ) (ω : ℕ → ℝ),
    (∀ p ∈ Q, p.Prime ∧ r.Ps < p) →
    (∀ u ∈ S, ∀ p, p.Prime → r.Ps < p → p ∣ u → p ∈ Q) →
    (∀ p ∈ Q, r.params.OmegaLe (r.cap p) (selMass n w S) p (ω p)) →
    r.params.T*selObjective n r.params.lam w (highPenalty n V G r.Y r.Ps r.params.ell)
        (highEdge mainF n) S ≤
      selMass n w S*(Real.log (r.params.volume r.tilt r.cap/selMass n w S) -
        r.params.T*r.params.lam) + r.residualSum + ∑ p ∈ Q, ω p

/-- The high graph on the selected vertices satisfies the hypotheses of (31). -/
private theorem selected_edges {G : ℕ} {S : Finset ℕ} (hn : 0 < n)
    (hS : S ⊆ highQuotients n V G) (hu : ∀ u ∈ S, 0 < u) :
    EdgeBounds n (highEdge mainF n) S := by
  have pos (u : ℕ) (h : u ∈ S) := (mem_filter.mp (hS h)).2
  refine ⟨fun _ _ _ _ => highEdge_nonneg _ _ _ _,
    fun u h v h' => (highEdge_mem mainBounds hn (hu u h) (hu v h')).2,
    fun u h v h' hf => (highEdge_pos mainBounds hn (pos u h) (pos v h') hf).1, ?_, ?_⟩
  · intro u h v h' hf
    rw [Nat.cast_max, div_lt_iff₀ hn]
    linarith [(highEdge_pos mainBounds hn (pos u h) (pos v h') hf).2.1]
  · intro u h v h' hm
    rw [Nat.cast_max, le_div_iff₀ hn] at hm
    rcases le_or_gt (highEdge mainF n u v) 0 with hf|hf
    · linarith
    exact ((highEdge_pos mainBounds hn (pos u h) (pos v h') hf).2.2
      (by linarith)).trans (by norm_num)

/-- Identify the graph penalty with the Euler parameters of the row. -/
private theorem penalty_eq (n : ℝ) (V : Finset ℕ) (G : ℕ) (E : EulerParams) :
    highPenalty n V G E.Y E.Ps E.ell = E.penalty n (lowPrimeMass n V G) := by
  have hp : (range (E.Ps+1)).filter Nat.Prime = E.smallPrimes := by
    ext p
    rw [mem_filter, mem_range, EulerProduct.mem_smallPrimes]
    rw [Nat.lt_succ_iff, and_comm]
  funext u
  rw [highPenalty, hp, cutoffRho_eq]
  rfl

/-- Inequality (34) for every selection produced by the reduction. -/
theorem productBound : ProductBound := by
  intro n V G c w S r _ H Q ω hQ hd hω
  have hn := H.almost.nz
  have hS := H.selection.subset
  have hu (u : ℕ) (h : u ∈ S) : 0 < u :=
    (H.almost.quotient_pos (mem_filter.mp (hS h)).1).1
  have hc := H.selection.cost r.params.d0 (by linarith [H.facts.valid.d0_gt])
  rw [show cutoffRho r.Y r.Ps = r.params.reserve from cutoffRho_eq r.params] at hc
  rw [show highPenalty n V G r.Y r.Ps r.params.ell =
    r.params.penalty n (lowPrimeMass n V G) from penalty_eq n V G r.params]
  exact EulerProduct.product_estimate H.facts.valid hn (selected_edges hn hS hu) hu
    (fun u h => H.selection.unit u (hS h)) H.selection.mass_pos
    (fun p _ => H.almost.highGraph_prime_nonneg G p) H.caps hc hQ hd hω
    r.tilt (fun p => by unfold BoxRow.tilt; positivity)

/-- The numerical comparison of Section 8 on each of the 463 rows. -/
theorem scalarOK : ∀ r ∈ boxRows, ¬ r.Excluded → r.ScalarOK :=
  fun r hr he => scalarOK_of hr he (volumeOK r hr he)

/-- (34), (35) and the numerical comparison exclude every row. -/
theorem rowComparison_of (P : ProductBound) : RowComparison := by
  intro n V G c w S r hm H
  have hT : 0 < r.params.T := H.facts.valid.T_pos
  obtain ⟨ω, h₁, h₂⟩ := scalarOK r hm H.included _ ⟨H.mass.1, H.mass.2⟩
  have hs : selMass n w S ∈ Set.Icc (0:ℝ) 1 :=
    ⟨H.selection.mass_pos.le, H.mass.2.trans H.facts.sHi_le⟩
  let Q₁ := (S.biUnion Nat.primeFactors).filter (2048 < ·)
  let τ (p : ℕ) : ℝ := 10*Real.log p/(p:ℝ)^2 + 1.02*(p:ℝ)^(-1.58:ℝ)
  have hQ₁ : ∀ p ∈ Q₁, p.Prime ∧ 2048 < p := fun p hp => by
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    obtain ⟨u, -, hu⟩ := mem_biUnion.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors hu, h⟩
  have hQ : ∀ p ∈ r.largePrimes, p.Prime ∧ r.Ps < p ∧ p ≤ 2048 := fun p hp => by
    obtain ⟨hp, h⟩ := mem_filter.mp hp
    exact ⟨h, (mem_Ioc.mp hp).1, (mem_Ioc.mp hp).2⟩
  have hdisj : Disjoint r.largePrimes Q₁ := disjoint_left.mpr fun p hp hp' =>
    absurd (hQ p hp).2.2 (hQ₁ p hp').2.not_ge
  have hPs : r.Ps ≤ 300 := H.facts.valid.Ps_mem.2
  have key := P n V G c w S r hm H (r.largePrimes ∪ Q₁) (fun p => if p ≤ 2048 then ω p else τ p)
    (fun p hp => ?_) (fun u hu p hp h hd => ?_) fun p hp => ?_
  · rw [sum_union hdisj, sum_congr rfl fun p hp => ite_eq_left (hQ p hp).2.2,
      sum_congr (s₁ := Q₁) rfl fun p hp => ite_eq_right (hQ₁ p hp).2.not_ge] at key
    have h₃ : Q₁.sum τ ≤ 0.0173 := EulerProduct.tail_sum_le hQ₁
    have h₄ := mul_le_mul_of_nonneg_left H.selection.objective hT.le
    linarith
  · rcases mem_union.mp hp with h|h
    · exact ⟨(hQ p h).1, (hQ p h).2.1⟩
    · exact ⟨(hQ₁ p h).1, by have := (hQ₁ p h).2; omega⟩
  · rcases le_or_gt p 2048 with h'|h'
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h, h'⟩, hp⟩)
    · have hu₀ := (H.almost.quotient_pos (mem_filter.mp (H.selection.subset hu)).1).1
      exact mem_union_right _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨u, hu,
        Nat.mem_primeFactors.mpr ⟨hp, hd, hu₀.ne'⟩⟩, h'⟩)
  · rcases mem_union.mp hp with h|h
    · rw [ite_eq_left (hQ p h).2.2]
      exact h₁ p h
    · rw [ite_eq_right (hQ₁ p h).2.not_ge]
      exact EulerProduct.omegaLe_tail_cap H.facts.valid H.facts.tail (hQ₁ p h).1 (hQ₁ p h).2
        (H.facts.cap_le p (hQ₁ p h).2) hs

/-- The general bound, assuming the inequality (34). -/
theorem general_of_product (P : ProductBound) (h2 : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    1/100000000000000 <
      volume.real {t ∈ Set.Icc (0:ℝ) 1 | ∀ v ∈ V,
        211/(400*V.card) < |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)|} :=
  general_of_comparison (rowComparison_of P) h2 hp

/-- The general 5.5% bound for every finite set of at least two positive speeds. -/
theorem general (h2 : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v) :
    1/100000000000000 <
      volume.real {t ∈ Set.Icc (0:ℝ) 1 | ∀ v ∈ V,
        211/(400*V.card) < |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)|} :=
  general_of_product productBound h2 hp

end LonelyRunner.Gain55
