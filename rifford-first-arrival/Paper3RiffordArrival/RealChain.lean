module

public import Paper3RiffordArrival.Trains
public import Paper3RiffordArrival.Chain
import Paper3RiffordArrival.Arrival
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Chains for real speeds

Lemma 2.1 of the manuscript, for vectors of real speeds with `v₁ = 1`. The endpoint `(i, u)`, where
`u = (k + 1) n + 1`, has the value `u / vᵢ`. A chain is a list of endpoints that starts at `(1, 1)` and in
which consecutive endpoints are jumps (2.3); here the list `l` holds the endpoints after the first one.
Lemma 2.1(a) for integer speeds is `chain_le`.
-/

@[expose] public section
noncomputable section

namespace Paper3

open Set

variable {k : ℕ}

/-- The value `u / vᵢ` of the endpoint `(i, u)`. -/
def Endpoint.value (v : Fin k → ℝ) (p : Endpoint k) : ℝ := p.2 / v p.1

/-- The second component of an endpoint is `(k + 1) n + 1` with `n ≥ 0`. -/
def IsEndpoint (p : Endpoint k) : Prop := ∃ n : ℕ, p.2 = (k + 1) * n + 1

/-- The jump `(i, u) → (j, w)` of (2.3): `j ≠ i`, `w = (k + 1) n + 1` with `n ≥ 1`, and
`(w - 2) / vⱼ < u / vᵢ < w / vⱼ`. -/
def RealJump (v : Fin k → ℝ) (p q : Endpoint k) : Prop :=
  q.1 ≠ p.1 ∧ (∃ n : ℕ, 1 ≤ n ∧ q.2 = (k + 1) * n + 1) ∧
    ((q.2 : ℝ) - 2) / v q.1 < p.value v ∧ p.value v < q.value v

/-- The list `(1, 1) :: l` is a chain. -/
def IsRealChain [NeZero k] (v : Fin k → ℝ) (l : List (Endpoint k)) : Prop :=
  List.IsChain (RealJump v) ((0, 1) :: l)

/-- The last endpoint of the chain `(1, 1) :: l`. -/
def chainEnd [NeZero k] (l : List (Endpoint k)) : Endpoint k :=
  ((0, 1) :: l).getLast (List.cons_ne_nil _ l)

variable {v : Fin k → ℝ} {p q : Endpoint k} {s : ℝ}

theorem RealJump.isEndpoint (h : RealJump v p q) : IsEndpoint q := by
  obtain ⟨-, ⟨n, -, hn⟩, -⟩ := h
  exact ⟨n, hn⟩

/-- The interval of a jump is an interval of the train of `vⱼ`. -/
theorem mem_train_of_lt {j : Fin k} {n w : ℕ} (hw : w = (k + 1) * n + 1)
    (h1 : ((w : ℝ) - 2) / v j < s) (h2 : s < w / v j) : s ∈ train (k + 1) (1 / v j) 0 := by
  subst hw
  refine ⟨n, ?_, ?_⟩
  · rw [zero_add, one_div_mul_eq_div]
    convert h1 using 2
    push_cast; ring
  · rw [zero_add, one_div_mul_eq_div]
    convert h2 using 2
    push_cast; ring

/-- A good value that is not before `(i, u)` is not before `(j, w)`, if `(i, u) → (j, w)` is a jump. -/
theorem RealJump.value_le (h : RealJump v p q) (hs : s ∈ goodValues v) (hp : p.value v ≤ s) :
    q.value v ≤ s := by
  obtain ⟨-, ⟨n, -, hn⟩, h1, -⟩ := h
  by_contra! hlt
  exact hs.2 q.1 (mem_train_of_lt hn (h1.trans_le hp) hlt)

theorem value_getLast_le (hs : s ∈ goodValues v) :
    ∀ {l : List (Endpoint k)} {p : Endpoint k}, List.IsChain (RealJump v) (p :: l) →
      p.value v ≤ s → ((p :: l).getLast (List.cons_ne_nil p l)).value v ≤ s
  | [], _, _, hp => hp
  | q :: l, p, h, hp => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons (List.cons_ne_nil q l)]
    exact value_getLast_le hs h.2 (h.1.value_le hs hp)

theorem first_value_le [NeZero k] (hs : s ∈ goodValues v) :
    Endpoint.value v ((0, 1) : Endpoint k) ≤ s := by
  by_contra! hlt
  exact hs.2 0 (mem_train_of_lt_one hs.1 (by simpa [Endpoint.value] using hlt))

/-- **Lemma 2.1(a)** for real speeds. Every endpoint on a chain has value at most `T(v)`: no good value
is smaller. -/
theorem chainEnd_value_le [NeZero k] {l : List (Endpoint k)} (h : IsRealChain v l)
    (hs : s ∈ goodValues v) : (chainEnd l).value v ≤ s :=
  value_getLast_le hs h (first_value_le hs)

/-- An endpoint of a train lies in none of the intervals of that train. -/
theorem IsEndpoint.value_not_mem (hv : ∀ i, 0 < v i) (hk : 0 < k) (hp : IsEndpoint p) :
    p.value v ∉ train (k + 1) (1 / v p.1) 0 := by
  obtain ⟨n, hn⟩ := hp
  have e : p.value v = 0 + 1 / v p.1 * (((k + 1 : ℕ) : ℝ) * ((n : ℤ) : ℝ) + 1) := by
    rw [Endpoint.value, hn, zero_add, one_div_mul_eq_div]
    push_cast
    rfl
  rw [e]
  exact right_not_mem_train (by omega) (one_div_pos.mpr (hv p.1)) n

/-- **Lemma 2.1(b).** An endpoint of value at least `1` that is not good admits a jump. -/
theorem exists_jump [NeZero k] (hv : IsSpeeds v) (h0 : v 0 = 1) (hp : IsEndpoint p)
    (h1 : 1 ≤ p.value v) (hb : p.value v ∉ goodValues v) : ∃ q, RealJump v p q := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  rw [goodValues, mem_ofPred_eq, not_and] at hb
  obtain ⟨j, hj⟩ := not_forall_not.mp (hb (by linarith))
  have hvj := hv.pos j
  have hj1 : 1 ≤ v j := h0 ▸ hv.2.monotone (Fin.zero_le j)
  have hne : j ≠ p.1 := by
    rintro rfl
    exact hp.value_not_mem hv.pos hk hj
  obtain ⟨i, h2, h3⟩ := hj
  rw [zero_add, one_div_mul_eq_div] at h2 h3
  have hi : 1 ≤ i := by
    by_contra! hlt
    have h4 : (i : ℝ) ≤ 0 := by exact_mod_cast Int.lt_add_one_iff.mp hlt
    rw [lt_div_iff₀ hvj] at h3
    have h5 : ((k + 1 : ℕ) : ℝ) * i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h4
    nlinarith
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, i = n := ⟨i.toNat, by omega⟩
  refine ⟨(j, (k + 1) * n + 1), hne, ⟨n, by exact_mod_cast hi, rfl⟩, ?_, ?_⟩
  · rw [show (((k + 1) * n + 1 : ℕ) : ℝ) - 2 = ((k + 1 : ℕ) : ℝ) * ((n : ℤ) : ℝ) - 1 by
      push_cast; ring]
    exact h2
  · have e : (((k + 1) * n + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((n : ℤ) : ℝ) + 1 := by
      push_cast; ring
    exact h3.trans_eq (by rw [Endpoint.value, e])

section Chain

variable [NeZero k] {l : List (Endpoint k)}

theorem chainEnd_append (l : List (Endpoint k)) (q : Endpoint k) : chainEnd (l ++ [q]) = q := by
  simp only [chainEnd, ← List.cons_append, List.getLast_append_singleton]

theorem IsRealChain.append (h : IsRealChain v l) (hj : RealJump v (chainEnd l) q) :
    IsRealChain v (l ++ [q]) := by
  rw [IsRealChain, ← List.cons_append]
  refine List.IsChain.append h (List.isChain_singleton q) fun x hx y hy => ?_
  rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ l), Option.mem_some_iff] at hx
  rw [List.head?_cons, Option.mem_some_iff] at hy
  subst hx hy
  exact hj

theorem isRealChain_append_iff {l₂ : List (Endpoint k)} :
    IsRealChain v (l ++ l₂) ↔ IsRealChain v l ∧ List.IsChain (RealJump v) (chainEnd l :: l₂) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', a, rfl⟩
  · simp [IsRealChain, chainEnd]
  · rw [List.concat_eq_append, chainEnd_append, List.append_assoc, List.singleton_append]
    exact List.isChain_cons_split

theorem chainEnd_append_cons (l l₂ : List (Endpoint k)) (q : Endpoint k) :
    chainEnd (l ++ q :: l₂) = (q :: l₂).getLast (List.cons_ne_nil q l₂) := by
  simp only [chainEnd, ← List.cons_append]
  exact List.getLast_append_of_ne_nil _ (List.cons_ne_nil q l₂)

/-- Endpoints along a chain are endpoints of trains, with values at least `1`. -/
theorem IsRealChain.chainEnd_spec (h0 : v 0 = 1) :
    ∀ {l : List (Endpoint k)}, IsRealChain v l →
      IsEndpoint (chainEnd l) ∧ 1 ≤ (chainEnd l).value v := by
  intro l
  induction l using List.reverseRecOn with
  | nil => exact fun _ => ⟨⟨0, rfl⟩, by simp [chainEnd, Endpoint.value, h0]⟩
  | append_singleton l q ih =>
    intro h
    rw [isRealChain_append_iff, List.isChain_pair] at h
    rw [chainEnd_append]
    exact ⟨h.2.isEndpoint, ((ih h.1).2.trans_lt h.2.2.2.2).le⟩

/-- **Lemma 2.1(c).** If chains have bounded length, there is a good value, and the first one is the
value of the last endpoint of some chain. It is the largest value reached by chains. -/
theorem exists_chain_isLeast (hv : IsSpeeds v) (h0 : v 0 = 1) {N : ℕ}
    (hN : ∀ l, IsRealChain v l → l.length ≤ N) :
    ∃ l, IsRealChain v l ∧ IsLeast (goodValues v) ((chainEnd l).value v) ∧
      ∀ l', IsRealChain v l' → (chainEnd l').value v ≤ (chainEnd l).value v := by
  suffices ∀ m, ∀ l, IsRealChain v l → N ≤ l.length + m →
      ∃ l, IsRealChain v l ∧ (chainEnd l).value v ∈ goodValues v by
    obtain ⟨l, h1, h2⟩ := this N [] (List.isChain_singleton _) (by simp)
    exact ⟨l, h1, ⟨h2, fun s hs => chainEnd_value_le h1 hs⟩, fun l' h' => chainEnd_value_le h' h2⟩
  intro m
  induction m with
  | zero =>
    intro l h hl
    refine ⟨l, h, ?_⟩
    by_contra hb
    obtain ⟨h1, h2⟩ := h.chainEnd_spec h0
    obtain ⟨q, hq⟩ := exists_jump hv h0 h1 h2 hb
    have := hN _ (h.append hq)
    simp only [List.length_append, List.length_singleton] at this
    omega
  | succ m ih =>
    intro l h hl
    by_cases hb : (chainEnd l).value v ∈ goodValues v
    · exact ⟨l, h, hb⟩
    · obtain ⟨h1, h2⟩ := h.chainEnd_spec h0
      obtain ⟨q, hq⟩ := exists_jump hv h0 h1 h2 hb
      exact ih _ (h.append hq) (by simp only [List.length_append, List.length_singleton]; omega)

/-- **Lemma 2.1(c)** for `τ(v) = T(v) / (k + 1)`. -/
theorem exists_chain_tau_eq (hv : IsSpeeds v) (h0 : v 0 = 1) {N : ℕ}
    (hN : ∀ l, IsRealChain v l → l.length ≤ N) :
    ∃ l, IsRealChain v l ∧ tau v = (((chainEnd l).value v / (k + 1) : ℝ) : EReal) := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨l, h, h2, -⟩ := exists_chain_isLeast hv h0 hN
  refine ⟨l, h, tau_eq_of_isLeast ⟨?_, fun x hx => ?_⟩⟩
  · simpa [h0] using mem_arrivals_of_goodValues hv.pos h2.1
  · rw [mem_arrivals_iff hv.pos, h0, div_one] at hx
    rw [div_le_iff₀ h1, mul_comm]
    exact h2.2 hx

omit [NeZero k] in
/-- There are finitely many endpoints of value at most `X`. -/
theorem finite_value_le (hv : ∀ i, 0 < v i) (X : ℝ) : {p : Endpoint k | p.value v ≤ X}.Finite := by
  refine (Set.finite_iUnion fun i : Fin k =>
    (Set.finite_Iic ⌊X * v i⌋₊).image fun u => ((i, u) : Endpoint k)).subset fun p hp => ?_
  rw [mem_ofPred_eq, Endpoint.value, div_le_iff₀ (hv p.1)] at hp
  exact mem_iUnion.mpr ⟨p.1, p.2, Nat.le_floor hp, rfl⟩

/-- **Lemma 2.1(d), first part.** If no value up to `X` is good, some chain ends at a value greater
than `X`. -/
theorem exists_chain_gt (hv : IsSpeeds v) (h0 : v 0 = 1) {X : ℝ} (hX : ∀ s ∈ goodValues v, X < s) :
    ∃ l, IsRealChain v l ∧ X < (chainEnd l).value v := by
  have hfin := finite_value_le hv.pos X
  suffices ∀ m : ℕ, ∀ l, IsRealChain v l →
      (hfin.toFinset.filter fun p => (chainEnd l).value v < p.value v).card ≤ m →
      ∃ l, IsRealChain v l ∧ X < (chainEnd l).value v from
    this _ [] (List.isChain_singleton _) le_rfl
  intro m
  induction m with
  | zero =>
    intro l h hl
    obtain ⟨h1, h2⟩ := h.chainEnd_spec h0
    by_contra! hc
    obtain ⟨q, hq⟩ := exists_jump hv h0 h1 h2 fun hg => absurd (hX _ hg) (not_lt.mpr (hc l h))
    have h3 := hc _ (h.append hq)
    rw [chainEnd_append] at h3
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hl
    exact hl (hfin.mem_toFinset.mpr h3) hq.2.2.2
  | succ m ih =>
    intro l h hl
    by_cases hgt : X < (chainEnd l).value v
    · exact ⟨l, h, hgt⟩
    obtain ⟨h1, h2⟩ := h.chainEnd_spec h0
    obtain ⟨q, hq⟩ := exists_jump hv h0 h1 h2 fun hg => hgt (hX _ hg)
    by_cases h3 : X < q.value v
    · exact ⟨_, h.append hq, by rwa [chainEnd_append]⟩
    refine ih _ (h.append hq) (Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.card_lt_card ?_) hl))
    rw [chainEnd_append, Finset.ssubset_iff_of_subset]
    · exact ⟨q, by simp only [Finset.mem_filter, hfin.mem_toFinset, mem_ofPred_eq]
                   exact ⟨not_lt.mp h3, hq.2.2.2⟩, by simp⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hq.2.2.2.trans hx.2⟩

/-- **Lemma 2.1(d), second part.** Let `l` be a chain that ends at a value greater than `X`, with as few
jumps as possible. For three consecutive endpoints `(g, z), (i, u), (j, w)` on it,
`(w - 2) / vⱼ ≥ z / v_g`. -/
theorem shortest_chain (hv : IsSpeeds v) {X : ℝ} {l : List (Endpoint k)}
    (hl : IsRealChain v l) (hX : X < (chainEnd l).value v)
    (hmin : ∀ l', IsRealChain v l' → X < (chainEnd l').value v → l.length ≤ l'.length)
    {l₁ l₂ : List (Endpoint k)} {g i j : Endpoint k}
    (e : (0, 1) :: l = l₁ ++ g :: i :: j :: l₂) :
    g.value v ≤ ((j.2 : ℝ) - 2) / v j.1 := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hch : List.IsChain (RealJump v) (l₁ ++ g :: i :: j :: l₂) := e ▸ hl
  have h1 := List.isChain_append_cons_cons.mp hch
  have h2 := List.isChain_cons_cons.mp h1.2.2
  by_contra! hlt
  obtain ⟨l', hl'⟩ : ∃ l', (0, 1) :: l' = l₁ ++ g :: j :: l₂ := by
    cases l₁ with
    | nil => rw [List.nil_append, List.cons.injEq] at e; exact ⟨_, by rw [e.1]; rfl⟩
    | cons a l₁ => rw [List.cons_append, List.cons.injEq] at e; exact ⟨_, by rw [e.1]; rfl⟩
  have hg : IsEndpoint g := by
    rcases List.eq_nil_or_concat l₁ with rfl | ⟨l₀, a, rfl⟩
    · rw [List.nil_append, List.cons.injEq] at e
      exact ⟨0, by rw [← e.1, mul_zero, zero_add]⟩
    · rw [List.concat_eq_append, List.append_assoc, List.singleton_append,
        List.isChain_append_cons_cons] at h1
      exact h1.1.2.1.isEndpoint
  have hlt' : g.value v < j.value v := h1.2.1.2.2.2.trans h2.1.2.2.2
  have hj : RealJump v g j := by
    refine ⟨fun hc => ?_, h2.1.2.1, hlt, hlt'⟩
    obtain ⟨n, -, hn⟩ := h2.1.2.1
    refine hg.value_not_mem hv.pos hk ?_
    rw [← hc]
    exact mem_train_of_lt hn hlt hlt'
  have hc' : IsRealChain v l' := by
    rw [IsRealChain, hl', List.isChain_append_cons_cons]
    exact ⟨h1.1, hj, h2.2⟩
  have hend : chainEnd l' = chainEnd l := by
    simp only [chainEnd, hl', e]
    rw [List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _),
      List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp
  have := hmin l' hc' (hend ▸ hX)
  have h3 := congrArg List.length e
  have h4 := congrArg List.length hl'
  simp only [List.length_cons, List.length_append] at h3 h4
  omega

/-- **Lemma 2.1(d).** If `T(v) > X`, there is a chain with the fewest jumps among those that end at a
value greater than `X`, and any three consecutive endpoints on it satisfy (2.4). -/
theorem exists_shortest_chain (hv : IsSpeeds v) (h0 : v 0 = 1) {X : ℝ}
    (hX : ∀ s ∈ goodValues v, X < s) :
    ∃ l, IsRealChain v l ∧ X < (chainEnd l).value v ∧
      (∀ l', IsRealChain v l' → X < (chainEnd l').value v → l.length ≤ l'.length) ∧
      ∀ (l₁ l₂ : List (Endpoint k)) (g i j : Endpoint k), (0, 1) :: l = l₁ ++ g :: i :: j :: l₂ →
        g.value v ≤ ((j.2 : ℝ) - 2) / v j.1 := by
  classical
  have hex : ∃ n, ∃ l, IsRealChain v l ∧ X < (chainEnd l).value v ∧ l.length = n := by
    obtain ⟨l, h1, h2⟩ := exists_chain_gt hv h0 hX
    exact ⟨_, l, h1, h2, rfl⟩
  obtain ⟨l, h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ l', IsRealChain v l' → X < (chainEnd l').value v → l.length ≤ l'.length :=
    fun l' h4 h5 => h3 ▸ Nat.find_min' hex ⟨l', h4, h5, rfl⟩
  exact ⟨l, h1, h2, hmin, fun l₁ l₂ g i j e => shortest_chain hv h1 h2 hmin e⟩

/-- **Chain characterization of a large first arrival.** With `v₁ = 1`, `T(v) > X` holds exactly when
some chain ends at a value greater than `X`. -/
theorem lt_tau_iff_chain (hv : IsSpeeds v) (h0 : v 0 = 1) (X : ℝ) :
    ((X / (k + 1) : ℝ) : EReal) < tau v ↔ ∃ l, IsRealChain v l ∧ X < (chainEnd l).value v := by
  have h1 : (0 : ℝ) < k + 1 := by positivity
  constructor
  · refine fun h => exists_chain_gt hv h0 fun s hs => ?_
    have h2 := mem_arrivals_of_goodValues hv.pos hs
    rw [h0, one_mul] at h2
    have h3 := EReal.coe_lt_coe_iff.mp (h.trans_le (iInf₂_le _ h2))
    exact (div_lt_div_iff_of_pos_right h1).mp h3
  · rintro ⟨l, hl, hlt⟩
    refine lt_tau hv.1 fun x hx => ?_
    rw [mem_arrivals_iff hv.pos, h0, div_one] at hx
    rw [div_lt_iff₀ h1, mul_comm]
    exact hlt.trans_le (chainEnd_value_le hl hx)

end Chain

end Paper3
