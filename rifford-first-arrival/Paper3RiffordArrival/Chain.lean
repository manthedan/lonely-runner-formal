module

public import Paper3RiffordArrival.Defs
public import Mathlib.Data.List.Chain
import Paper3RiffordArrival.Arrival
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Chains of intervals

Lemmas 2.1(a) and 2.4 for integer speeds. With `D = k + 1` and `s = D t`, the endpoint `(i, u)` has
the value `s = u / vᵢ`, that is, the time `t = u / (D vᵢ)`. If `(i, u) → (j, w)` is a jump, the open
interval `((w - 2) / vⱼ, w / vⱼ)` of the train of `vⱼ` contains `u / vᵢ`. So a time that is good and
not before `(i, u)` is not before `(j, w)`.

`Jump`, `EndGood`, and `AffineJump` for families `n A + B`, are decidable statements about natural
numbers.
-/

@[expose] public section
noncomputable section

namespace Paper3

variable {k : ℕ}

/-- The endpoint `(i, u)` of Section 2.2, with `i` counted from `0`. -/
abbrev Endpoint (k : ℕ) := Fin k × ℕ

/-- The time `t = u / (D vᵢ)` of the endpoint `(i, u)`. -/
def Endpoint.time (D : ℕ) (v : Fin k → ℕ) (p : Endpoint k) : ℝ := p.2 / (D * v p.1)

/-- The jump `(i, u) → (j, w)` of (2.3) and (2.9): `w = D n + 1` with `n ≥ 1`, and
`(w - 2) vᵢ < u vⱼ < w vᵢ`. -/
def Jump (D : ℕ) (v : Fin k → ℕ) (p q : Endpoint k) : Prop :=
  D < q.2 ∧ q.2 % D = 1 ∧ (q.2 - 2) * v p.1 < p.2 * v q.1 ∧ p.2 * v q.1 < q.2 * v p.1

/-- At the time of the endpoint `(i, u)` every runner is at distance at least `1 / D` from the
integers, runner `j` having completed `m j` full laps:
`(D mⱼ + 1) vᵢ ≤ u vⱼ ≤ (D mⱼ + D - 1) vᵢ`. -/
def EndGood (D : ℕ) (v : Fin k → ℕ) (p : Endpoint k) (m : Fin k → ℕ) : Prop :=
  ∀ j, (D * m j + 1) * v p.1 ≤ p.2 * v j ∧ p.2 * v j ≤ (D * m j + (D - 1)) * v p.1

instance (D : ℕ) (v : Fin k → ℕ) : DecidableRel (Jump D v) := fun p q => by
  unfold Jump; infer_instance

instance (D : ℕ) (v : Fin k → ℕ) (p : Endpoint k) (m : Fin k → ℕ) :
    Decidable (EndGood D v p m) := by
  unfold EndGood; infer_instance

/-! ### Lemma 2.1(a) -/

/-- A runner that is not within `1 / D` of an integer, and whose phase exceeds `n - 1 / D`, has a phase
of at least `n + 1 / D`. -/
theorem phase_ge {D : ℕ} {x : ℝ} (n : ℕ) (h : 1 / (D : ℝ) ≤ ‖(x : UnitAddCircle)‖)
    (hx : n - 1 / (D : ℝ) < x) : n + 1 / (D : ℝ) ≤ x := by
  by_contra! hlt
  exact absurd h (not_le.mpr (norm_coe_lt n (by exact_mod_cast hx) (by exact_mod_cast hlt)))

variable {D : ℕ} {v : Fin k → ℕ} {t : ℝ}

theorem first_endpoint (hD : 0 < D) (hv : ∀ i, 0 < v i) (i : Fin k) (ht : 0 < t)
    (hc : Clear (1 / (D : ℝ)) (fun i => (v i : ℝ)) t) : Endpoint.time D v (i, 1) ≤ t := by
  have h1 : (0 : ℝ) < D := by exact_mod_cast hD
  have h2 : (0 : ℝ) < v i := by exact_mod_cast hv i
  have h3 := phase_ge 0 (hc i) (by
    have : (0 : ℝ) < 1 / D := by positivity
    push_cast; nlinarith [mul_pos h2 ht])
  rw [Endpoint.time, div_le_iff₀ (by positivity)]
  rw [Nat.cast_zero, zero_add, div_le_iff₀ h1] at h3
  push_cast
  linarith

/-- The step along one interval. Here `(w - 2) / vⱼ` is only required to be before `t`. -/
theorem step (hD : 0 < D) (hv : ∀ i, 0 < v i) {q : Endpoint k} (h1 : D < q.2) (h2 : q.2 % D = 1)
    (hc : Clear (1 / (D : ℝ)) (fun i => (v i : ℝ)) t)
    (hlt : ((q.2 - 2 : ℕ) : ℝ) / (D * v q.1) < t) : q.time D v ≤ t := by
  obtain ⟨j, w⟩ := q
  simp only at h1 h2 hlt
  have h3 : (0 : ℝ) < D := by exact_mod_cast hD
  have h4 : (0 : ℝ) < v j := by exact_mod_cast hv j
  obtain ⟨n, rfl⟩ : ∃ n, w = D * n + 1 := ⟨w / D, by rw [← h2, Nat.div_add_mod]⟩
  have hn : 1 ≤ D * n := by omega
  have hw : ((D * n + 1 - 2 : ℕ) : ℝ) = D * n - 1 := by
    rw [show D * n + 1 - 2 = D * n - 1 by omega]; push_cast [Nat.cast_sub hn]; ring
  rw [hw, div_lt_iff₀ (by positivity)] at hlt
  have h5 := phase_ge n (hc j) (by
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ h3]; linarith)
  rw [Endpoint.time, div_le_iff₀ (by positivity)]
  have h6 : (n + 1 / (D : ℝ)) * D ≤ v j * t * D := mul_le_mul_of_nonneg_right h5 h3.le
  rw [add_mul, div_mul_cancel₀ _ h3.ne'] at h6
  push_cast
  linarith

theorem Jump.le (hD : 0 < D) (hv : ∀ i, 0 < v i) {p q : Endpoint k} (h : Jump D v p q)
    (hc : Clear (1 / (D : ℝ)) (fun i => (v i : ℝ)) t) (hp : p.time D v ≤ t) : q.time D v ≤ t := by
  refine step hD hv h.1 h.2.1 hc (lt_of_lt_of_le ?_ hp)
  have h3 : (0 : ℝ) < D := by exact_mod_cast hD
  have h4 : (0 : ℝ) < v q.1 := by exact_mod_cast hv q.1
  have h5 : (0 : ℝ) < v p.1 := by exact_mod_cast hv p.1
  have h6 : ((q.2 - 2 : ℕ) : ℝ) * v p.1 < p.2 * v q.1 := by exact_mod_cast h.2.2.1
  rw [Endpoint.time, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- **Lemma 2.1(a).** A time at which all runners are clear, and which is not before the first endpoint
of a chain, is not before the last one. -/
theorem chain_le (hD : 0 < D) (hv : ∀ i, 0 < v i)
    (hc : Clear (1 / (D : ℝ)) (fun i => (v i : ℝ)) t) :
    ∀ {l : List (Endpoint k)} {p : Endpoint k}, List.IsChain (Jump D v) (p :: l) →
      p.time D v ≤ t → ((p :: l).getLast (List.cons_ne_nil p l)).time D v ≤ t
  | [], _, _, hp => hp
  | q :: l, p, h, hp => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons (List.cons_ne_nil q l)]
    exact chain_le hD hv hc h.2 (h.1.le hD hv hc hp)

theorem EndGood.clear (hD : 0 < D) (hv : ∀ i, 0 < v i) {p : Endpoint k} {m : Fin k → ℕ}
    (h : EndGood D v p m) : Clear (1 / (D : ℝ)) (fun i => (v i : ℝ)) (p.time D v) := by
  intro j
  have h3 : (0 : ℝ) < D := by exact_mod_cast hD
  have h4 : (0 : ℝ) < v p.1 := by exact_mod_cast hv p.1
  obtain ⟨h1, h2⟩ := h j
  have h1' : ((D : ℝ) * m j + 1) * v p.1 ≤ p.2 * v j := by exact_mod_cast h1
  have h2' : (p.2 : ℝ) * v j ≤ (D * m j + (D - 1)) * v p.1 := by
    have : ((p.2 * v j : ℕ) : ℝ) ≤ ((D * m j + (D - 1)) * v p.1 : ℕ) := by exact_mod_cast h2
    push_cast [Nat.cast_sub hD] at this
    exact this
  have e : (v j : ℝ) * p.time D v = p.2 * v j / v p.1 / D := by
    rw [Endpoint.time]; field_simp
  simp only [e]
  refine le_norm_coe (m j) ?_ ?_
  · rw [le_div_iff₀ h3, le_div_iff₀ h4, add_mul, div_mul_cancel₀ _ h3.ne']
    push_cast; linarith
  · rw [div_le_iff₀ h3, div_le_iff₀ h4, sub_mul, div_mul_cancel₀ _ h3.ne']
    push_cast; linarith

/-- A chain that starts at `(1, 1)` and ends at a good time gives the exact first arrival. -/
theorem isLeast_of_chain [NeZero k] (hv : ∀ i, 0 < v i) {l : List (Endpoint k)}
    (h : List.IsChain (Jump (k + 1) v) ((0, 1) :: l)) {p : Endpoint k}
    (hp : ((0, 1) :: l).getLast (List.cons_ne_nil _ l) = p) (hu : 0 < p.2)
    {m : Fin k → ℕ} (hend : EndGood (k + 1) v p m) :
    IsLeast (arrivals fun i => (v i : ℝ)) (v 0 * p.time (k + 1) v) := by
  have hk := Nat.succ_pos k
  have h0 : (0 : ℝ) < v 0 := by exact_mod_cast hv 0
  have h5 : (0 : ℝ) < v p.1 := by exact_mod_cast hv p.1
  constructor
  · refine ⟨_, ⟨?_, ?_⟩, rfl⟩
    · have : (0 : ℝ) < p.2 := by exact_mod_cast hu
      rw [Endpoint.time]; positivity
    · simpa using hend.clear hk hv
  · rintro _ ⟨t, ⟨ht, hc⟩, rfl⟩
    have hc' : Clear (1 / ((k + 1 : ℕ) : ℝ)) (fun i => (v i : ℝ)) t := by simpa using hc
    refine mul_le_mul_of_nonneg_left ?_ h0.le
    rw [← hp]
    exact chain_le hk hv hc' h (first_endpoint hk hv 0 ht hc')

/-! ### Lemma 2.4: affine families -/

/-- The family `v = n A + B`. -/
def fam (A B : Fin k → ℕ) (n : ℕ) (i : Fin k) : ℕ := n * A i + B i

/-- The jump inequalities hold strictly for `n = 1`, and weakly for the leading coefficients. -/
def AffineJump (D : ℕ) (A B : Fin k → ℕ) (p q : Endpoint k) : Prop :=
  Jump D (fam A B 1) p q ∧ (q.2 - 2) * A p.1 ≤ p.2 * A q.1 ∧ p.2 * A q.1 ≤ q.2 * A p.1

/-- The speeds increase strictly for `n = 1`, and weakly for the leading coefficients, which are
positive. -/
def AffineSpeeds (A B : Fin k → ℕ) : Prop :=
  (∀ i, 0 < A i) ∧ ∀ i j, i < j → fam A B 1 i < fam A B 1 j ∧ A i ≤ A j

instance (D : ℕ) (A B : Fin k → ℕ) : DecidableRel (AffineJump D A B) := fun p q => by
  unfold AffineJump; infer_instance

instance (A B : Fin k → ℕ) : Decidable (AffineSpeeds A B) := by
  unfold AffineSpeeds; infer_instance

variable {A B : Fin k → ℕ} {n : ℕ}

theorem fam_eq (hn : 1 ≤ n) (i : Fin k) : fam A B n i = (n - 1) * A i + fam A B 1 i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [fam, Nat.add_sub_cancel]; ring

theorem affine_lt {a b : ℕ} {i j : Fin k} (hn : 1 ≤ n) (h : a * fam A B 1 i < b * fam A B 1 j)
    (h' : a * A i ≤ b * A j) : a * fam A B n i < b * fam A B n j := by
  rw [fam_eq hn i, fam_eq hn j]
  linarith [Nat.mul_le_mul_left (n - 1) h', show a * ((n - 1) * A i) = (n - 1) * (a * A i) by ring,
    show b * ((n - 1) * A j) = (n - 1) * (b * A j) by ring, mul_add a ((n - 1) * A i) (fam A B 1 i),
    mul_add b ((n - 1) * A j) (fam A B 1 j)]

theorem affine_le {a b : ℕ} {i j : Fin k} (hn : 1 ≤ n) (h : a * fam A B 1 i ≤ b * fam A B 1 j)
    (h' : a * A i ≤ b * A j) : a * fam A B n i ≤ b * fam A B n j := by
  rw [fam_eq hn i, fam_eq hn j]
  linarith [Nat.mul_le_mul_left (n - 1) h', show a * ((n - 1) * A i) = (n - 1) * (a * A i) by ring,
    show b * ((n - 1) * A j) = (n - 1) * (b * A j) by ring, mul_add a ((n - 1) * A i) (fam A B 1 i),
    mul_add b ((n - 1) * A j) (fam A B 1 j)]

/-- **Lemma 2.4.** -/
theorem AffineJump.jump {p q : Endpoint k} (h : AffineJump D A B p q) (hn : 1 ≤ n) :
    Jump D (fam A B n) p q :=
  ⟨h.1.1, h.1.2.1, affine_lt hn h.1.2.2.1 h.2.1, affine_lt hn h.1.2.2.2 h.2.2⟩

theorem EndGood.fam {p : Endpoint k} {m : Fin k → ℕ} (h : EndGood D (fam A B 1) p m)
    (h' : EndGood D A p m) (hn : 1 ≤ n) : EndGood D (fam A B n) p m := fun j =>
  ⟨affine_le hn (h j).1 (h' j).1, affine_le hn (h j).2 (h' j).2⟩

theorem AffineSpeeds.pos (h : AffineSpeeds A B) (hn : 1 ≤ n) (i : Fin k) : 0 < fam A B n i :=
  Nat.add_pos_left (Nat.mul_pos hn (h.1 i)) _

theorem AffineSpeeds.isSpeeds [NeZero k] (h : AffineSpeeds A B) (hn : 1 ≤ n) :
    IsSpeeds fun i => (fam A B n i : ℝ) := by
  refine ⟨Nat.cast_pos.mpr (h.pos hn 0), fun i j hij => Nat.cast_lt.mpr ?_⟩
  have := affine_lt (a := 1) (b := 1) (n := n) hn (by simpa using (h.2 i j hij).1)
    (by simpa using (h.2 i j hij).2)
  simpa only [one_mul] using this

/-- A chain and a good last endpoint for the whole family give the exact first arrival of every
member. -/
theorem isLeast_fam [NeZero k] (hA : AffineSpeeds A B) {l : List (Endpoint k)}
    (h : List.IsChain (AffineJump (k + 1) A B) ((0, 1) :: l)) {p : Endpoint k}
    (hp : ((0, 1) :: l).getLast (List.cons_ne_nil _ l) = p) (hu : 0 < p.2) {m : Fin k → ℕ}
    (hend : EndGood (k + 1) (fam A B 1) p m) (hend' : EndGood (k + 1) A p m) (hn : 1 ≤ n) :
    IsLeast (arrivals fun i => (fam A B n i : ℝ))
      (p.2 / (k + 1) * ((B 0 + A 0 * n) / (B p.1 + A p.1 * n))) := by
  convert isLeast_of_chain (hA.pos hn) (h.imp fun _ _ hj => hj.jump hn) hp hu (hend.fam hend' hn)
    using 1
  simp only [Endpoint.time, Paper3.fam]
  push_cast
  rw [div_mul_div_comm, mul_div_assoc']
  congr 1 <;> ring

/-- The limit of the first arrivals along the family is a lower bound for `S_k`, already over integer
speeds. -/
theorem le_SInt_of_fam [NeZero k] (hA : AffineSpeeds A B) {l : List (Endpoint k)}
    (h : List.IsChain (AffineJump (k + 1) A B) ((0, 1) :: l)) {p : Endpoint k}
    (hp : ((0, 1) :: l).getLast (List.cons_ne_nil _ l) = p) (hu : 0 < p.2) {m : Fin k → ℕ}
    (hend : EndGood (k + 1) (fam A B 1) p m) (hend' : EndGood (k + 1) A p m) :
    ((p.2 / (k + 1) * (A 0 / A p.1) : ℝ) : EReal) ≤ SInt k := by
  have hp' : (A p.1 : ℝ) ≠ 0 := by exact_mod_cast (hA.1 p.1).ne'
  have ht := (tendsto_add_mul_div_add_mul_atTop_nhds (B 0 : ℝ) (B p.1) (A 0) hp').const_mul
    ((p.2 : ℝ) / (k + 1))
  refine le_of_tendsto ((continuous_coe_real_ereal.tendsto _).comp ht) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Function.comp_apply, ← tau_eq_of_isLeast (isLeast_fam hA h hp hu hend hend' hn)]
  exact tau_le_SInt (hA.isSpeeds hn)

end Paper3
