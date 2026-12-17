module

public import Gain55.ScalarLocalEval

@[expose] public section

/-!
The functions of ScalarLocalEval in ordinary notation. A step with ends S₀ and S₁ treats both ends
alike, so each bound on Ω_p is the same function (names ending in N) at S₀ and at S₁.
-/

noncomputable section
namespace LonelyRunner.Gain55.ScalarLocal

/-- An upper bound on 10⁹ log(1+(B e/10¹⁸-1)/p) for P = 10⁹p. -/
def lineN (P B e : ℕ) : ℕ :=
  ((B*e-1000000000000000000)/P+1)*(6000000000+((B*e-1000000000000000000)/P+1))/
    (6000000000+4*((B*e-1000000000000000000)/P+1))+1

/-- Where the lines of index i and j cross, divided by s. -/
def crossU (i l j l' : ℕ) : ℕ := 16*(l'-l)/(j-i)+1

/-- The value at the crossing for the mass S. -/
def crossN (G S i l j l' : ℕ) : ℕ :=
  S*((G*(crossU i l j l'*crossU i l j l')/1000000000000000000+1)*S + 1000000*l -
    i*crossU i l j l'*62500)

/-- The value at the cap for the mass S. -/
def capN (G c S i l : ℕ) : ℕ :=
  (G*(c*c)/1000000000000000000+1)*1000000000000 + S*(1000000*l) - i*c*62500000000

/-- The largest value at the crossings after the line of index i and at the cap. -/
def tailN (G c P B S ic eic : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ
  | [], i, l, o =>
    max (max o (crossN G S i l ic (lineN P B eic))) (capN G c S ic (lineN P B eic))
  | t::m, i, l, o => tailN G c P B S ic eic m t.1 (lineN P B t.2)
      (max o (crossN G S i l t.1 (lineN P B t.2)))

/-- The cap at the first prime of a block. -/
def capB (r : Par) (b : Block) : ℕ := min (b.e1+r.j1) (b.e2+r.j2)

/-- An upper bound on γ α_p log p. -/
def powB (r : Par) (b : Block) : ℕ := r.g*capB r b*b.lg/1000000000000000000+1

/-- The index of the exponential below it. -/
def idxB (r : Par) (b : Block) : ℕ := 16*powB r b/1000000000

/-- An upper bound on p^(γ α_p). -/
def rootB (r : Par) (b : Block) : ℕ :=
  digitE r.X (idxB r b)*1000000000/(1000000000-(powB r b-idxB r b*62500000))+1

/-- An upper bound on B_p. -/
def baseB (r : Par) (b : Block) : ℕ :=
  1000000000+((rootB r b-1000000000)*1000000000/(b.P-rootB r b)+1)

/-- An upper bound on G_{p1}. -/
def priceB (r : Par) (b : Block) : ℕ := r.T+(r.g*(b.lg-r.lY)/1000000000+1)

/-- The other tilts of a block on a given step, with bounds on the exponentials. -/
def tiltsB (a ea A : ℕ) (b : Block) : (ℕ × ℕ) × List (ℕ × ℕ) :=
  if b.p ≤ A then ((a, ea), []) else ((b.i0, b.f0), b.pre)

/-- The bound on Ω_p in a block for the mass S. -/
def blockN (r : Par) (S K a ea A : ℕ) (b : Block) : ℕ :=
  tailN (priceB r b) (capB r b) b.P (baseB r b) S (b.J-K) (digitE r.X (b.J-K))
    (tiltsB a ea A b).2 (tiltsB a ea A b).1.1 (lineN b.P (baseB r b) (tiltsB a ea A b).1.2)
    (S*(1000000*lineN b.P (baseB r b) (tiltsB a ea A b).1.2))

/-- The sum of these bounds over the blocks above P_s. -/
def sumN (r : Par) (S K a ea A : ℕ) (tbl : List Block) : ℕ :=
  (tbl.map fun b => if b.q ≤ r.Ps then 0 else b.n*blockN r S K a ea A b).sum

/-! ### Agreement -/

private theorem force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

private theorem maxE_eq (o v : ℕ) : maxE o v = max o v := by
  unfold maxE
  rw [force_eq]
  by_cases h : o ≤ v
  · rw [Nat.ble_eq_true_of_le h, max_eq_right h]
  · have h' : Nat.ble o v = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [h', max_eq_left (not_le.mp h).le]

private theorem rec_min (a b : ℕ) :
    (Bool.rec (motive := fun _ => ℕ) b a (Nat.ble a b) : ℕ) = min a b := by
  by_cases h : a ≤ b
  · rw [Nat.ble_eq_true_of_le h, min_eq_left h]
  · have h' : Nat.ble a b = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact h
    rw [h', min_eq_right (not_le.mp h).le]

private theorem andE_spec {c b : Bool} (h : andE c b = true) : c = true ∧ b = true := by
  cases c
  · exact absurd h Bool.false_ne_true
  · exact ⟨rfl, h⟩

private theorem lineE_eq (P B e : ℕ) : lineE P B e = lineN P B e := by
  unfold lineE
  rw [force_eq]
  rfl

private theorem crossE_eq (G S₀ S₁ i l j l' o₀ o₁ : ℕ) (k : ℕ → ℕ → Bool) :
    crossE G S₀ S₁ i l j l' o₀ o₁ k =
      k (max o₀ (crossN G S₀ i l j l')) (max o₁ (crossN G S₁ i l j l')) := by
  unfold crossE
  simp only [force_eq, maxE_eq]
  rfl

private theorem capE_eq (G c S₀ S₁ i l o₀ o₁ : ℕ) (k : ℕ → ℕ → Bool) :
    capE G c S₀ S₁ i l o₀ o₁ k =
      k (max o₀ (capN G c S₀ i l)) (max o₁ (capN G c S₁ i l)) := by
  unfold capE
  simp only [force_eq, maxE_eq]
  rfl

private theorem tailE_eq (G c P B S₀ S₁ ic eic : ℕ) (k : ℕ → ℕ → Bool) (m : List (ℕ × ℕ)) :
    ∀ i l o₀ o₁, tailE G c P B S₀ S₁ ic eic k m i l o₀ o₁ =
      k (tailN G c P B S₀ ic eic m i l o₀) (tailN G c P B S₁ ic eic m i l o₁) := by
  induction m with
  | nil =>
    intro i l o₀ o₁
    refine (show _ = force (lineE P B eic) (fun l' => crossE G S₀ S₁ i l ic l' o₀ o₁
      fun o₀ o₁ => capE G c S₀ S₁ ic l' o₀ o₁ k) from rfl).trans ?_
    rw [force_eq, lineE_eq, crossE_eq, capE_eq]
    rfl
  | cons t m ih =>
    intro i l o₀ o₁
    refine (show _ = force (lineE P B t.2) (fun l' => crossE G S₀ S₁ i l t.1 l' o₀ o₁
      fun o₀ o₁ => tailE G c P B S₀ S₁ ic eic k m t.1 l' o₀ o₁) from rfl).trans ?_
    rw [force_eq, lineE_eq, crossE_eq]
    exact ih ..

/-- What the checker verifies on one block. -/
theorem blockE_spec {r : Par} {S₀ S₁ K a ea A : ℕ} {b : Block} {k : ℕ → ℕ → Bool}
    (h : blockE r S₀ S₁ K a ea A b k = true) : idxB r b ≤ 127 ∧ rootB r b < b.P ∧
      k (blockN r S₀ K a ea A b) (blockN r S₁ K a ea A b) = true := by
  unfold blockE at h
  simp only [force_eq, rec_min, lineE_eq, tailE_eq] at h
  obtain ⟨h₁, h⟩ := andE_spec h
  obtain ⟨h₂, h⟩ := andE_spec h
  refine ⟨Nat.le_of_ble_eq_true h₁, Nat.le_of_ble_eq_true h₂, ?_⟩
  unfold blockN tiltsB
  by_cases hA : b.p ≤ A
  · rw [Nat.ble_eq_true_of_le hA] at h
    rw [ite_eq_left hA]
    exact h
  · have h' : Nat.ble b.p A = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; exact hA
    rw [h'] at h
    rw [ite_eq_right hA]
    exact h

/-- What the checker verifies on a list of blocks. -/
theorem blocksE_spec {r : Par} {S₀ S₁ K a ea A : ℕ} {k : ℕ → ℕ → Bool} (tbl : List Block) :
    ∀ T₀ T₁, blocksE r S₀ S₁ K a ea A k tbl T₀ T₁ = true →
      (∀ b ∈ tbl, r.Ps < b.q → idxB r b ≤ 127 ∧ rootB r b < b.P) ∧
        k (T₀ + sumN r S₀ K a ea A tbl) (T₁ + sumN r S₁ K a ea A tbl) = true := by
  induction tbl with
  | nil => exact fun T₀ T₁ h => ⟨by simp, h⟩
  | cons b tbl ih =>
    intro T₀ T₁ h
    change (Bool.rec (motive := fun _ => Bool) _ _ (Nat.ble b.q r.Ps) : Bool) = true at h
    unfold sumN at ih ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
    by_cases hb : b.q ≤ r.Ps
    · rw [Nat.ble_eq_true_of_le hb] at h
      rw [ite_eq_left hb, ite_eq_left hb, zero_add, zero_add]
      obtain ⟨h₁, h₂⟩ := ih _ _ h
      refine ⟨fun d hd hq => ?_, h₂⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · omega
      · exact h₁ d hd hq
    · have h' : Nat.ble b.q r.Ps = false := by
        rw [← Bool.not_eq_true, Nat.ble_eq]; exact hb
      rw [h'] at h
      rw [ite_eq_right hb, ite_eq_right hb]
      obtain ⟨g₁, g₂, h⟩ := blockE_spec h
      rw [force_eq, force_eq] at h
      obtain ⟨h₁, h₂⟩ := ih _ _ h
      rw [← add_assoc, ← add_assoc]
      refine ⟨fun d hd hq => ?_, h₂⟩
      rcases List.mem_cons.mp hd with rfl | hd
      · exact ⟨g₁, g₂⟩
      · exact h₁ d hd hq

/-- The comparison at S, with the sum W over the blocks. -/
def FinalN (L C V U S W : ℕ) : Prop := (S*L+C)*1000000+W < (V+S*U)*1000000

/-- What the checker verifies on one step from S₀ to t.S. -/
structure StepOK (tbl : List Block) (r : Par) (Z R V U S₀ : ℕ) (t : Step) : Prop where
  K_le : t.K ≤ 45
  a_le : t.a ≤ 20
  log_le : logE 4096 Z ((S₀+t.S)/2) t.k = true
  blocks : ∀ b ∈ tbl, r.Ps < b.q → idxB r b ≤ 127 ∧ rootB r b < b.P
  left : FinalN (t.k*6931471808/40960+1) (((S₀+t.S)/2+R)*1000000000+17300000000000) V U S₀
    (sumN r S₀ t.K t.a (digitE r.X t.a) t.A tbl)
  right : FinalN (t.k*6931471808/40960+1) (((S₀+t.S)/2+R)*1000000000+17300000000000) V U t.S
    (sumN r t.S t.K t.a (digitE r.X t.a) t.A tbl)

/- The scale m is a variable here, since the kernel must not unfold a product with 10⁶. -/
private theorem finalE_aux {L C V U S W : ℕ} (m : ℕ)
    (h : Nat.ble (Nat.succ (Nat.add (Nat.mul (Nat.add (Nat.mul S L) C) m) W))
      (Nat.mul (Nat.add V (Nat.mul S U)) m) = true) : (S*L+C)*m+W < (V+S*U)*m :=
  Nat.le_of_ble_eq_true h

private theorem finalE_spec {L C V U S W : ℕ} (h : finalE L C V U S W = true) :
    FinalN L C V U S W := finalE_aux 1000000 h

private theorem bothE_spec {L C V U S₀ S₁ T₀ T₁ : ℕ} {k : ℕ → Bool}
    (h : bothE L C V U S₀ S₁ k T₀ T₁ = true) :
    FinalN L C V U S₀ T₀ ∧ FinalN L C V U S₁ T₁ ∧ k S₁ = true := by
  unfold bothE at h
  have h := andE_spec h
  have h' := andE_spec h.2
  exact ⟨finalE_spec h.1, finalE_spec h'.1, h'.2⟩

private theorem stepE_spec {tbl : List Block} {r : Par} {Z R V U S₀ : ℕ} {t : Step}
    {k : ℕ → Bool} (h : stepE tbl r Z R V U S₀ t k = true) :
    StepOK tbl r Z R V U S₀ t ∧ k t.S = true := by
  unfold stepE at h
  simp only [force_eq] at h
  have h := andE_spec h
  have h₁ := andE_spec h.1
  have h₂ := andE_spec h₁.2
  have h₃ := blocksE_spec _ _ _ h.2
  have h₄ := bothE_spec h₃.2
  rw [zero_add, zero_add] at h₄
  exact ⟨⟨Nat.le_of_ble_eq_true h₁.1, Nat.le_of_ble_eq_true h₂.1, h₂.2, h₃.1, h₄.1, h₄.2.1⟩,
    h₄.2.2⟩

/-- A property that holds on every verified step holds up to H. -/
theorem stepsE_spec {tbl : List Block} {r : Par} {Z R V U H : ℕ} {p : ℝ → Prop}
    (hp : ∀ S₀ t, StepOK tbl r Z R V U S₀ t → ∀ x ∈ Set.Icc (S₀:ℝ) t.S, p x)
    (l : List Step) : ∀ t S₀, stepsE tbl r Z R V U H (t::l) S₀ = true →
      ∀ x ∈ Set.Icc (S₀:ℝ) H, p x := by
  induction l with
  | nil =>
    intro t S₀ h x hx
    have h₁ := stepE_spec h
    have h₃ : (H:ℝ) ≤ t.S := by exact_mod_cast Nat.le_of_ble_eq_true h₁.2
    exact hp S₀ t h₁.1 x ⟨hx.1, hx.2.trans h₃⟩
  | cons u l ih =>
    intro t S₀ h x hx
    have h₁ := stepE_spec h
    rcases le_total x t.S with hS | hS
    · exact hp S₀ t h₁.1 x ⟨hx.1, hS⟩
    · exact ih u t.S h₁.2 x ⟨hS, hx.2⟩

/-- The parameters of a row in the units of the checker. -/
def parN (X g T J e Q : ℕ) : Par :=
  ⟨X, g, e*6931471803/640, T*1000000000, J*1000, J*2000, Q⟩

private theorem valsE_eq (X : ℕ) (tbl : List Block) (g : ℕ) (l : List Step)
    (T J e b lam Z R H S₀ Q : ℕ) : valsE X tbl g l T J e b lam Z R H S₀ Q =
      stepsE tbl (parN X g T J e Q) Z R (T*b*1000000000) ((1000+T*lam)*1000000) H l S₀ := by
  unfold valsE
  simp only [force_eq]
  rfl

/-- A property that holds on every verified step holds on the interval of a verified row. -/
theorem rowE_spec {X : ℕ} {tbl : List Block} {r : BoxRow} {g : ℕ} {l : List Step} {p : ℝ → Prop}
    (hl : l ≠ []) (h : rowE X tbl r g l = true)
    (hp : ∀ S₀ t, StepOK tbl (parN X g r.T r.jHi r.logY r.Ps) r.cert.1 r.cert.2
      (r.T*r.b0*1000000000) ((1000+r.T*r.lam)*1000000) S₀ t →
        ∀ x ∈ Set.Icc (S₀:ℝ) t.S, p x) :
    ∀ x ∈ Set.Icc (r.sLo:ℝ) r.sHi, p x := by
  unfold rowE at h
  rw [valsE_eq] at h
  cases l with
  | nil => exact absurd rfl hl
  | cons t l => exact stepsE_spec hp l t _ h

end LonelyRunner.Gain55.ScalarLocal
