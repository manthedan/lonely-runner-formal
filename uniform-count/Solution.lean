module

public import UniformCount

public section
namespace UniformCount

/-- Theorem 2. The cutoff depends only on ε, uniformly in m, q and the extension. -/
theorem kernel_sums_exact_sequence (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, 1 ≤ m → CountAt n m ε :=
  count_asymptotic projectionInput.exclusion ε hε

/-- Theorem 1. The additive error is uniform over every positive cofactor q. -/
theorem davenport_uniform_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ q : ℕ, 1 ≤ q →
      (n : ℝ) * q + 2 * n - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ≤ (n : ℝ) * q + 2*n - 2 + ε*n :=
  uniform_davenport projectionInput.exclusion ε hε

theorem kernel_sums_sharp (n q m : ℕ) (hn : 0 < n) (hm : 1 ≤ m) (hmq : m ≤ q) :
    ∃ (ι : ZMod q →+ ZMod n × ZMod n × ZMod (n*q))
      (π : ZMod n × ZMod n × ZMod (n*q) →+ ZMod n × ZMod n × ZMod n)
      (a : Fin ((m+2)*n-3) → ZMod n × ZMod n × ZMod (n*q)),
      Function.Injective ι ∧ Function.Surjective π ∧ π.ker = ι.range ∧
      (∀ j : ℕ, ι j = (0, 0, ↑(n*j))) ∧
      (∀ x, π x = (x.1, x.2.1, (x.2.2.val : ZMod n))) ∧ ¬ HasNonemptyZeroSum a ∧
      (∀ c : ZMod q, (∃ s : Finset (Fin ((m+2)*n-3)), s.Nonempty ∧
        ∑ i ∈ s, a i = ι c) ↔ 0 < c.val ∧ c.val < m) :=
  sharp n q m hn hm hmq

theorem davenport_lower (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    (n : ℝ) * q + 2 * n - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) :=
  real_lower n q hn hq

theorem davenport_prime_powers (p k j : ℕ) (hp : p.Prime) :
    let n := p^k
    let q := p^j
    (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) = (n : ℝ) * q + 2*n - 2 :=
  equal_powers p k j hp

theorem short_vector_zero (n r : ℕ) (hn : 0 < n) (hr : 2 * 10^114 * n ≤ r)
    (a : Fin r → ZMod n × ZMod n × ZMod n) :
    ∃ s : Finset (Fin r), s.card = n ∧ ∑ i ∈ s, a i = 0 :=
  short_zero n r hn hr a

theorem kernel_sums_linear (n q m : ℕ) (hn : 0 < n) (hm : 1 ≤ m) (hmq : m ≤ q)
    (G : Type) [AddCommGroup G] [Finite G]
    (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n)
    (hi : Function.Injective ι) (hs : Function.Surjective π) (he : π.ker = ι.range)
    (r : ℕ) (a : Fin r → G) (hr : (m - 1 + 2 * 10^114) * n ≤ r) :
    HasNonemptyZeroSum a ∨
      ∃ A : Finset (ZMod q), m ≤ A.card ∧
        ∀ c ∈ A, ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c :=
  linear_count n q m hn hm hmq G ι π hi hs he r a hr

theorem davenport_linear (n q : ℕ) (hn : 0 < n) (hq : 0 < q) :
    davenport (ZMod n × ZMod n × ZMod (n*q)) ≤ (q - 1 + 2 * 10^114) * n :=
  linear_upper n q hn hq

theorem kernel_sums_one (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, CountAt n 1 ε :=
  one_asymptotic ε hε

theorem davenport_shared_power (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℕ, ∀ (p k j n : ℕ), p.Prime → D ≤ p^k → 0 < n → p^k ∣ n →
      let q := p^j
      (n : ℝ) * q + 2*n - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod (n*q)) : ℝ) ≤
        (n : ℝ) * q + 2*n - 2 + ε*n :=
  shared_power ε hε

theorem davenport_cube (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 3 * (n : ℝ) - 2 ≤ (davenport (ZMod n × ZMod n × ZMod n) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod n) : ℝ) ≤ 3 * (n : ℝ) - 2 + ε*n :=
  cube_asymptotic ε hε

theorem kernel_sums_prime_kernel {p n r m : ℕ} (hp : p.Prime) (k : ℕ) (hn : n = p^k)
    {G : Type} [AddCommGroup G] (ι : ZMod p →+ G)
    (π : G →+ ZMod n × ZMod n × ZMod n) (hs : Function.Surjective π)
    (he : π.ker = ι.range) (a : Fin r → G) (hr : (m+2)*n ≤ r+2) :
    HasNonemptyZeroSum a ∨
      ∃ A : Finset (ZMod p), m ≤ A.card ∧
        ∀ c ∈ A, ∃ s : Finset (Fin r), s.Nonempty ∧ ∑ i ∈ s, a i = ι c :=
  prime_count hp k hn ι π hs he a hr

theorem exchange_growth {G : Type} [AddCommGroup G] {m : ℕ} (hm : 1 ≤ m)
    (a : Fin m → G) (ha : ∀ i, (m - 1).factorial • a i ≠ 0)
    (z : G) (A : Finset G) (hA : ∀ s : Finset (Fin m), z + ∑ i ∈ s, a i ∈ A) :
    m ≤ A.card :=
  shift_growth hm a ha z A hA

theorem exchange_exponent {G V : Type} [AddCommGroup G] [AddCommGroup V]
    (π : G →+ V) (S : Set G) (f g h : V → G) (b n : ℕ)
    (hp : ∀ v, f v + g (-v) = 0 ∧ f v + h (-v) = 0 ∧ g v + h (-v) = 0)
    (ht : ∀ v w, f v + g w + h (-(v+w)) = 0)
    (hs : ∀ x ∈ S, b • x + f (-π x) = 0 ∨ b • x + g (-π x) = 0 ∨ b • x + h (-π x) = 0)
    (hn : ∀ v : V, n • v = 0) :
    ∀ x ∈ AddSubgroup.closure S, (π x = 0 → b • x = 0) ∧ (b*n) • x = 0 :=
  section_exponent π S f g h b n hp ht hs hn

theorem plane_disjoint {I : Type} {b c l : ℕ} (hb : 0 < b) (hc : 0 < c) (hbc : b ∣ c) (hl : 1 ≤ l)
    (a : I → ZMod b × ZMod c) (S : Finset I) (hs : b + l*c ≤ S.card+1) : Packs a S l :=
  plane_packs hb hc hbc hl a S hs

theorem box_disjoint {I : Type} {a b c l : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ∣ b) (hbc : b ∣ c) (hl : 1 ≤ l)
    (v : I → ZMod a × ZMod b × ZMod c) (S : Finset I)
    (hs : 2 * 10^114 * (a-1) + 1 + b + l*c ≤ S.card + 2*a) :
    Packs v S l :=
  box_packs ha hb hc hab hbc hl v S hs

theorem first_vector_projection (m L : ℕ) (hm : 1 ≤ m) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p e : ℕ, p.Prime → B ≤ p^e →
      let n := p^e
      ∀ r : ℕ, (m+2)*n ≤ r → ∀ v : Fin r → ZMod n × ZMod n × ZMod n,
      (∀ t : Finset (Fin r), t.Nonempty → ∑ i ∈ t, v i = 0 → n < t.card) →
      ¬ Packs v Finset.univ m →
      ∃ S : Finset (Fin r), L*(r-S.card) ≤ r ∧
        ∃ f : ZMod n × ZMod n × ZMod n →+ ZMod n, n ≤ B * Nat.card f.range ∧
          ∀ i ∈ S, ∃ t : ℤ, f (v i) = t ∧ t.natAbs ≤ B :=
  first_projection m L hm

theorem second_vector_projection (m L : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℕ, 2 ≤ B ∧ ∀ p e : ℕ, p.Prime → B ≤ p^e →
      let n := p^e
      ∀ r : ℕ, (m+2+ε)*n < (r : ℝ) → ∀ v : Fin r → ZMod n × ZMod n × ZMod n,
      (∀ t : Finset (Fin r), t.Nonempty → ∑ i ∈ t, v i = 0 → (1+ε/2)*n < (t.card : ℝ)) →
      ¬ Packs v Finset.univ m →
      ∃ S : Finset (Fin r), L*(r-S.card) ≤ n ∧
        ∃ f g : ZMod n × ZMod n × ZMod n →+ ZMod n, Nat.card (f.prod g).ker ≤ B*n ∧
          ∀ i ∈ S, ∃ x y : ℤ, f (v i) = x ∧ g (v i) = y ∧ x.natAbs ≤ B ∧ y.natAbs ≤ B :=
  second_projection m L hm ε hε

theorem class_lift_concentration {I G V : Type} [DecidableEq I] [AddCommGroup G] [AddCommGroup V]
    {m q : ℕ} (hm : 1 ≤ m) (a : I → G) {ι : ZMod q →+ G} (π : G →+ V)
    (he : π.ker = ι.range) (A : Finset (ZMod q)) (hA : A.card < m)
    (ha : ∀ t : Finset I, t.Nonempty → ∀ c, ∑ i ∈ t, a i = ι c → c ∈ A)
    (C : Finset I) (v : V) (hv : ∀ i ∈ C, π (a i) = v)
    (s : Finset I) (hs : ∑ i ∈ s, π (a i) = 0)
    (hl : m < (s ∩ C).card) (hr : (s ∩ C).card + m ≤ C.card) :
    ∃ W ⊆ C, C.card ≤ W.card + 2*m ∧
      ∀ i ∈ W, ∀ j ∈ W, (m-1).factorial • a i = (m-1).factorial • a j :=
  lift_concentration hm a π he A hA ha C v hv s hs hl hr

theorem supported_selection_line {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
    (v : I → ℤ) (w : I → ℝ) (c : I → G)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, 0 < w i)
    (hgen : ∃ e : I → ℤ, ∑ i, e i * v i = 1)
    {m : ℕ} (hm : (m : ℝ) < ∑ i, w i)
    (A : Finset G) (h0 : 0 ∉ A)
    (ha : ∀ (t : I → ℝ) (z : I → ℤ), (∀ i, 0 < t i ∧ t i < w i) →
      ∑ i, t i * (v i : ℝ) = ↑(∑ i, z i * v i) → ∑ i, z i • c i ∈ A) :
    m ≤ A.card :=
  supported_line v w c hv hw hgen hm A h0 ha

theorem translated_planar_long {G : Type} [AddCommGroup G] [Finite G]
    {I J : Type} [Fintype I] [Fintype J]
    (v : I → ℤ) (w : I → ℝ) (x y : J → ℤ) (u : J → ℝ)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, 0 < w i) (hy : ∀ j, y j ≠ 0) (hu : ∀ j, 0 < u j)
    (c d : G) (hgen : ∀ g : G, ∃ i j : ℤ, i • c + j • d = g)
    {m : ℕ} (hl : (addOrderOf c : ℝ) < ∑ i, w i) (hm : (m : ℝ) < ∑ j, u j)
    (z₁ z₂ : ℝ) (A : Finset G)
    (ha : ∀ (s : I → ℝ) (t : J → ℝ), (∀ i, 0 < s i ∧ s i < w i) →
      (∀ j, 0 < t j ∧ t j < u j) → ∀ i j : ℤ,
      z₁ + (∑ k, s k * (v k : ℝ)) + (∑ k, t k * (x k : ℝ)) = i →
      z₂ + (∑ k, t k * (y k : ℝ)) = j → i • c + j • d ∈ A) :
    min (m * addOrderOf c) (Nat.card G) ≤ A.card :=
  translated_plane_long v w x y u hv hw hy hu c d hgen hl hm z₁ z₂ A ha

theorem horizontal_packets {I J P G W : Type} [DecidableEq P] [Fintype I] [Fintype J]
    [AddCommGroup G] [AddCommGroup W] {p k n B D : ℕ} (hp : p.Prime) (hn : n = p^k)
    {η : ℝ} (hη : 0 < η) (hD : (2 * 10^114 + 1 : ℝ) ≤ η * D) (hb : D^2 * B ≤ n)
    (a : P → G) (π : G →+ ZMod n × ZMod n × ZMod n) (q : G →+ W)
    (hsmall : Nat.card (q.ker.map π) ≤ B*n) (hinj : ∀ x ∈ q.ker, π x = 0 → x = 0)
    (C : Option (I ⊕ J) → Finset P) (hd : Pairwise (Function.onFun Disjoint C))
    (u : W) (x : I → ℕ) (y : J → ℕ) (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j)
    (hz : ∀ t ∈ C none, q (a t) = 0)
    (hpos : ∀ i, ∀ t ∈ C (some (.inl i)), q (a t) = x i • u)
    (hneg : ∀ j, ∀ t ∈ C (some (.inr j)), q (a t) = -(y j • u))
    (K R : ℝ) (s : I → ℝ) (t : J → ℝ) (hK : 0 ≤ K) (hR : 0 < R)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, 0 ≤ t j)
    (h0 : (n:ℝ)*K ≤ (C none).card)
    (hs' : ∀ i, (n:ℝ)*s i ≤ (C (some (.inl i))).card)
    (ht' : ∀ j, (n:ℝ)*t j ≤ (C (some (.inr j))).card)
    (hU : ∑ i, s i * x i ≤ R) (hV : ∑ j, t j * y j ≤ R)
    (hmass : (1+η)*n + (Fintype.card I : ℝ)*Fintype.card J + 1 <
      (n:ℝ)*(K + (∑ i, s i)*(∑ j, t j)/R)) :
    ∃ T ⊆ Finset.univ.biUnion C, T.Nonempty ∧ ∑ z ∈ T, a z = 0 :=
  horizontal hp hn hη hD hb a π q hsmall hinj C hd u x y hx hy hz hpos hneg K R s t hK hR
    hs ht h0 hs' ht' hU hV hmass

theorem third_projection_split (m L B : ℕ) (hm : 1 ≤ m) (hL : 4 ≤ L) :
    ∃ M N : ℕ, ∀ (p k : ℕ), p.Prime → N ≤ p^k →
      let n := p^k
      ∀ (q : ℕ) (G : Type) [AddCommGroup G] [Finite G]
        (ι : ZMod q →+ G) (π : G →+ ZMod n × ZMod n × ZMod n), π.ker = ι.range →
      ∀ (r : ℕ) (a : Fin r → G), (m+2)*n ≤ r →
      (∀ T : Finset (Fin r), T.Nonempty → ∑ i ∈ T, π (a i) = 0 → n < T.card) →
      ∀ A : Finset (ZMod q), A.card < m → 0 ∉ A →
      (∀ T : Finset (Fin r), T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ S : Finset (Fin r), L*(r-S.card) ≤ n →
      ∀ F : ZMod n × ZMod n × ZMod n →+ ZMod n × ZMod n, Nat.card F.ker ≤ B*n →
      (∀ i ∈ S, ∃ x y : ℤ, F (π (a i)) = ((x : ZMod n), (y : ZMod n)) ∧
        x.natAbs ≤ B ∧ y.natAbs ≤ B) →
      ∃ U ⊆ S, L*(r-U.card) ≤ 2*n ∧
        ((∃ l : ZMod n × ZMod n × ZMod n →+ ZMod n, Nat.card (F.prod l).ker ≤ M ∧
          ∀ i ∈ U, ∃ z : ℤ, l (π (a i)) = z ∧ z.natAbs ≤ M) ∨
          PlanarData L B a ι π A U F) :=
  third_split m L B hm hL

theorem supported_moment_separation {I J : Type} [Fintype I] [Fintype J]
    (y : I → J → ℤ) (w : I → ℝ)
    (P : MvPolynomial J ℤ) (h0 : MvPolynomial.eval 0 P ≠ 0)
    (hm : (Fintype.card J:ℝ) + P.totalDegree < ∑ i, w i) :
    ∃ S : Finset I, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧
      (∀ j, ∑ i : S, t i * y i j = ↑(∑ i : S, z i * y i j : ℤ)) ∧
      MvPolynomial.eval (fun j => ∑ i : S, z i * y i j) P ≠ 0 :=
  Columns.supported_moment y w P h0 hm

theorem supported_selection_one : Columns.Selection 1 :=
  Columns.selection_one

theorem seven_parities {I : Type} [Fintype I] {y : I → (Fin 3 → ℤ)} {w : I → ℝ}
    (hw : ∀ i, 0 < w i) {L : ℝ} (hL : 6 ≤ L)
    (hmass : L < ∑ i, w i)
    (expensive : ∀ t : I → ℝ, (∀ i, 0 ≤ t i ∧ t i < w i) → 0 < ∑ i, t i →
      ∀ x : (Fin 3 → ℤ), (∀ j, ∑ i, t i * y i j = (x j : ℝ)) → 1 < ∑ i, t i) :
    let parity (x : Fin 3 → ℤ) : Fin 3 → ZMod 2 := fun j => x j
    L < 7 ∧ ∃ (E : Finset (Fin 3 → ℤ)) (u : E → ℝ), E.card = 7 ∧
      (∀ x ∈ E, parity x ≠ 0) ∧ Set.InjOn parity E ∧
      (∀ i, 0 < u i ∧ u i < 1) ∧ L < ∑ i, u i ∧
      ∀ t : E → ℝ, (∀ j, 0 ≤ t j ∧ t j ≤ u j) → 0 < ∑ j, t j →
        ∃ s : I → ℝ, (∀ i, 0 ≤ s i ∧ s i < w i) ∧ 0 < ∑ i, s i ∧ (∑ i, s i) ≤ ∑ j, t j ∧
          ∀ k, ∑ i, s i * y i k = ∑ j, t j * j.val k :=
  Columns.parity_compression hw hL hmass expensive

theorem translated_planar_short_runs {G : Type} [AddCommGroup G]
    {I J : Type} [Fintype I] [Fintype J]
    (v : I → ℤ) (w : I → ℝ) (x y : J → ℤ) (u : J → ℝ)
    (hv : ∀ i, v i ≠ 0) (hw : ∀ i, 0 < w i) (hy : ∀ j, y j ≠ 0) (hu : ∀ j, 0 < u j)
    (c d : G) {m n : ℕ} (hn : (n : ℝ) < ∑ i, w i) (hm : (m : ℝ) < ∑ j, u j)
    (z₁ z₂ : ℝ) (A : Finset G)
    (ha : ∀ (s : I → ℝ) (t : J → ℝ), (∀ i, 0 < s i ∧ s i < w i) →
      (∀ j, 0 < t j ∧ t j < u j) → ∀ i j : ℤ,
      z₁ + (∑ k, s k * (v k : ℝ)) + (∑ k, t k * (x k : ℝ)) = i →
      z₂ + (∑ k, t k * (y k : ℝ)) = j → i • c + j • d ∈ A) :
    min m (addOrderOf (QuotientAddGroup.mk' (AddSubgroup.zmultiples c) d)) *
      min n (addOrderOf c) ≤ A.card :=
  translated_plane_short v w x y u hv hw hy hu c d hn hm z₁ z₂ A ha

theorem moving_lattice_bound {I G : Type} [Fintype I] [AddCommGroup G] [Finite G]
    (v : I → ℤ × ℤ) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (χ : ℤ × ℤ →+ G) (A : Finset G) (h0 : 0 ∉ A)
    (σ : ℝ) (hσ : 0 < σ) (hs : σ < 1/2)
    (hoff : ∀ e : (ℤ × ℤ) ≃+ (ℤ × ℤ), ∃ m : ℕ, A.card < m*addOrderOf (χ (e.symm (0,1))) ∧
      (m:ℝ) < (1-2*σ) * ∑ k ∈ Finset.univ.filter (fun k => (e (v k)).1 ≠ 0), w k)
    (ha : ∀ t : I → ℝ, (∀ i, σ/2*w i ≤ t i ∧ t i ≤ (1-σ/2)*w i) →
      ∀ u : ℤ × ℤ, (∑ k, t k * (v k).1) = u.1 →
        (∑ k, t k * (v k).2) = u.2 → χ u ∈ A) :
    ∃ e : (ℤ × ℤ) ≃+ (ℤ × ℤ), σ * (∑ i, w i * (|((e (v i)).1 : ℝ)| + |((e (v i)).2 : ℝ)|)) ≤
      8*(A.card+1:ℝ) :=
  Width.normalize v w hw χ A h0 σ hσ hs hoff ha

theorem supported_selection_plane {I : Type} [Fintype I] {q : ℕ}
    (v : I → Fin 2 → ℤ) (w : I → ℝ) (c : I → ZMod q) (A : Finset (ZMod q)) (h0 : 0 ∉ A)
    (hw : ∀ i, 0 < w i) (hm : 2+(A.card:ℝ) < ∑ i, w i) :
    ∃ S : Finset I, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧
      (∀ j, ∑ i : S, t i * v i j = ↑(∑ i : S, z i * v i j : ℤ)) ∧
      (∑ i : S, z i • c i) ∉ A :=
  Columns.supported_plane v w c A h0 hw hm

theorem supported_short_site {I : Type} [Fintype I] (y : I → (Fin 3 → ℤ)) (w : I → ℝ)
    (hw : ∀ i, 0 < w i) (hm : 8 < ∑ i, w i) (δ : ℝ) (hδ : 0 < δ) :
    ∃ S : Finset I, S.Nonempty ∧ ∃ (z : S → ℤ) (t : S → ℝ),
      (∀ i, 0 < t i ∧ t i < w i) ∧ (∑ i, t i) < 1+δ ∧
      ∀ j, ∑ i : S, t i * y i j = ↑(∑ i : S, z i * y i j : ℤ) :=
  Columns.small_supported_site y w hw hm δ hδ

theorem global_selection_prime {I : Type} [Fintype I] {p r : ℕ} (hp : p.Prime)
    (y : I → Fin r → ℤ) (w : I → ℝ) (hw : ∀ i, 0 < w i) (c : I → ZMod p)
    (A : Finset (ZMod p)) (h0 : 0 ∉ A) (hm : (r:ℝ)+A.card < ∑ i, w i) :
    ∃ (k : ℕ) (u : I → ℕ) (z : I → ℤ), (∀ i, (u i:ℝ) < (p^k:ℕ)*w i) ∧ 0 < ∑ i, u i ∧
      (∑ i, (u i:ℤ) • y i) = (p^k:ℕ) • (∑ i, z i • y i) ∧ (∑ i, z i • c i) ∉ A :=
  Columns.prime_lattice_site hp y w hw c A h0 hm

theorem supported_selection_two : Columns.Selection 2 :=
  Columns.selection_two

theorem plane_case_two : PlaneCase 2 :=
  plane_two

theorem kernel_sums_two (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, CountAt n 2 ε :=
  two_asymptotic ε hε

theorem davenport_cofactor_two (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, 4 * (n:ℝ) - 2 ≤ (davenport (ZMod n × ZMod n × ZMod (n*2)) : ℝ) ∧
      (davenport (ZMod n × ZMod n × ZMod (n*2)) : ℝ) ≤ 4*n - 2 + ε*n :=
  double_asymptotic ε hε

theorem supported_selection {m : ℕ} (hm : 1 ≤ m) : Columns.Selection m :=
  Columns.selection hm

theorem planar_exclusion {m : ℕ} (hm : 2 ≤ m) : PlanarCase m :=
  planar_case hm

theorem plane_case_large {m : ℕ} (hm : 6 ≤ m) : PlaneCase m :=
  plane_large hm

theorem plane_case {m : ℕ} (hm : 1 ≤ m) : PlaneCase m :=
  plane_exclusion hm

theorem full_rank {m : ℕ} (hm : 1 ≤ m)
    (ε : ℝ) (hε : 0 < ε) (B X : ℕ) (hB : 0 < B) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (P G V W : Type) [DecidableEq P] [AddCommGroup G] [Finite G]
      [AddCommGroup V] [Finite V] [AddCommGroup W] (q : ℕ), m ≤ q →
      ∀ (a : P → G) (ι : ZMod q →+ G) (π : G →+ V),
      Function.Injective ι → π.ker = ι.range → (∀ v : V, n • v = 0) →
      ∀ A : Finset (ZMod q), A.card < m → 0 ∉ A →
      (∀ T : Finset P, T.Nonempty → ∀ c, ∑ i ∈ T, a i = ι c → c ∈ A) →
      ∀ S : Finset P, (m+2+ε)*n < (S.card:ℝ) → S.card ≤ X*n →
      ∀ (F : V →+ W) (l : (Fin 3 → ℤ) →+ W), Nat.card F.ker ≤ B →
      (∀ i ∈ S, ∃ y : Fin 3 → ℤ, F (π (a i)) = l y ∧ ∀ j, (y j).natAbs ≤ B) → False :=
  Columns.full_transfer hm (Columns.selection hm) ε hε B X hB

end UniformCount
