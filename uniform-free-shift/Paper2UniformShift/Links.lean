module

public import Paper2UniformShift.Lifting
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-! # Residues modulo 17

Six speeds with at most two residues modulo 17 are gathered one residue class at a time. If there
are three residues or more, a unit-affine map and a permutation take the residues to one of 282
patterns. This is checked for the sorted lists that start with `0, 0, 1` (if a residue is repeated)
or are strictly increasing and start with `0, 1` (if not). -/

@[expose] public section

namespace Paper2

/-! ### At most two residues -/

section
variable {v : Fin 6 → ℤ} {A : Finset (Fin 6)} {a d : ℤ}

theorem gathered_of_two (hv : Function.Injective v) (had : ¬((17 : ℕ) : ℤ) ∣ a - d)
    (hA : ∀ i ∈ A, ((17 : ℕ) : ℤ) ∣ a - v i) (hD : ∀ i ∈ Aᶜ, ((17 : ℕ) : ℤ) ∣ d - v i)
    (h3 : 3 ≤ A.card) (h5 : A.card ≤ 5) (α : Fin 6 → Circ) :
    ∃ t c : Circ, ∀ i, ‖α i + v i • t - c‖ ≤ 9 / 34 := by
  have hp : Nat.Prime 17 := by norm_num
  have fin : ∀ (t z w : Circ) (ρ₁ ρ₂ : ℝ), ρ₁ ≤ 1 / 4 → ρ₂ ≤ 1 / 4 →
      (∀ i ∈ A, ‖α i + v i • t - z‖ ≤ ρ₁) → (∀ i ∈ Aᶜ, ‖α i + v i • t - w‖ ≤ ρ₂) →
      ∃ t c : Circ, ∀ i, ‖α i + v i • t - c‖ ≤ 9 / 34 := by
    intro t z w ρ₁ ρ₂ h1 h2 h6 h7
    obtain ⟨t', c, h8, h9⟩ := exists_join hp had t z w (ρ₁ := ρ₁) (ρ₂ := ρ₂) (R := 9 / 34)
      (by linarith) (by linarith) (by norm_num; linarith)
    refine ⟨t', c, fun i => ?_⟩
    by_cases hi : i ∈ A
    · exact h8 _ _ (hA i hi) (h6 i hi)
    · exact h9 _ _ (hD i (Finset.mem_compl.2 hi)) (h7 i (Finset.mem_compl.2 hi))
  have hcard : A.card + Aᶜ.card = 6 := by simp [A.card_add_card_compl]
  have emb : ∀ {k : ℕ} (h : A.card = k), ∀ i ∈ A, ∃ j, A.orderEmbOfFin h j = i := by
    intro k h i hi
    have : i ∈ Set.range (A.orderEmbOfFin h) := by rw [Finset.range_orderEmbOfFin]; exact hi
    exact this
  obtain h | h | h : A.card = 3 ∨ A.card = 4 ∨ A.card = 5 := by omega
  · obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.1 h
    obtain ⟨l, m, n, hlm, hln, hmn, hc⟩ := Finset.card_eq_three.1 
      (by omega : ({i, j, k} : Finset (Fin 6))ᶜ.card = 3)
    obtain ⟨t, z, w, ⟨h1, h2, h4⟩, h6, h7, h8⟩ := triple_triple α (hv.ne hij) (hv.ne hik)
      (hv.ne hjk) (hv.ne hlm) (hv.ne hln) (hv.ne hmn)
    refine fin t z w (1 / 4) (1 / 4) le_rfl le_rfl ?_ ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl | rfl) <;> assumption
    · rw [hc]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl | rfl) <;> assumption
  · obtain ⟨l, m, hlm, hc⟩ := Finset.card_eq_two.1 (by omega : Aᶜ.card = 2)
    obtain ⟨t, z, h1⟩ := gathers_four (v := v ∘ A.orderEmbOfFin h)
      (hv.comp (A.orderEmbOfFin h).injective) (α ∘ A.orderEmbOfFin h)
    obtain ⟨w, h2, h4⟩ := exists_mid_quarter (α l + v l • t) (α m + v m • t)
    refine fin t z w (3 / 16) (1 / 4) (by norm_num) le_rfl ?_ ?_
    · intro x hx; obtain ⟨j, rfl⟩ := emb h x hx; exact h1 j
    · rw [hc]; simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro x (rfl | rfl) <;> assumption
  · obtain ⟨l, hc⟩ := Finset.card_eq_one.1 (by omega : Aᶜ.card = 1)
    obtain ⟨t, z, h1⟩ := gathers_five (v := v ∘ A.orderEmbOfFin h)
      (hv.comp (A.orderEmbOfFin h).injective) (α ∘ A.orderEmbOfFin h)
    refine fin t z (α l + v l • t) (1 / 4) 0 le_rfl (by norm_num) ?_ ?_
    · intro x hx; obtain ⟨j, rfl⟩ := emb h x hx; exact h1 j
    · rw [hc]; simp only [Finset.mem_singleton]
      rintro x rfl; simp

/-- Six runners with exactly two residues modulo 17. -/
theorem gathers_two_residues (hv : Function.Injective v) {i₀ j₀ : Fin 6}
    (h0 : ¬(17 : ℤ) ∣ v i₀ - v j₀)
    (h : ∀ i, (17 : ℤ) ∣ v i₀ - v i ∨ (17 : ℤ) ∣ v j₀ - v i) : Gathers v (9 / 34) := by
  classical
  intro α
  set A := Finset.univ.filter fun i => (17 : ℤ) ∣ v i₀ - v i with hA
  have mA : ∀ i, i ∈ A ↔ (17 : ℤ) ∣ v i₀ - v i := fun i => by simp [hA]
  have hcard : A.card + Aᶜ.card = 6 := by simp [A.card_add_card_compl]
  have h1 : 0 < A.card := Finset.card_pos.2 ⟨i₀, (mA _).2 (by simp)⟩
  have h2 : 0 < Aᶜ.card := Finset.card_pos.2 ⟨j₀, by rw [Finset.mem_compl, mA]; exact h0⟩
  rcases le_or_gt 3 A.card with h3 | h3
  · exact gathered_of_two hv (a := v i₀) (d := v j₀) h0 (fun i hi => (mA i).1 hi)
      (fun i hi => (h i).resolve_left (by rwa [← mA, ← Finset.mem_compl])) h3 (by omega) α
  · refine gathered_of_two (A := Aᶜ) hv (a := v j₀) (d := v i₀) ?_
      (fun i hi => (h i).resolve_left (by rwa [← mA, ← Finset.mem_compl])) ?_ (by omega)
      (by omega) α
    · rw [← dvd_neg, neg_sub]; exact h0
    · rw [compl_compl]; exact fun i hi => (mA i).1 hi

end

/-! ### The patterns -/

/-- The pattern with the number `k` in the packed table `N`. -/
def cls (N k : ℕ) : List ℕ :=
  [Nat.land (Nat.shiftRight N (30 * k)) 31, Nat.land (Nat.shiftRight N (30 * k + 5)) 31,
    Nat.land (Nat.shiftRight N (30 * k + 10)) 31, Nat.land (Nat.shiftRight N (30 * k + 15)) 31,
    Nat.land (Nat.shiftRight N (30 * k + 20)) 31, Nat.land (Nat.shiftRight N (30 * k + 25)) 31]

/-- The code `u + 17 c + 289 k` says that `a ↦ u a + c` takes the residues `r` to the pattern `k`,
up to the order. -/
def linkOK (N K : ℕ) (r : List ℕ) (e : ℕ) : Bool :=
  Nat.blt (e / 289) K && Nat.blt 0 (e % 17) &&
    (r.map fun a => (e % 17 * a + e / 17 % 17) % 17).isPerm (cls N (e / 289))

/-- Thread a list of codes through a loop. -/
def each (f : ℕ → List ℕ → Option (List ℕ)) : List ℕ → List ℕ → Option (List ℕ)
  | [], cs => some cs
  | a :: as, cs => match f a cs with
    | none => none
    | some cs => each f as cs

/-- Check one code for every sorted extension of the list `r` by `n` residues from `lo` on. The
extensions are strictly increasing if `s = 1`. Lists with the entries `0` and `1` only are
skipped. -/
def scan (N K s : ℕ) : ℕ → ℕ → List ℕ → List ℕ → Option (List ℕ)
  | 0, _, r, cs => if ∀ a ∈ r, a ≤ 1 then some cs else match cs with
    | [] => none
    | e :: cs => if linkOK N K r e then some cs else none
  | n + 1, lo, r, cs => each (fun a => scan N K s n (a + s) (a :: r)) (List.range' lo (17 - lo)) cs

/-- The residues are linked to a pattern, or there are at most two of them. -/
def Linked (N K : ℕ) (r : List ℕ) : Prop :=
  (∀ x ∈ r, ∀ y ∈ r, ∀ z ∈ r, x = y ∨ x = z ∨ y = z) ∨
    ∃ k < K, ∃ u c : ℕ, u % 17 ≠ 0 ∧ (r.map fun a => (u * a + c) % 17).Perm (cls N k)

theorem Linked.perm {N K : ℕ} {r r' : List ℕ} (h : Linked N K r) (hr : r.Perm r') :
    Linked N K r' := by
  rcases h with h | ⟨k, hk, u, c, hu, h⟩
  · exact Or.inl fun x hx y hy z hz => h x (hr.mem_iff.2 hx) y (hr.mem_iff.2 hy) z (hr.mem_iff.2 hz)
  · exact Or.inr ⟨k, hk, u, c, hu, (hr.symm.map _).trans h⟩

theorem mod_inj {u : ℕ} (hu : u % 17 ≠ 0) (c : ℕ) {x y : ℕ} (hx : x < 17) (hy : y < 17)
    (h : (u * x + c) % 17 = (u * y + c) % 17) : x = y := by
  have h1 : (17 : ℤ) ∣ u * (x - y) := by
    have h2 : ((u * x + c : ℕ) : ℤ) % 17 = ((u * y + c : ℕ) : ℤ) % 17 := by exact_mod_cast h
    have h3 := Int.emod_emod_of_dvd
    have h4 : (17 : ℤ) ∣ ((u * x + c : ℕ) : ℤ) - ((u * y + c : ℕ) : ℤ) := by omega
    push_cast at h4
    have h5 : (u * x + c - (u * y + c) : ℤ) = u * (x - y) := by ring
    rwa [h5] at h4
  rcases (Int.Prime.dvd_mul' (by norm_num : Nat.Prime 17) h1) with h2 | h2
  · exact absurd (Nat.mod_eq_zero_of_dvd (by exact_mod_cast h2)) hu
  · obtain ⟨w, hw⟩ := h2; push_cast at hw; omega

theorem Linked.of_map {N K : ℕ} {r : List ℕ} (hr : ∀ a ∈ r, a < 17) {u c : ℕ} (hu : u % 17 ≠ 0)
    (h : Linked N K (r.map fun a => (u * a + c) % 17)) : Linked N K r := by
  rcases h with h | ⟨k, hk, u', c', hu', h⟩
  · refine Or.inl fun x hx y hy z hz => ?_
    rcases h _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem hz)
      with h | h | h
    · exact Or.inl (mod_inj hu c (hr x hx) (hr y hy) h)
    · exact Or.inr (Or.inl (mod_inj hu c (hr x hx) (hr z hz) h))
    · exact Or.inr (Or.inr (mod_inj hu c (hr y hy) (hr z hz) h))
  · refine Or.inr ⟨k, hk, u' * u, u' * c + c', ?_, ?_⟩
    · intro h1
      rcases (Nat.Prime.dvd_mul (by norm_num)).1 (Nat.dvd_of_mod_eq_zero h1) with h2 | h2
      · exact hu' (Nat.mod_eq_zero_of_dvd h2)
      · exact hu (Nat.mod_eq_zero_of_dvd h2)
    · rw [List.map_map] at h
      refine (List.Perm.of_eq (List.map_congr_left fun a _ => ?_)).trans h
      simp only [Function.comp_apply]
      rw [Nat.add_mod (u' * ((u * a + c) % 17)), Nat.mul_mod u' ((u * a + c) % 17), Nat.mod_mod,
        ← Nat.mul_mod, ← Nat.add_mod]
      congr 1; ring

theorem each_sound {f : ℕ → List ℕ → Option (List ℕ)} : ∀ {as cs cs' : List ℕ},
    each f as cs = some cs' → ∀ a ∈ as, ∃ d d', f a d = some d'
  | [], _, _, _ => by simp
  | a :: as, cs, cs', h => by
    rw [each] at h
    split at h
    · cases h
    · rename_i d hd
      exact List.forall_mem_cons.2 ⟨⟨_, _, hd⟩, each_sound h⟩

theorem scan_sound {N K s : ℕ} : ∀ (n lo : ℕ) (r cs cs' : List ℕ), scan N K s n lo r cs = some cs' →
    ∀ l : List ℕ, l.length = n → l.Pairwise (fun a b => a + s ≤ b) → (∀ a ∈ l, lo ≤ a ∧ a < 17) →
    Linked N K (r ++ l)
  | 0, lo, r, cs, cs', h, l, hl, _, _ => by
    rw [List.length_eq_zero_iff.1 hl, List.append_nil]
    rw [scan.eq_def] at h
    simp only at h
    split at h
    · rename_i h1
      refine Or.inl fun x hx y hy z hz => ?_
      have := h1 x hx; have := h1 y hy; have := h1 z hz
      omega
    · match cs, h with
      | [], h => cases h
      | e :: cs, h =>
        simp only at h
        split at h
        · rename_i h1
          simp only [linkOK, Bool.and_eq_true] at h1
          obtain ⟨⟨h1, h2⟩, h3⟩ := h1
          have h1 : e / 289 < K := Nat.blt_eq ▸ h1
          have h2 : 0 < e % 17 := Nat.blt_eq ▸ h2
          exact Or.inr ⟨_, h1, e % 17, e / 17 % 17, by omega, List.isPerm_iff.1 h3⟩
        · cases h
  | n + 1, lo, r, cs, cs', h, [], hl, _, _ => by simp at hl
  | n + 1, lo, r, cs, cs', h, a :: l, hl, hs, hb => by
    rw [scan] at h
    have h1 := hb a (by simp)
    obtain ⟨d, d', hd⟩ := each_sound h a (by rw [List.mem_range'_1]; omega)
    rw [List.pairwise_cons] at hs
    have h2 := scan_sound n (a + s) (a :: r) d d' hd l (by simpa using hl) hs.2
      fun b hb' => ⟨hs.1 b hb', (hb b (List.mem_cons_of_mem _ hb')).2⟩
    exact h2.perm (List.perm_middle (l₁ := r) (l₂ := l) (a := a)).symm

theorem exists_affine : ∀ a < 17, ∀ b < 17, a ≠ b → ∃ u < 17, ∃ c < 17, u % 17 ≠ 0 ∧
    (u * a + c) % 17 = 0 ∧ (u * b + c) % 17 = 1 := by decide +kernel

/-- If the two scans succeed, every list of six residues is linked to a pattern. -/
theorem linked_of_scan {N K : ℕ} {cs cs' ds ds' : List ℕ}
    (h1 : scan N K 0 3 0 [1, 0, 0] cs = some cs') (h2 : scan N K 1 4 2 [1, 0] ds = some ds')
    {r : List ℕ} (hr : r.length = 6) (hr17 : ∀ a ∈ r, a < 17) : Linked N K r := by
  by_cases hn : r.Nodup
  · match r, hr, hr17, hn with
    | a :: b :: r, hr, hr17, hn =>
      have ha := hr17 a (by simp); have hb := hr17 b (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn
      obtain ⟨u, -, c, -, hu, h3, h4⟩ := exists_affine a ha b hb hn.1.1
      refine Linked.of_map (c := c) hr17 hu ?_
      rw [List.map_cons, List.map_cons, h3, h4]
      set l := r.map fun a => (u * a + c) % 17 with hl
      have h5 := scan_sound _ _ _ _ _ h2 (l.insertionSort (· ≤ ·)) (by simp at hr; simp [hl, hr])
        (by
          have h6 : l.Nodup := by
            rw [hl]
            refine List.Nodup.map_on (fun x hx y hy h => mod_inj hu c ?_ ?_ h) hn.2.2
            · exact hr17 x (by simp [hx])
            · exact hr17 y (by simp [hy])
          have h7 := List.pairwise_insertionSort (· ≤ ·) l
          have h8 : (l.insertionSort (· ≤ ·)).Nodup := (List.perm_insertionSort _ l).nodup_iff.2 h6
          exact (h7.and h8).imp fun ⟨h9, h10⟩ => by omega)
        (by
          intro x hx
          rw [List.mem_insertionSort, hl, List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          have hy17 := hr17 y (by simp [hy])
          refine ⟨?_, Nat.mod_lt _ (by norm_num)⟩
          by_contra h6
          obtain h7 | h7 : (u * y + c) % 17 = 0 ∨ (u * y + c) % 17 = 1 := by omega
          · exact hn.1.2 (mod_inj hu c ha hy17 (h3.trans h7.symm) ▸ hy)
          · exact hn.2.1 (mod_inj hu c hb hy17 (h4.trans h7.symm) ▸ hy))
      refine h5.perm ((List.Perm.swap 0 1 _).trans ?_)
      exact ((List.perm_insertionSort _ l).cons 1).cons 0
  · by_cases hc : ∀ x ∈ r, ∀ y ∈ r, x = y
    · exact Or.inl fun x hx y hy z hz => Or.inl (hc x hx y hy)
    obtain ⟨a, ha⟩ : ∃ a, [a, a].Sublist r := by
      by_contra h3; push Not at h3
      exact hn (List.nodup_iff_sublist.2 h3)
    obtain ⟨r', hr'⟩ := ha.exists_perm_append
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ r, a ≠ b := by
      by_contra h3; push Not at h3
      exact hc fun x hx y hy => (h3 x hx).symm.trans (h3 y hy)
    have hb' : b ∈ r' := by
      have := hr'.mem_iff.1 hb
      simpa [hab.symm] using this
    have hr'' := List.perm_cons_erase hb'
    set r'' := r'.erase b
    have hp : r.Perm (a :: a :: b :: r'') := hr'.trans ((hr''.cons a).cons a)
    have hlen := hp.length_eq
    refine Linked.perm (r := a :: a :: b :: r'') ?_ hp.symm
    have h17 : ∀ x ∈ a :: a :: b :: r'', x < 17 := fun x hx => hr17 x (hp.mem_iff.2 hx)
    obtain ⟨u, -, c, -, hu, h3, h4⟩ := exists_affine a (h17 a (by simp)) b (h17 b (by simp)) hab
    refine Linked.of_map (c := c) h17 hu ?_
    rw [List.map_cons, List.map_cons, List.map_cons, h3, h4]
    set l := r''.map fun a => (u * a + c) % 17 with hl
    have h5 := scan_sound _ _ _ _ _ h1 (l.insertionSort (· ≤ ·))
      (by simp at hlen; simp [hl]; omega)
      ((List.pairwise_insertionSort (· ≤ ·) l).imp fun h => by omega)
      (by
        intro x hx
        rw [List.mem_insertionSort, hl, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact ⟨Nat.zero_le _, Nat.mod_lt _ (by norm_num)⟩)
    refine h5.perm ?_
    refine List.Perm.trans ?_ ((((List.perm_insertionSort (· ≤ ·) l).cons 1).cons 0).cons 0)
    exact (List.Perm.swap 0 1 _).trans ((List.Perm.swap 0 1 _).cons 0)

/-! ### The patterns modulo 17 -/

/-- Certificates for the patterns `k, k + 1, …`. -/
def batch (N : ℕ) : ℕ → List Cert → Bool
  | _, [] => true
  | k, c :: cs => chk 17 9 (cls N k) c && batch N (k + 1) cs

theorem batch_sound {N : ℕ} : ∀ {k : ℕ} {cs : List Cert}, batch N k cs = true →
    ∀ j, k ≤ j → j < k + cs.length → Kill 17 (cls N j)
  | _, [], _, j, h1, h2 => by simp at h2; omega
  | k, c :: cs, h, j, h1, h2 => by
    simp only [batch, Bool.and_eq_true] at h
    rcases h1.eq_or_lt with rfl | h3
    · exact kill_of_chk h.1 (by norm_num)
    · exact batch_sound h.2 j h3 (by simp at h2; omega)

theorem exists_perm_of_perm {n : ℕ} {f g : Fin n → ℕ} (h : (List.ofFn f).Perm (List.ofFn g)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, f (σ i) = g i := by
  have h1 : f ∘ Tuple.sort f = g ∘ Tuple.sort g := by
    apply List.ofFn_injective
    refine List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ => le_antisymm) ?_ ?_ ?_
    · exact List.pairwise_ofFn.2 fun i j hij => Tuple.monotone_sort f hij.le
    · exact List.pairwise_ofFn.2 fun i j hij => Tuple.monotone_sort g hij.le
    · exact ((Tuple.sort f).ofFn_comp_perm f).trans (h.trans ((Tuple.sort g).ofFn_comp_perm g).symm)
  refine ⟨(Tuple.sort g).symm.trans (Tuple.sort f), fun i => ?_⟩
  have := congrFun h1 ((Tuple.sort g).symm i)
  simpa using this

end Paper2
