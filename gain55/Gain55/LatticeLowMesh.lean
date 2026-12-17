module

public import Gain55.LatticeLowTransport
public import Gain55.LatticeLowTreeCert

@[expose] public section

/-!
The certificate of `LatticeLowTreeCert` applied to (20a). At one size m the points are the
integers up to 4N/3. They are counted exactly in each block and each class modulo six. For all
scales N ≥ R₀ together the points are the cells of the transport in `LatticeLowTransport`.
-/

open Finset
noncomputable section
namespace LonelyRunner.Gain55

/-! ### The entries -/

/-- The class of an integer, 0 for 1, 5 modulo six, 1 for 2, 4, 2 for 3 and 3 for 0. -/
def meshClass (u : ℕ) : ℕ := (if u%3 = 0 then 2 else 0) + (if u%2 = 0 then 1 else 0)

theorem meshClass_lt (u : ℕ) : meshClass u < 4 := by unfold meshClass; split_ifs <;> omega

theorem meshClass_mod (u : ℕ) : meshClass (u%6) = meshClass u := by
  unfold meshClass
  rw [Nat.mod_mod_of_dvd _ (by norm_num), Nat.mod_mod_of_dvd _ (by norm_num)]

private theorem meshClass_three (u i : ℕ) : 2 ≤ (4*i+meshClass u)%4 ↔ u%3 = 0 := by
  unfold meshClass; split_ifs <;> omega

private theorem meshClass_two (u i : ℕ) : (4*i+meshClass u)%2 = 1 ↔ u%2 = 0 := by
  unfold meshClass; split_ifs <;> omega

theorem TreeMesh.hi_eq (M : TreeMesh) (i : ℕ) : M.hi i = min ((i+1)*M.b) M.k := by
  rw [TreeMesh.hi, treeForce_eq, treeIf_eq, min_def]
  simp only [Nat.ble_eq]
  rfl

/-- The entries of the matrix bound the kernel at all integers of two blocks. -/
theorem mesh_entry_le (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001) (M : TreeMesh)
    (hq : 0 < M.q) (hk : 3*M.k ≤ 4*M.q) {N : ℝ} (hN : 0 < N) {u w i j : ℕ} (hu : 0 < u)
    (hw : 0 < w) (hu' : (u:ℝ) ≤ 4*N/3) (hw' : (w:ℝ) ≤ 4*N/3)
    (hi : (u:ℝ)*(M.q/N) ∈ Set.Icc (M.lo i : ℝ) (M.hi i))
    (hj : (w:ℝ)*(M.q/N) ∈ Set.Icc (M.lo j : ℝ) (M.hi j)) :
    100000*kernelKPlus auxF (pairingX N u w) (pairingY N u w) ≤
      M.entry (4*i+meshClass u) (4*j+meshClass w) := by
  have hq' : (0:ℝ) < M.q := by exact_mod_cast hq
  rcases low_pair_cases hN hu hw hu' hw' with h|⟨hg, h₃, -, -⟩
  · rw [h, mul_zero]; exact Nat.cast_nonneg _
  have hd : 0 < lowDivisor u w := hg ▸ Nat.gcd_pos_of_pos_left w hu
  have hd' : (0:ℝ) < lowDivisor u w := by exact_mod_cast hd
  have d₁ : (4*i+meshClass u)/4 = i := by have := meshClass_lt u; omega
  have d₂ : (4*j+meshClass w)/4 = j := by have := meshClass_lt w; omega
  have e₁ : M.entry (4*i+meshClass u) (4*j+meshClass w) =
      treeKernel (M.lo i) (M.hi i) (M.lo j) (M.hi j) (lowDivisor u w*M.q) := by
    simp only [TreeMesh.entry, meshClass_three, meshClass_two, d₁, d₂, lowDivisor]
    rw [ite_eq_right h₃]
    split_ifs <;> simp
  have e (c : ℕ) : (c:ℝ)/(N*u.gcd w) = c*(M.q/N)/((lowDivisor u w*M.q : ℕ):ℝ) := by
    rw [hg]; push_cast; field_simp
  have hq₂ : M.q ≤ lowDivisor u w*M.q := Nat.le_mul_of_pos_left _ hd
  have hh (i : ℕ) : 3*M.hi i ≤ 4*M.q := by
    have := min_le_right ((i+1)*M.b) M.k
    rw [M.hi_eq]; omega
  have hl {c : ℝ} {i : ℕ} (h : c ∈ Set.Icc (M.lo i : ℝ) (M.hi i)) : M.lo i ≤ M.hi i := by
    exact_mod_cast h.1.trans h.2
  have h₁ := hl hi
  have h₂ := hl hj
  have h₃ := hh i
  have h₄ := hh j
  rw [e₁, pairingX, pairingY, e, e, low_kernel_sort, min_comm, max_comm, ← low_kernel_sort]
  refine (cellKernel_le hcap (by positivity) (by omega) (by omega) (by positivity) (by positivity)
    hi hj).trans ?_
  exact_mod_cast treeKernel_ge h₁ h₂ (by positivity) (by omega) (by omega)

/-! ### One size -/

/-- The number of integers 0 < u ≤ c in a class. -/
def meshCount (d c : ℕ) : ℕ :=
  if d = 0 then (c+5)/6+(c+1)/6 else if d = 1 then (c+4)/6+(c+2)/6 else
    if d = 2 then (c+3)/6 else c/6

/-- The largest integer in the blocks below i, for n blocks at the size m. -/
def meshCut (n m i : ℕ) : ℕ := Nat.div (Nat.mul (Nat.mul 800 m) i) (Nat.mul 633 n)

/-- The number of integers in the row p. -/
def meshCap (n m p : ℕ) : ℕ :=
  meshCount (p%4) (meshCut n m (p/4+1)) - meshCount (p%4) (meshCut n m (p/4))

private theorem meshCount_succ {d : ℕ} (hd : d < 4) (c : ℕ) :
    meshCount d (c+1) = meshCount d c + if meshClass (c+1) = d then 1 else 0 := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 6 ∧ c = 6*k+r := ⟨c/6, c%6, by omega, by omega⟩
  unfold meshCount meshClass
  have h₂ : (6*k+r+1)%2 = (r+1)%2 := by omega
  have h₃ : (6*k+r+1)%3 = (r+1)%3 := by omega
  rw [h₂, h₃]
  interval_cases r <;> interval_cases d <;> simp <;> omega

private theorem meshCount_add (d : ℕ) (hd : d < 4) {c c' : ℕ} (h : c ≤ c') :
    meshCount d c + ((Ioc c c').filter fun u => meshClass u = d).card = meshCount d c' := by
  induction c', h using Nat.le_induction with
  | base => simp
  | succ c' h ih =>
    rw [← insert_Ioc_right_eq_Ioc_add_one h, filter_insert]
    have hs := meshCount_succ hd c'
    split_ifs at hs ⊢ with h'
    · rw [card_insert_of_notMem (by simp), hs, ← ih, add_assoc]
    · rw [hs, ← ih, add_zero]

/-- The block of the integer u. -/
def meshBlock (n m u : ℕ) : ℕ := (633*n*u-1)/(800*m)

private theorem meshBlock_cut {n m u i : ℕ} (hn : 0 < n) (hm : 0 < m) (hu : 0 < u)
    (h : meshBlock n m u = i) : meshCut n m i < u ∧ u ≤ meshCut n m (i+1) := by
  have hn' : 0 < 633*n := by omega
  have hp : 0 < 633*n*u := Nat.mul_pos hn' hu
  have h₁ := Nat.div_mul_le_self (633*n*u-1) (800*m)
  have h₂ := Nat.lt_div_mul_add (a := 633*n*u-1) (b := 800*m) (by omega)
  have h₃ : (633*n*u-1)/(800*m) = i := h
  rw [h₃] at h₁ h₂
  constructor
  · change 800*m*i/(633*n) < u
    rw [Nat.div_lt_iff_lt_mul hn', mul_comm u, mul_comm (800*m)]
    omega
  · change u ≤ 800*m*(i+1)/(633*n)
    rw [Nat.le_div_iff_mul_le hn', mul_comm u, mul_comm (800*m), Nat.add_mul, one_mul]
    omega

/-- The capacities `meshCap` as a list, evaluated with the cuts shared. -/
def meshCaps (n m : ℕ) (k : List ℕ → ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → ℕ) (fun _ l => k l)
    (fun i ih c' l => treeForce (meshCut n m i) fun c =>
      treeForce (Nat.sub (Nat.add (Nat.div (Nat.add c' 5) 6) (Nat.div (Nat.add c' 1) 6))
        (Nat.add (Nat.div (Nat.add c 5) 6) (Nat.div (Nat.add c 1) 6))) fun a₀ =>
      treeForce (Nat.sub (Nat.add (Nat.div (Nat.add c' 4) 6) (Nat.div (Nat.add c' 2) 6))
        (Nat.add (Nat.div (Nat.add c 4) 6) (Nat.div (Nat.add c 2) 6))) fun a₁ =>
      treeForce (Nat.sub (Nat.div (Nat.add c' 3) 6) (Nat.div (Nat.add c 3) 6)) fun a₂ =>
      treeForce (Nat.sub (Nat.div c' 6) (Nat.div c 6)) fun a₃ =>
        ih c (a₀ :: a₁ :: a₂ :: a₃ :: l)) n (meshCut n m n) []

theorem meshCaps_eq (n m : ℕ) (k : List ℕ → ℕ) :
    meshCaps n m k = k ((List.range (4*n)).map (meshCap n m)) := by
  have key (j : ℕ) (l : List ℕ) : Nat.rec (motive := fun _ => ℕ → List ℕ → ℕ) (fun _ l => k l)
      (fun i ih c' l => ih (meshCut n m i) ((meshCount 0 c' - meshCount 0 (meshCut n m i)) ::
        (meshCount 1 c' - meshCount 1 (meshCut n m i)) ::
        (meshCount 2 c' - meshCount 2 (meshCut n m i)) ::
        (meshCount 3 c' - meshCount 3 (meshCut n m i)) :: l)) j (meshCut n m j) l =
          k ((List.range (4*j)).map (meshCap n m) ++ l) := by
    induction j generalizing l with
    | zero => rfl
    | succ j ih =>
      rw [show 4*(j+1) = 4*j+1+1+1+1 by ring]
      simp only [List.range_succ, List.map_append, List.append_assoc]
      refine (ih _).trans ?_
      have e (d : ℕ) (hd : d < 4) : meshCap n m (4*j+d) =
          meshCount d (meshCut n m (j+1)) - meshCount d (meshCut n m j) := by
        rw [meshCap, show (4*j+d)%4 = d by omega, show (4*j+d)/4 = j by omega]
      rw [← e 0 (by norm_num), ← e 1 (by norm_num), ← e 2 (by norm_num), ← e 3 (by norm_num)]
      rfl
  have h := key n []
  rw [List.append_nil] at h
  rw [← h, meshCaps]
  simp only [treeForce_eq]
  rfl

/-- 0 if the certificate gives (20a) at the size m, and 1 otherwise. The threshold is T m. -/
def meshFail (n W T t : ℕ) (l : List ℕ) (m : ℕ) : ℕ :=
  meshCaps n m fun c => treeIf (Nat.ble
    (treeTotal W (Nat.mul 144 m) 211 (Nat.mul T m) t l c) (Nat.mul 49972000000 (Nat.mul m m))) 0 1

/-- The number of failures among the k sizes from m₀ on. -/
def meshScan (n W T m₀ k t : ℕ) (l : List ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0
    (fun i ih => Nat.add ih (meshFail n W T t l (Nat.add m₀ i))) k

/-- The packed thresholds and columns of the data A at which `treeRun` evaluates F. -/
theorem meshScan_zero {M : TreeMesh} {A W T m₀ k : ℕ}
    (h : treeRun M A W (meshScan M.n W T m₀ k) = 0) {m : ℕ} (hm : m₀ ≤ m) (hm' : m < m₀+k) :
    treeTotal W (144*m) 211 (T*m) (treePack W (treeT A) (4*M.n))
      ((List.range (4*M.n)).map (treeCol M.n M.table A W))
      ((List.range (4*M.n)).map (meshCap M.n m)) ≤ 49972000000*(m*m) := by
  rw [treeRun_eq] at h
  generalize treePack W (treeT A) (4*M.n) = t at h ⊢
  generalize (List.range (4*M.n)).map (treeCol M.n M.table A W) = l at h ⊢
  have h₁ : meshFail M.n W T t l m = 0 := by
    induction k with
    | zero => omega
    | succ k ih =>
      have h₂ : meshScan M.n W T m₀ k t l + meshFail M.n W T t l (m₀+k) = 0 := h
      rcases Nat.lt_succ_iff_lt_or_eq.mp (show m < (m₀+k)+1 by omega) with h₃|h₃
      · exact ih h₃ (by omega)
      · rw [h₃]; omega
  rw [meshFail, meshCaps_eq, treeIf_eq] at h₁
  split_ifs at h₁ with h₂
  exact Nat.le_of_ble_eq_true h₂

private theorem meshCap_le {n m C : ℕ} (hn : 0 < n) (hC : 800*m ≤ C*(633*n)) (p : ℕ) :
    meshCap n m p ≤ C+1 := by
  have hn' : 0 < 633*n := by omega
  have h₁ : meshCut n m (p/4+1) ≤ meshCut n m (p/4) + (C+1) := by
    change 800*m*(p/4+1)/(633*n) ≤ 800*m*(p/4)/(633*n) + (C+1)
    rw [← Nat.lt_add_one_iff, Nat.div_lt_iff_lt_mul hn']
    have := Nat.lt_div_mul_add (a := 800*m*(p/4)) hn'
    rw [Nat.mul_succ, Nat.add_mul, Nat.add_mul, Nat.add_mul]
    omega
  have h₂ : meshCut n m (p/4) ≤ meshCut n m (p/4+1) :=
    Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))
  have h₃ := meshCount_add (p%4) (Nat.mod_lt _ (by norm_num)) h₂
  have h₄ := card_filter_le (Ioc (meshCut n m (p/4)) (meshCut n m (p/4+1)))
    fun u => meshClass u = p%4
  rw [Nat.card_Ioc] at h₄
  rw [meshCap]
  omega

/-- The estimate (20a) at the size m from the certificate. The blocks have length 4/(3n). -/
theorem mesh_size (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001) {M : TreeMesh}
    (hq : M.q = 3*M.n) (hk : M.k = 4*M.n) (hb : M.b = 4) (he : M.e = 0) (hn : 0 < M.n)
    {A W T C m : ℕ} (hm : 0 < m) (hC : 800*m ≤ C*(633*M.n))
    (hW : 62*(144*m)*2^19 + 211*(4*M.n*((C+1)*(62*100100))) < 2^W)
    (h : treeTotal W (144*m) 211 (T*m) (treePack W (treeT A) (4*M.n))
      ((List.range (4*M.n)).map (treeCol M.n M.table A W))
      ((List.range (4*M.n)).map (meshCap M.n m)) ≤ 49972000000*(m*m))
    {N : ℝ} (hN : N = m/1.055) {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hn' : (0:ℝ) < M.n := by exact_mod_cast hn
  have hN₁ : N = 200*m/211 := by rw [hN]; ring
  have hN' : 0 < N := by rw [hN]; positivity
  have hlt {u : ℕ} (hu : u ∈ L) : meshBlock M.n m u < M.n := by
    obtain ⟨h₀, h₁, -⟩ := hL u hu
    have h₂ : 633*u ≤ 800*m := by
      rw [hN₁] at h₁
      have : (633:ℝ)*u ≤ 800*m := by linarith
      exact_mod_cast this
    have h₃ := Nat.mul_le_mul_left M.n h₂
    have h₄ : 0 < 633*M.n*u := by positivity
    rw [meshBlock, Nat.div_lt_iff_lt_mul (by omega)]
    rw [show 633*M.n*u = M.n*(633*u) by ring] at h₄ ⊢
    omega
  have hmem {u : ℕ} (hu : u ∈ L) : (u:ℝ)*(M.q/N) ∈
      Set.Icc (M.lo (meshBlock M.n m u) : ℝ) (M.hi (meshBlock M.n m u)) := by
    have h₀ := hlt hu
    have hu₀ := (hL u hu).1
    have h₁ := Nat.div_mul_le_self (633*M.n*u-1) (800*m)
    have h₂ := Nat.lt_div_mul_add (a := 633*M.n*u-1) (b := 800*m) (by omega)
    have h₄ : 0 < 633*M.n*u := by positivity
    change meshBlock M.n m u*(800*m) ≤ _ at h₁
    change _ < meshBlock M.n m u*(800*m)+800*m at h₂
    rw [M.hi_eq, hb, hk, min_eq_left (by omega)]
    have e : M.lo (meshBlock M.n m u) = meshBlock M.n m u*4 := by rw [TreeMesh.lo, hb, he]; rfl
    rw [e, hq, hN₁]
    generalize meshBlock M.n m u = i at h₁ h₂
    have h₅ : (i:ℝ)*(800*m) ≤ 633*M.n*u := by exact_mod_cast (by omega : i*(800*m) ≤ 633*M.n*u)
    have h₆ : (633:ℝ)*M.n*u ≤ i*(800*m)+800*m := by
      exact_mod_cast (by omega : 633*M.n*u ≤ i*(800*m)+800*m)
    have e₂ : (u:ℝ)*((3*M.n : ℕ)/(200*m/211)) = 633*M.n*u/(200*m) := by
      push_cast; field_simp; ring
    rw [e₂]
    constructor
    · rw [le_div_iff₀ (by positivity)]; push_cast; linarith
    · rw [div_le_iff₀ (by positivity)]; push_cast; linarith
  have key := (treeTotal_bound M A (s := L) (w := a) (X := fun u => 4*meshBlock M.n m u+meshClass u)
    (f := fun u w => 100000*kernelKPlus auxF (pairingX N u w) (pairingY N u w))
    (c := meshCap M.n m) (a := 144*m) (b := 211) (C := C+1) (W := W) (T*m)
    (fun u hu => (hL u hu).2.2) ?_ ?_ ?_ ?_ (fun p _ => meshCap_le hn hC p) hW).trans
      (Nat.cast_le.mpr h)
  · simp only [mul_left_comm _ (100000:ℝ), ← mul_sum] at key
    push_cast at key
    have e : N^2 = 40000*(m*m)/44521 := by rw [hN₁]; ring
    rw [div_le_iff₀ (by positivity), e]
    linarith
  · rw [(div_eq_iff hN'.ne').mp hs, hN₁]; push_cast; ring
  · intro u hu
    have := hlt hu
    have := meshClass_lt u
    change 4*meshBlock M.n m u+meshClass u < 4*M.n
    omega
  · intro p _
    have h₂ : meshCut M.n m (p/4) ≤ meshCut M.n m (p/4+1) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_succ _))
    rw [meshCap, ← meshCount_add (p%4) (Nat.mod_lt _ (by norm_num)) h₂, Nat.add_sub_cancel_left]
    refine card_le_card fun u hu => ?_
    obtain ⟨hu, h₃⟩ := mem_filter.mp hu
    have := meshClass_lt u
    exact mem_filter.mpr ⟨mem_Ioc.mpr (meshBlock_cut hn hm (hL u hu).1 (by omega)), by omega⟩
  · exact fun u hu w hw => mesh_entry_le hcap M (by omega) (by omega) hN' (hL u hu).1 (hL w hw).1
      (hL u hu).2.1 (hL w hw).2.1 (hmem hu) (hmem hw)

/-! ### All scales N ≥ q -/

/-- The number of cells over the residues and cells of the row p. -/
def meshCopies (M : TreeMesh) (p : ℕ) : ℕ :=
  Nat.mul (treeIf (Nat.ble 2 (Nat.mod p 4)) 1 2)
    (Nat.min M.b (Nat.sub (Nat.add M.k 6) (Nat.mul (Nat.div p 4) M.b)))

/-- The total of the certificate at mass 108q/25, with the outer threshold T. -/
def meshScale (M : TreeMesh) (A W T : ℕ) : ℕ :=
  treeRun M A W fun t l => treeList (meshCopies M)
    (treeTotal W (Nat.mul 108 M.q) 25 T t l) (Nat.mul 4 M.n) []

private theorem meshCopies_card (M : TreeMesh) (hb : 0 < M.b) (p : ℕ) :
    ((range 6 ×ˢ range (M.k+6)).filter fun x => 4*(x.2/M.b)+meshClass x.1 = p).card ≤
      meshCopies M p := by
  have h₁ : ((range 6).filter fun s => meshClass s = p%4).card ≤ if 2 ≤ p%4 then 1 else 2 := by
    have := Nat.mod_lt p (show 0 < 4 by norm_num)
    generalize p%4 = d at this ⊢
    interval_cases d <;> decide
  have h₂ : ((range (M.k+6)).filter fun i => i/M.b = p/4).card ≤
      min M.b (M.k+6-p/4*M.b) := by
    have : ((range (M.k+6)).filter fun i => i/M.b = p/4) ⊆
        Ico (p/4*M.b) (min (p/4*M.b+M.b) (M.k+6)) := fun i hi => by
      obtain ⟨hi, h⟩ := mem_filter.mp hi
      have h₃ := Nat.div_mul_le_self i M.b
      have h₄ := Nat.lt_div_mul_add (a := i) hb
      rw [h] at h₃ h₄
      exact mem_Ico.mpr ⟨h₃, lt_min h₄ (mem_range.mp hi)⟩
    refine (card_le_card this).trans ?_
    rw [Nat.card_Ico]
    omega
  have h₃ : ((range 6 ×ˢ range (M.k+6)).filter fun x => 4*(x.2/M.b)+meshClass x.1 = p) ⊆
      ((range 6).filter fun s => meshClass s = p%4) ×ˢ
        ((range (M.k+6)).filter fun i => i/M.b = p/4) := fun x hx => by
    obtain ⟨hx, h⟩ := mem_filter.mp hx
    obtain ⟨hx₁, hx₂⟩ := mem_product.mp hx
    have := meshClass_lt x.1
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hx₁, by omega⟩, mem_filter.mpr ⟨hx₂, by omega⟩⟩
  refine (card_le_card h₃).trans ?_
  rw [card_product, meshCopies, treeIf_eq]
  simp only [Nat.ble_eq]
  exact Nat.mul_le_mul h₁ h₂

/-- The estimate (20a) at every scale N ≥ q from one certificate on the cells of length 1/q. -/
theorem mesh_scale (hcap : ∀ x y, 0 < x → x ≤ y → kernelKPlus auxF x y ≤ 1.001) {M : TreeMesh}
    (hq : 0 < M.q) (hk : 3*M.k = 4*M.q) (hb : 0 < M.b) (he : M.e = 6)
    (hn : M.k+6 ≤ M.n*M.b) {A W T : ℕ}
    (hW : 62*(108*M.q)*2^19 + 25*(4*M.n*(2*M.b*(62*100100))) < 2^W)
    (h : meshScale M A W T ≤ 40300*(31*25^2*36*M.q^2))
    {N : ℝ} (hN : (M.q:ℝ) ≤ N) {L : Finset ℕ} {a : ℕ → ℝ}
    (hL : ∀ u ∈ L, 0 < u ∧ (u:ℝ) ≤ 4*N/3 ∧ a u ∈ Set.Icc (0:ℝ) 1)
    (hs : (∑ u ∈ L, a u)/N = 0.72) :
    (∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w))/N^2 ≤
      0.403 := by
  have hr' : (0:ℝ) < M.q := by exact_mod_cast hq
  have hN' := hr'.trans_le hN
  set ρ := (M.q:ℝ)/N with hρ
  have hρ₀ : 0 < ρ := div_pos hr' hN'
  have hρ₁ : ρ ≤ 1 := (div_le_one hN').mpr hN
  have hcut : (M.k:ℝ) = 4*M.q/3 := by
    have : (3:ℝ)*M.k = 4*M.q := by exact_mod_cast hk
    linarith
  have hclip {u : ℕ} (hu : u ∈ L) : (u:ℝ)*ρ ≤ M.k := by
    rw [hcut]
    calc (u:ℝ)*ρ ≤ 4*N/3*ρ := mul_le_mul_of_nonneg_right (hL u hu).2.1 hρ₀.le
      _ = _ := by rw [hρ]; field_simp
  let f (u w : ℕ) : ℝ := 100000*kernelKPlus auxF (pairingX N u w) (pairingY N u w)
  let X (p : ℕ × ℕ) : ℕ := 4*(p.2/M.b)+meshClass p.1
  let B := cellMass ρ L a
  have hone (u : ℕ) (hu : u ∈ L) : ∑ i ∈ range (M.k+6), cellOverlap ρ u i = 6*ρ :=
    cellOverlap_sum hρ₀.le hρ₁ (hclip hu)
  have htot : ((25:ℕ):ℝ)*∑ p ∈ range 6 ×ˢ range (M.k+6), B p = (108*M.q : ℕ) := by
    have := cellMass_sum (ρ := ρ) L a (M.k+6) fun _ => 1
    simp_rw [mul_one] at this
    rw [this, sum_congr rfl fun u hu => by rw [hone u hu], ← sum_mul,
      (div_eq_iff hN'.ne').mp hs, hρ]
    push_cast
    field_simp
    norm_num
  -- the certificate
  have hcert : 31*((25:ℕ):ℝ)^2*∑ p ∈ range 6 ×ˢ range (M.k+6),
      ∑ p' ∈ range 6 ×ˢ range (M.k+6), B p*B p'*(M.entry (X p) (X p') : ℝ) ≤
        meshScale M A W T := by
    rw [meshScale, treeRun_eq, treeList_eq, List.append_nil]
    refine treeTotal_bound M A (C := 2*M.b) T
      (fun p _ => cellMass_mem hρ₀.le (fun u hu => (hL u hu).2.2) p) htot (fun p hp => ?_)
      (fun p _ => meshCopies_card M hb p) (fun _ _ _ _ => le_rfl) (fun p _ => ?_) hW
    · have h₁ := meshClass_lt p.1
      have h₂ : p.2/M.b < M.n := (Nat.div_lt_iff_lt_mul hb).mpr
        ((mem_range.mp (mem_product.mp hp).2).trans_le hn)
      change 4*(p.2/M.b)+meshClass p.1 < 4*M.n
      omega
    · rw [meshCopies, treeIf_eq]
      exact Nat.mul_le_mul (by split_ifs <;> norm_num) (min_le_left _ _)
  -- the entries
  have hentry {u w i j : ℕ} (hu : u ∈ L) (hw : w ∈ L) (hi : cellOverlap ρ u i ≠ 0)
      (hj : cellOverlap ρ w j ≠ 0) : f u w ≤ M.entry (X (u%6, i)) (X (w%6, j)) := by
    have key {c l : ℕ} (hc : c ∈ L) (h : cellOverlap ρ c l ≠ 0) :
        (c:ℝ)*ρ ∈ Set.Icc (M.lo (l/M.b) : ℝ) (M.hi (l/M.b)) := by
      obtain ⟨h₁, h₂⟩ := cellOverlap_support hρ₀.le hρ₁ h
      have h₃ := Nat.div_mul_le_self l M.b
      have h₄ := Nat.lt_div_mul_add (a := l) hb
      constructor
      · have e : M.lo (l/M.b) = l/M.b*M.b-6 := by rw [TreeMesh.lo, he]; rfl
        have h₅ : ((l/M.b*M.b : ℕ):ℝ) ≤ l := by exact_mod_cast h₃
        rw [e, low_cast_sub]
        exact max_le (by positivity) (by push_cast at h₅ ⊢; linarith)
      · rw [M.hi_eq, Nat.cast_min]
        refine le_min (h₂.trans ?_) (hclip hc)
        rw [Nat.succ_mul]
        exact_mod_cast h₄
    simp only [f, X, meshClass_mod]
    exact mesh_entry_le hcap M hq hk.le hN' (hL u hu).1 (hL w hw).1 (hL u hu).2.1 (hL w hw).2.1
      (key hu hi) (key hw hj)
  -- the transport
  have hsum : ∑ p ∈ range 6 ×ˢ range (M.k+6), ∑ p' ∈ range 6 ×ˢ range (M.k+6),
      B p*B p'*(M.entry (X p) (X p') : ℝ) = ∑ u ∈ L, a u * ∑ i ∈ range (M.k+6),
        cellOverlap ρ u i * ∑ w ∈ L, a w * ∑ j ∈ range (M.k+6),
          cellOverlap ρ w j * M.entry (X (u%6, i)) (X (w%6, j)) := by
    simp only [mul_assoc, ← mul_sum]
    rw [cellMass_sum L a _ fun p => ∑ p' ∈ range 6 ×ˢ range (M.k+6),
      B p'*(M.entry (X p) (X p') : ℝ)]
    refine sum_congr rfl fun u _ => congrArg _ (sum_congr rfl fun i _ => congrArg _ ?_)
    exact cellMass_sum L a _ fun p' => (M.entry (X (u%6, i)) (X p') : ℝ)
  have htrans : (6*ρ)^2*∑ u ∈ L, ∑ w ∈ L, a u*a w*f u w ≤ ∑ p ∈ range 6 ×ˢ range (M.k+6),
      ∑ p' ∈ range 6 ×ˢ range (M.k+6), B p*B p'*(M.entry (X p) (X p') : ℝ) := by
    rw [hsum, mul_sum]
    refine sum_le_sum fun u hu => ?_
    have e : (6*ρ)^2*∑ w ∈ L, a u*a w*f u w = a u * ∑ i ∈ range (M.k+6), cellOverlap ρ u i *
        ∑ w ∈ L, a w * ∑ j ∈ range (M.k+6), cellOverlap ρ w j * f u w := by
      rw [← sum_mul, hone u hu, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [← sum_mul, hone w hw]
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (hL u hu).2.2.1
    rcases eq_or_ne (cellOverlap ρ u i) 0 with h₀|h₀
    · rw [h₀, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun w hw => ?_) (cellOverlap_nonneg hρ₀.le _ _)
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (hL w hw).2.2.1
    rcases eq_or_ne (cellOverlap ρ w j) 0 with h₁|h₁
    · rw [h₁, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (hentry hu hw h₀ h₁) (cellOverlap_nonneg hρ₀.le _ _)
  have hval : (meshScale M A W T : ℝ) ≤ 40300*(31*25^2*36*M.q^2) := by exact_mod_cast h
  have e : ∑ u ∈ L, ∑ w ∈ L, a u*a w*f u w = 100000*
      ∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w) := by
    simp only [f, mul_sum]
    exact sum_congr rfl fun u _ => sum_congr rfl fun w _ => by ring
  rw [e] at htrans
  set S := ∑ u ∈ L, ∑ w ∈ L, a u*a w*kernelKPlus auxF (pairingX N u w) (pairingY N u w)
  push_cast at hcert
  have h₁ : 31*25^2*((6*ρ)^2*(100000*S)) ≤ 40300*(31*25^2*36*M.q^2) := by linarith
  have h₂ : 31*25^2*((6*ρ)^2*(100000*S)) = 31*25^2*36*M.q^2*(100000*(S/N^2)) := by
    rw [hρ]; field_simp; ring
  rw [h₂] at h₁
  have h₃ : (0:ℝ) < 31*25^2*36*M.q^2 := by positivity
  have := le_of_mul_le_mul_left (h₁.trans_eq (mul_comm _ _)) h₃
  linarith

end LonelyRunner.Gain55
