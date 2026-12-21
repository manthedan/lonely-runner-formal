module
public import DefectShifts.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section
noncomputable section
namespace DefectShifts

def centers (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) : Set (AddCircle (1:ℝ)) :=
  {x | ∃ v ∈ V, v • (x-a v) = 0}

def slow (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) (x : AddCircle (1:ℝ)) : ℕ :=
  sInf {v : ℕ | v ∈ V ∧ v • (x-a v) = 0}

def effective (V : Finset ℕ) (a : ℕ → AddCircle (1:ℝ)) : ℝ :=
  ∑ᶠ x : ↥(centers V a), 1/(slow V a x : ℝ)

local notation "T" => AddCircle (1:ℝ)

theorem finiteC (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → T) :
    (centers V a).Finite := by
  have H := V.finite_toSet.biUnion (t := fun v => (fun x : T => x+a v) ''
    {x : T | v • x = 0}) (fun v hv => (AddCircle.finite_torsion (1:ℝ) (hp v hv)).image _)
  apply H.subset
  rintro x ⟨v,hv,e⟩
  exact Set.mem_biUnion hv ⟨x-a v,e,sub_add_cancel _ _⟩

theorem multiple {u n : ℕ} {x : T} (e : u • x = 0) (d : u ∣ n) : n • x = 0 :=
  addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr e).trans d)

theorem chain {p e i j : ℕ} (h : p.Prime)
    (g : Nat.gcd j (p^e) ≤ Nat.gcd i (p^e)) : Nat.gcd j (p^e) ∣ i := by
  apply dvd_trans _ (Nat.gcd_dvd_left i (p^e))
  obtain ⟨a,_,A⟩ := (Nat.dvd_prime_pow h).mp (Nat.gcd_dvd_right j (p^e))
  obtain ⟨b,_,B⟩ := (Nat.dvd_prime_pow h).mp (Nat.gcd_dvd_right i (p^e))
  rw [A,B] at g ⊢
  exact Nat.pow_dvd_pow p ((Nat.pow_le_pow_iff_right h.one_lt).mp g)

theorem fiber {m n i j : ℕ} (cp : m.Coprime n) (g : Nat.gcd j m ∣ i)
    (d : j ∣ m*n) (x y b c : T) (h : m • x = m • y)
    (X : i • (x-b) = 0) (Y : j • (y-c) = 0) (B : n • b = 0) (C : n • c = 0) :
    i • (y-b) = 0 := by
  have A : j • (n • y) = 0 := by
    have := congrArg (n • ·) Y
    rw [smul_comm n j,smul_sub,C,sub_zero,smul_zero] at this
    exact this
  have M : m • (n • y) = 0 := by
    have := multiple Y d
    rw [← smul_smul,smul_sub,C,sub_zero] at this
    exact this
  have D : addOrderOf (n • y) ∣ Nat.gcd j m := Nat.dvd_gcd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr A) (addOrderOf_dvd_iff_nsmul_eq_zero.mpr M)
  have F : n • (i • (y-b)) = 0 := by
    rw [smul_comm n i,smul_sub,B,sub_zero]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (D.trans g)
  have G : m • (i • (y-b)) = 0 := by
    rw [smul_comm m i,smul_sub,← h,← smul_sub,smul_comm i m,X,smul_zero]

  have Z := Nat.dvd_gcd (addOrderOf_dvd_iff_nsmul_eq_zero.mpr G)
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr F)
  rw [cp.gcd_eq_one] at Z
  simpa using addOrderOf_dvd_iff_nsmul_eq_zero.mp Z

theorem compressStep (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a b : ℕ → T)
    (p e n : ℕ) (prime : p.Prime) (cp : (p^e).Coprime n)
    (dv : ∀ v ∈ V, v ∣ p^e*n) (B : ∀ v, n • b v = 0)
    (A : ∀ v, p^e • (a v-b v) = 0) :
    (centers V b).ncard ≤ (centers V a).ncard := by
  classical
  let m := p^e
  have L (z : T) : ∃ t : T, m • t = 0 ∧ ∀ y ∈ centers V b, m • y = z → y+t ∈ centers V a := by
    let S := V.filter fun i => ∃ x : T, m • x = z ∧ i • (x-b i) = 0
    by_cases h : S.Nonempty
    · obtain ⟨i,hi,largest⟩ := Finset.exists_max_image S (fun i => Nat.gcd i m) h
      obtain ⟨vi,x,hx,X⟩ := Finset.mem_filter.mp hi
      refine ⟨a i-b i,A i,?_⟩
      rintro y ⟨j,vj,Y⟩ hy
      have g := largest j (Finset.mem_filter.mpr ⟨vj,y,hy,Y⟩)
      refine ⟨i,vi,?_⟩
      rw [show y+(a i-b i)-a i = y-b i by abel]
      exact fiber cp (chain prime g) (dv j vj) x y _ _ (hx.trans hy.symm) X Y (B i) (B j)
    · refine ⟨0,smul_zero _,?_⟩
      rintro y ⟨j,vj,Y⟩ hy
      exact (h ⟨j,Finset.mem_filter.mpr ⟨vj,y,hy,Y⟩⟩).elim
  choose t ht H using L
  refine Set.ncard_le_ncard_of_injOn (fun x => x+t (m • x))
    (fun x hx => H _ x hx rfl) ?_ (finiteC V hp a)
  intro x _ y _ h
  change x+t (m • x) = y+t (m • y) at h
  have f := congrArg (m • ·) h
  simp only [smul_add,ht,add_zero] at f
  rw [f] at h
  exact add_right_cancel h

theorem torsionCompression (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v)
    (N : ℕ) (pos : 0 < N) (k : ℕ) (cp : N.Coprime k) (dv : ∀ v ∈ V, v ∣ N*k)
    (a : ℕ → T) (ha : ∀ v, N • a v = 0) :
    (centers V 0).ncard ≤ (centers V a).ncard := by
  induction N using Nat.recOnPrimePow generalizing k a with
  | zero => omega
  | one =>
    have : a = 0 := funext fun i => by simpa using ha i
    rw [this]
  | prime_pow_mul n p e prime nd _ ih =>
    let m := p^e
    have cop : m.Coprime n := (prime.coprime_iff_not_dvd.mpr nd).pow_left _
    obtain ⟨ck,cn⟩ := Nat.coprime_mul_iff_left.mp cp
    let b : ℕ → T := fun v => m.gcdA n • (m • a v)
    have B (v : ℕ) : n • b v = 0 := by
      unfold b
      rw [smul_comm n,smul_smul,mul_comm n,ha,smul_zero]
    have A (v : ℕ) : m • (a v-b v) = 0 := by
      have h := congrArg (fun z : ℤ => z • a v) (Nat.gcd_eq_gcd_ab m n)
      simp only [cop.gcd_eq_one,Nat.cast_one,one_smul,add_smul,mul_smul,
        natCast_zsmul] at h
      rw [smul_comm m,smul_comm n] at h
      change a v = b v + _ at h
      rw [sub_eq_iff_eq_add'.mpr h,smul_comm m,smul_smul,ha,smul_zero]
    have D (v : ℕ) (hv : v ∈ V) : v ∣ m*(n*k) := by rw [← mul_assoc]; exact dv v hv
    apply le_trans _ (compressStep V hp a b p e (n*k) prime (cop.mul_right ck) D
      (fun v => multiple (B v) (dvd_mul_right _ _)) A)
    apply ih (Nat.pos_of_mul_pos_left pos) (m*k) (cop.symm.mul_right cn) _ b B
    intro v hv
    rw [mul_left_comm]
    exact D v hv

theorem compress (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → T) :
    (centers V 0).ncard ≤ (centers V a).ncard := by
  classical
  let N := ∏ v ∈ V, v
  have P : 0 < N := Finset.prod_pos hp
  have dv (v : ℕ) (hv : v ∈ V) : v ∣ N := Finset.dvd_prod_of_mem id hv
  let f : T → T := fun x => N • x
  let g : T → T := fun x => x - Function.invFun f (f x)
  have G (x : T) : N • g x = 0 := by
    unfold g
    rw [smul_sub,sub_eq_zero]
    exact (Function.invFun_eq ⟨x,rfl⟩).symm
  apply le_trans (torsionCompression V hp N P 1 (Nat.coprime_one_right _)
    (by simpa using dv) (g ∘ a) (fun v => G _))
  refine le_trans (Set.ncard_le_ncard ?_ ((finiteC V hp a).image g))
    (Set.ncard_image_le (finiteC V hp a))
  rintro y ⟨v,hv,h⟩
  change v • (y-g (a v)) = 0 at h
  let x := y-g (a v)+a v
  have X : v • (x-a v) = 0 := by unfold x; rwa [add_sub_cancel_right]
  have F : f x = f (a v) := by
    have := multiple X (dv v hv)
    rwa [smul_sub,sub_eq_zero] at this
  refine ⟨x,⟨v,hv,X⟩,?_⟩
  change x-Function.invFun f (f x) = y
  rw [F]
  unfold x g
  abel

def charge (V : Finset ℕ) (a : ℕ → T) (j : ℕ) : ℝ :=
  ∑ᶠ x : ↥(centers V a), 1/((max j (slow V a x) : ℕ) : ℝ)

theorem slowSpec {V : Finset ℕ} {a : ℕ → T} (x : ↥(centers V a)) :
    slow V a x ∈ V ∧ slow V a x • (x.val-a (slow V a x)) = 0 := by
  apply Nat.sInf_mem (s := {v : ℕ | v ∈ V ∧ v • (x.val-a v) = 0})
  obtain ⟨v,hv,H⟩ := x.property
  exact ⟨v,hv,H⟩

theorem layer (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → T) (j : ℕ) :
    charge V a j = charge V a (j+1) +
      (centers (V.filter (· ≤ j)) a).ncard * (1/(j:ℝ)-1/((j:ℝ)+1)) := by
  classical
  let := (finiteC V hp a).fintype
  let S := Finset.univ.filter fun x : ↥(centers V a) => slow V a x ≤ j
  have E : centers (V.filter (· ≤ j)) a = Subtype.val '' (S : Set ↥(centers V a)) := by
    ext y
    constructor
    · rintro ⟨v,hv,e⟩
      obtain ⟨hv,l⟩ := Finset.mem_filter.mp hv
      exact ⟨⟨y,v,hv,e⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (Nat.sInf_le (s := {u : ℕ | u ∈ V ∧ u • (y-a u) = 0}) (m:=v) ⟨hv,e⟩) l⟩,rfl⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,Finset.mem_filter.mpr ⟨(slowSpec x).1,(Finset.mem_filter.mp hx).2⟩,(slowSpec x).2⟩
  rw [E,Set.ncard_image_of_injective _ Subtype.val_injective,Set.ncard_coe_finset]
  unfold charge S
  rw [finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,← Finset.sum_boole,
    Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases e : slow V a x ≤ j
  · rw [ite_eq_left e,max_eq_left e,max_eq_left (Nat.le_succ_of_le e)]
    push_cast
    ring
  · rw [ite_eq_right e,max_eq_right (by omega),max_eq_right (by omega),zero_mul,add_zero]

theorem topCharge (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → T)
    (N : ℕ) (h : ∀ v ∈ V, v ≤ N) : charge V a N = (centers V a).ncard * (1/(N:ℝ)) := by
  classical
  let := (finiteC V hp a).fintype
  have E (x : ↥(centers V a)) : max N (slow V a x) = N := max_eq_left (h _ (slowSpec x).1)
  simp [charge,finsum_eq_sum_of_fintype,E,Set.ncard]

theorem minimumCount (V : Finset ℕ) (hp : ∀ v ∈ V, 0 < v) (a : ℕ → T) :
    effective V 0 ≤ effective V a := by
  let N := V.sup id + 1
  have h (v : ℕ) (hv : v ∈ V) : v ≤ N := Nat.le_succ_of_le (Finset.le_sup (f:=id) hv)
  have H (j : ℕ) (hj : j ≤ N) : 0 < j → charge V 0 j ≤ charge V a j := by
    induction hj using Nat.decreasingInduction with
    | self =>
      intro _
      rw [topCharge V hp _ N h,topCharge V hp _ N h]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast compress V hp a) (by positivity)
    | of_succ k _ ih =>
      intro l
      rw [layer V hp _ k,layer V hp a k]
      refine add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_right ?_ ?_)
      · exact_mod_cast compress (V.filter (· ≤ k)) (fun v hv => hp v (Finset.mem_filter.mp hv).1) a
      · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  have eq (b : ℕ → T) : charge V b 1 = effective V b := by
    have E (x : ↥(centers V b)) : max 1 (slow V b x) = slow V b x :=
      max_eq_right (hp _ (slowSpec x).1)
    simp only [charge,effective,E]
  rw [← eq,← eq]
  exact H 1 (by unfold N; omega) (by decide)
