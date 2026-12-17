module

public import Gain55.ScalarDefs

@[expose] public section

/-!
The checker for the second half of the numerical comparison of Section 8: the primes above P_s and
the mass s. The primes up to 2048 are grouped in blocks. On a step [s₀, s₁] each block gets a few
tilts i/16, with breakpoints proportional to s. Then the bound on Ω_p is convex in s, so that its
values at s₀ and s₁ suffice, together with one tangent to s log(Z/s).

This file holds the functions that the kernel evaluates (names ending in E). They force each number
before use. ScalarLocalSpec gives the same functions in ordinary notation. Units: caps, prices and
logarithms in 10⁻⁹, masses in 10⁻⁶, bounds on Ω_p in 10⁻²¹.
-/

noncomputable section
namespace LonelyRunner.Gain55.ScalarLocal

/-- A block of primes p ≤ p' ≤ q with data at its first prime: P = 10⁹p, an upper bound on log q,
the two parts of (19) without J₁, the number J of the tilt at the cap before the shift K of a
step, and the other tilts with upper bounds on their exponentials. -/
structure Block where
  (p q P n lg e1 e2 J i0 f0 : ℕ)
  pre : List (ℕ × ℕ)
  ps : List ℕ

/-- The parameters of a row: γ, log Y, T, J₁, 2J₁ in 10⁻⁹, and P_s. Here X is a table of upper
bounds on 10⁹ exp(i/16) for i < 128, packed with 64 bits each. -/
structure Par where
  (X g lY T j1 j2 Ps : ℕ)

/-- A step ends at S. The tilt at the cap is J-K. Blocks with p ≤ A use only one other tilt a.
With M the middle of the step, (Z/M)^4096 ≤ 2^k. -/
structure Step where
  (S K a A k : ℕ)

/-! ### Evaluation in the kernel -/

/-- f n, where the kernel evaluates n first. -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

/-- c ∧ b, where the kernel evaluates b only if c holds. -/
def andE (c b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b c

/-- The larger of a number o and v, where the kernel evaluates v once. -/
def maxE (o v : ℕ) : ℕ :=
  force v fun v => Bool.rec (motive := fun _ => ℕ) o v (Nat.ble o v)

/-- The numbers of a list in one number, with 64 bits each. -/
def pack : List ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ) 0
    (fun a _ ih => Nat.add (Nat.mul ih (nat_lit 18446744073709551616)) a)

/-- The entry i of a packed table. -/
def digitE (X i : ℕ) : ℕ :=
  Nat.mod (Nat.shiftRight X (Nat.mul (nat_lit 64) i)) (nat_lit 18446744073709551616)

/-- An upper bound on log(1+(B e-1)/p), by log(1+x) ≤ x(6+x)/(6+4x). -/
def lineE (P B e : ℕ) : ℕ :=
  force (Nat.succ (Nat.div (Nat.sub (Nat.mul B e) (nat_lit 1000000000000000000)) P)) fun x =>
    Nat.succ (Nat.div (Nat.mul x (Nat.add (nat_lit 6000000000) x))
      (Nat.add (nat_lit 6000000000) (Nat.mul (nat_lit 4) x)))

/-- The values at the crossing of the lines of index i < j, at both ends of a step. -/
def crossE (G S₀ S₁ i l j l' o₀ o₁ : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  force (Nat.succ (Nat.div (Nat.mul (nat_lit 16) (Nat.sub l' l)) (Nat.sub j i))) fun u =>
  force (Nat.succ (Nat.div (Nat.mul G (Nat.mul u u)) (nat_lit 1000000000000000000))) fun h =>
  force (Nat.mul (nat_lit 1000000) l) fun m =>
  force (Nat.mul (Nat.mul i u) (nat_lit 62500)) fun d =>
  force (maxE o₀ (Nat.mul S₀ (Nat.sub (Nat.add (Nat.mul h S₀) m) d))) fun o₀ =>
  force (maxE o₁ (Nat.mul S₁ (Nat.sub (Nat.add (Nat.mul h S₁) m) d))) fun o₁ => k o₀ o₁

/-- The values at the cap on the line of index i. -/
def capE (G c S₀ S₁ i l o₀ o₁ : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  force (Nat.mul (Nat.succ (Nat.div (Nat.mul G (Nat.mul c c)) (nat_lit 1000000000000000000)))
    (nat_lit 1000000000000)) fun h =>
  force (Nat.mul (nat_lit 1000000) l) fun m =>
  force (Nat.mul (Nat.mul i c) (nat_lit 62500000000)) fun d =>
  force (maxE o₀ (Nat.sub (Nat.add h (Nat.mul S₀ m)) d)) fun o₀ =>
  force (maxE o₁ (Nat.sub (Nat.add h (Nat.mul S₁ m)) d)) fun o₁ => k o₀ o₁

/-- All crossings after the line of index i, then the cap on the line of index ic. -/
def tailE (G c P B S₀ S₁ ic eic : ℕ) (k : ℕ → ℕ → Bool) :
    List (ℕ × ℕ) → ℕ → ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ → Bool)
    (fun i l o₀ o₁ => force (lineE P B eic) fun l' =>
      crossE G S₀ S₁ i l ic l' o₀ o₁ fun o₀ o₁ => capE G c S₀ S₁ ic l' o₀ o₁ k)
    (fun t _ ih i l o₀ o₁ => force (lineE P B t.2) fun l' =>
      crossE G S₀ S₁ i l t.1 l' o₀ o₁ fun o₀ o₁ => ih t.1 l' o₀ o₁)

/-- The bounds on Ω_p for one block at both ends of a step. -/
def blockE (r : Par) (S₀ S₁ K a ea A : ℕ) (b : Block) (k : ℕ → ℕ → Bool) : Bool :=
  force (Nat.add b.e1 r.j1) fun c₁ => force (Nat.add b.e2 r.j2) fun c₂ =>
  force (Bool.rec (motive := fun _ => ℕ) c₂ c₁ (Nat.ble c₁ c₂)) fun c =>
  force (Nat.succ (Nat.div (Nat.mul (Nat.mul r.g c) b.lg) (nat_lit 1000000000000000000))) fun y =>
  force (Nat.div (Nat.mul (nat_lit 16) y) (nat_lit 1000000000)) fun i =>
  force (Nat.succ (Nat.div (Nat.mul (digitE r.X i) (nat_lit 1000000000))
    (Nat.sub (nat_lit 1000000000) (Nat.sub y (Nat.mul i (nat_lit 62500000)))))) fun R =>
  andE (Nat.ble i (nat_lit 127)) (andE (Nat.ble (Nat.succ R) b.P)
    (force (Nat.add (nat_lit 1000000000) (Nat.succ (Nat.div
        (Nat.mul (Nat.sub R (nat_lit 1000000000)) (nat_lit 1000000000)) (Nat.sub b.P R)))) fun B =>
      force (Nat.add r.T (Nat.succ (Nat.div (Nat.mul r.g (Nat.sub b.lg r.lY))
        (nat_lit 1000000000)))) fun G =>
      force (Nat.sub b.J K) fun ic => force (digitE r.X ic) fun eic =>
      Bool.rec (motive := fun _ => Bool)
        (force (lineE b.P B b.f0) fun l => force (Nat.mul (nat_lit 1000000) l) fun m =>
          tailE G c b.P B S₀ S₁ ic eic k b.pre b.i0 l (Nat.mul S₀ m) (Nat.mul S₁ m))
        (force (lineE b.P B ea) fun l => force (Nat.mul (nat_lit 1000000) l) fun m =>
          tailE G c b.P B S₀ S₁ ic eic k [] a l (Nat.mul S₀ m) (Nat.mul S₁ m))
        (Nat.ble b.p A)))

/-- The sums over all blocks that reach above P_s. -/
def blocksE (r : Par) (S₀ S₁ K a ea A : ℕ) (k : ℕ → ℕ → Bool) : List Block → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) k
    (fun b _ ih T₀ T₁ => Bool.rec (motive := fun _ => Bool)
      (blockE r S₀ S₁ K a ea A b fun o₀ o₁ =>
        force (Nat.add T₀ (Nat.mul b.n o₀)) fun T₀ => force (Nat.add T₁ (Nat.mul b.n o₁)) fun T₁ =>
          ih T₀ T₁)
      (ih T₀ T₁) (Nat.ble b.q r.Ps))

/-- The test (Z/M)^n ≤ 2^k. -/
def logE (n Z M k : ℕ) : Bool :=
  Nat.ble (Nat.pow Z n) (Nat.mul (Nat.pow (nat_lit 2) k) (Nat.pow M n))

/-- The comparison at S for the sum W over the blocks. Here L bounds the logarithm at the point of
contact, C the constant terms, V is T b₀ and U is 1+Tλ. -/
def finalE (L C V U S W : ℕ) : Bool :=
  Nat.ble (Nat.succ (Nat.add (Nat.mul (Nat.add (Nat.mul S L) C) (nat_lit 1000000)) W))
    (Nat.mul (Nat.add V (Nat.mul S U)) (nat_lit 1000000))

/-- The comparison at both ends of a step, followed by a test k at the right end. -/
def bothE (L C V U S₀ S₁ : ℕ) (k : ℕ → Bool) (T₀ T₁ : ℕ) : Bool :=
  andE (finalE L C V U S₀ T₀) (andE (finalE L C V U S₁ T₁) (k S₁))

/-- The comparison on the step from S₀ to t.S, followed by a test k at t.S. -/
def stepE (tbl : List Block) (r : Par) (Z R V U S₀ : ℕ) (t : Step) (k : ℕ → Bool) : Bool :=
  force t.S fun S₁ => force t.K fun K => force t.a fun a => force t.A fun A =>
  force t.k fun e => force (Nat.div (Nat.add S₀ S₁) (nat_lit 2)) fun M =>
  andE (andE (Nat.ble K (nat_lit 45)) (andE (Nat.ble a (nat_lit 20)) (logE (nat_lit 4096) Z M e)))
    (force (Nat.succ (Nat.div (Nat.mul e (nat_lit 6931471808)) (nat_lit 40960))) fun L =>
      force (Nat.add (Nat.mul (Nat.add M R) (nat_lit 1000000000)) (nat_lit 17300000000000)) fun C =>
      force (digitE r.X a) fun ea =>
      blocksE r S₀ S₁ K a ea A (bothE L C V U S₀ S₁ k) tbl 0 0)

/-- The comparison on consecutive steps from S₀ to H. -/
def stepsE (tbl : List Block) (r : Par) (Z R V U H : ℕ) : List Step → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun S₀ => Nat.ble H S₀)
    (fun t _ ih S₀ => stepE tbl r Z R V U S₀ t ih)

/-- The check of a row with the given numbers, where e is its logY. -/
def valsE (X : ℕ) (tbl : List Block) (g : ℕ) (l : List Step)
    (T J e b lam Z R H S₀ Q : ℕ) : Bool :=
  force X fun X => force g fun g => force T fun T => force J fun J => force Q fun Q =>
  force Z fun Z => force R fun R => force H fun H => force S₀ fun S₀ =>
  force (Nat.div (Nat.mul e (nat_lit 6931471803)) (nat_lit 640)) fun lY =>
  force (Nat.mul T (nat_lit 1000000000)) fun T' =>
  force (Nat.mul J (nat_lit 1000)) fun j₁ => force (Nat.mul J (nat_lit 2000)) fun j₂ =>
  force (Nat.mul (Nat.mul T b) (nat_lit 1000000000)) fun V =>
  force (Nat.mul (Nat.add (nat_lit 1000) (Nat.mul T lam)) (nat_lit 1000000)) fun U =>
  stepsE tbl ⟨X, g, lY, T', j₁, j₂, Q⟩ Z R V U H l S₀

/-- The check of one row for a proposed bound g on 10⁹γ and given steps. -/
def rowE (X : ℕ) (tbl : List Block) (r : BoxRow) (g : ℕ) (l : List Step) : Bool :=
  valsE X tbl g l r.T r.jHi r.logY r.b0 r.lam r.cert.1 r.cert.2 r.sHi r.sLo r.Ps

end LonelyRunner.Gain55.ScalarLocal
