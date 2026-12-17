module

public import Gain55.ScalarDefs

@[expose] public section

/-!
The checker for `BoxRow.VolumeOK`, the bounds on Z₀ and on the residual terms. It computes with
integers in units of 1/Q, Q = 10⁹. For each prime p ≤ P_s the factor V_p(x) is bounded by a step
function with jumps at 1.9p^j and 4p^j. The product with exp(-TB(x)) is evaluated at a short list
of breakpoints, given as a hint, and summed against the integral of exp(-d₀L).
The kernel evaluates these definitions. They use recursors and the primitive operations on natural
numbers, and `svForce` evaluates a number before it is used several times.
-/

noncomputable section
namespace LonelyRunner.Gain55

/-! ### Evaluation -/

/-- f n, where the kernel evaluates n first. -/
def svForce {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (motive := fun _ => α) (f 0) (fun k _ => f (Nat.succ k)) n

/-- if b then s else t. -/
def svIf {α : Type} (b : Bool) (s t : α) : α := Bool.rec (motive := fun _ => α) t s b

/-- The maximum. -/
def svMax (a b : ℕ) : ℕ := svIf (Nat.ble a b) b a

/-- The minimum. -/
def svMin (a b : ℕ) : ℕ := svIf (Nat.ble a b) a b

/-- The jumps of a step function: position in tenths and height. -/
inductive SvJumps where
  | nil : SvJumps
  | cons (n d : ℕ) (l : SvJumps) : SvJumps

/-! ### Exponentials -/

/-- The quartic 96M⁴(1 + y + y²/2 + y³/6 + 5y⁴/96) with y = x/M, M = 2¹⁰Q. -/
def svPolyUp (x : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 5 x) 16384000000000) x)
    50331648000000000000000000) x) 103079215104000000000000000000000000000) x)
    105553116266496000000000000000000000000000000000000

/-- The cubic 6M³(1 + y + y²/2 + y³/6). -/
def svPolyLo (x : ℕ) : ℕ :=
  Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add x 3072000000000) x) 6291456000000000000000000) x)
    6442450944000000000000000000000000000

/-- An upper bound on Q exp(x/Q). Larger arguments do not occur and get a crude bound. -/
def svUp (x : ℕ) : ℕ :=
  svForce x fun x => svIf (Nat.ble x 1024000000000)
    (Nat.succ (Nat.shiftRight (Nat.mul (Nat.pow (Nat.succ (Nat.div (svPolyUp x)
      6000000000000000000000000000000000000)) 1024) 1000000000) 45056))
    (Nat.mul 1000000000 (Nat.pow 3 (Nat.succ (Nat.div x 1000000000))))

/-- A lower bound on Q exp(x/Q). -/
def svLo (x : ℕ) : ℕ :=
  svForce x fun x => Nat.shiftRight (Nat.mul (Nat.pow (Nat.div (svPolyLo x)
    366210937500000000000000) 1024) 1000000000) 45056

/-! ### The spatial weight and the density -/

/-- A lower bound on Q B(n/10), less than one unit too small. Here l is ℓ₀ in millionths and b is
the second term of B. -/
def svB (l b n : ℕ) : ℕ :=
  svMax (Nat.div (Nat.mul 10000000000000 (Nat.sub (Nat.mul 3 (Nat.mul l n))
      (Nat.mul 10 (Nat.add (Nat.mul 18 l) 8000000)))) (Nat.mul 37340000000 n))
    (svIf (Nat.ble 20 n) b 0)

/-- An upper bound on Q exp(-T B(n/10)). -/
def svWeight (T l b n : ℕ) : ℕ :=
  Nat.succ (Nat.div 1000000000000000000 (svLo (Nat.mul T (svB l b n))))

/-- The weights at the breakpoints. -/
def svWeights (T l b : ℕ) : List ℕ → List ℕ :=
  List.rec (motive := fun _ => List ℕ) []
    fun n _ ih => svForce (svWeight T l b n) fun w => w :: ih

/-- The breakpoints increase. -/
def svSorted : List ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    fun n _ ih m => svIf (Nat.ble m n) (ih n) false

/-- The final comparison ∑ (W_{i-1} - W_i) I(t_i) + W_k I(∞) ≤ z/10⁶. Here X = 19Y, e = 100(d₀-1),
P = 10⁷⁰⁰X^e, and v is a lower bound on 10⁷(x₀/t)^(d₀-1), taken from the list vs for t > x₀. -/
def svAbel (X e d P Ii z : ℕ) : List ℕ → List ℕ → List ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → List ℕ → ℕ → ℕ → Bool)
    (fun _ _ W a => Nat.ble (Nat.mul 1000000 (Nat.add a (Nat.mul W Ii))) z)
    fun n _ ih vs ws W a => List.rec (motive := fun _ => Bool) false
      (fun w ws' _ => svForce w fun w => svIf (Nat.ble n X)
        (svForce (Nat.add a (Nat.mul (Nat.sub W w) (Nat.mul n 100000000))) fun a => ih vs ws' w a)
        (List.rec (motive := fun _ => Bool) false
          (fun v vs' _ => svIf (Nat.ble (Nat.mul (Nat.pow v 100) (Nat.pow n e)) P)
            (svForce (Nat.add a (Nat.mul (Nat.sub W w) (Nat.succ (Nat.div (Nat.mul (Nat.mul X 10)
              (Nat.sub (Nat.mul d 10000000) (Nat.mul 100 v))) e)))) fun a => ih vs' ws' w a)
            false) vs)) ws

/-! ### One prime -/

/-- Adds a jump, below the first one if that keeps the order. -/
def svPush (n d : ℕ) (L : SvJumps) : SvJumps :=
  SvJumps.rec (motive := fun _ => SvJumps) (.cons n d .nil)
    (fun n' d' l _ => svIf (Nat.ble n' n) (.cons n' d' (.cons n d l)) (.cons n d (.cons n' d' l))) L

/-- An upper bound on Q exp(α(F - A)), for α ≤ a/Q, A ≥ u/Q and F ≤ h/Q. -/
def svCost (a u h : ℕ) : ℕ := svUp (Nat.succ (Nat.div (Nat.mul a (Nat.sub h u)) 1000000000))

/-- The levels j = n,...,1 of the expansion at p. A and B collect the prices A_{pj} and the
subtracted terms D_j, S is the sum of the jumps in L. -/
def svLevels (TQ b₁ h₀ h₁ κ p g₀ g₁ u₀ u₁ al ah et : ℕ) (k : ℕ → ℕ → ℕ → SvJumps → Bool) :
    ℕ → ℕ → ℕ → ℕ → SvJumps → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → SvJumps → Bool) k fun n ih A B S L =>
    svForce (Nat.succ n) fun j => svForce (Nat.pow p j) fun q => svForce (Nat.mul j g₁) fun c =>
    svForce (svCost ah u₀ (svMax TQ (Nat.add b₁ c))) fun F =>
    svForce (svMax u₁ (Nat.add c h₁)) fun m =>
    svForce (svCost ah u₀ (svMax m (Nat.succ (Nat.div (Nat.mul 732
      (svMax TQ (Nat.add (Nat.add b₁ c) κ))) 1000)))) fun M =>
    svForce (svCost ah u₀ m) fun U =>
    svForce (svLo (Nat.div (Nat.mul al (Nat.sub (svMax u₀ (Nat.add (Nat.mul j g₀) h₀)) u₁))
      1000000000)) fun D =>
    svForce (Nat.mul 1000000000 q) fun r =>
    svForce (Nat.succ (Nat.div (Nat.mul et (Nat.sub F M)) r)) fun d₁ =>
    svForce (Nat.succ (Nat.div (Nat.mul et (Nat.sub M U)) r)) fun d₂ =>
    svForce (Nat.add A (Nat.succ (Nat.div U q))) fun A =>
    svForce (Nat.add B (Nat.div D (Nat.mul q p))) fun B =>
    svForce (Nat.add S (Nat.add d₁ d₂)) fun S =>
    svForce (Nat.mul 19 q) fun n₁ => svForce (Nat.mul 40 q) fun n₂ =>
    ih A B S (.cons n₁ d₁ (svPush n₂ d₂ L))

/-- The factor at p, for log p ∈ [L, L+300]/Q, the tilt t/1000 and the cap in [al, ah]/Q. The
continuation gets the value near 0, the jumps and the residual term. -/
def svPrime (TQ TH X b₀ b₁ h₀ h₁ κ gl gh C p L t al ah : ℕ) (k : ℕ → SvJumps → ℕ → Bool) : Bool :=
  svForce (Nat.div (Nat.mul gl L) 1000000000) fun g₀ =>
  svForce (Nat.succ (Nat.div (Nat.mul gh (Nat.add L 300)) 1000000000)) fun g₁ =>
  svForce (svMax (svMax (Nat.sub (svMax TQ (Nat.add b₀ g₀)) X) TH) (Nat.add g₀ h₀)) fun u₀ =>
  svForce (svMax (svMax (Nat.sub (svMax TQ (Nat.add b₁ g₁)) X) TH) (Nat.add g₁ h₁)) fun u₁ =>
  svForce (svUp (Nat.mul t 1000000)) fun et =>
  svForce (Nat.div (Nat.mul ah g₁) 1000000000) fun x =>
  svForce (svUp (Nat.succ x)) fun u =>
  svForce (Nat.mul p 1000000000) fun pQ =>
  svIf (Nat.ble pQ u) false
  (svForce (Nat.succ (Nat.div (Nat.mul C 10000000) (Nat.sub L x))) fun J =>
   svForce (Nat.mul (Nat.pow p J) (Nat.sub pQ u)) fun r =>
   svForce (Nat.succ (Nat.div (Nat.mul (svCost ah u₀ (svMax TQ (Nat.add b₁ (Nat.mul J g₁)))) u) r))
    fun A =>
   svLevels TQ b₁ h₀ h₁ κ p g₀ g₁ u₀ u₁ al ah et (fun A B S L =>
     svForce (Nat.add S (Nat.add (Nat.succ (Nat.div (Nat.mul (Nat.sub p 1) 1000000000) p))
       (Nat.succ (Nat.div (Nat.mul et (Nat.sub A B)) 1000000000)))) fun V =>
     svForce (Nat.sub (Nat.mul u₁ (Nat.mul ah ah)) (Nat.mul (Nat.mul t al) 1000000000000000))
       fun R => k V L R) J A 0 0 .nil)

/-- Removes the jumps at positions up to n from the list and their heights from V. -/
def svPop {α : Type} (n : ℕ) (k : SvJumps → ℕ → α) : SvJumps → ℕ → α :=
  SvJumps.rec (motive := fun _ => ℕ → α) (k .nil)
    fun m d l ih V => svIf (Nat.ble m n) (svForce (Nat.sub V d) ih) (k (.cons m d l) V)

/-- Multiplies the values at the breakpoints by those of one factor. -/
def svMul : List ℕ → SvJumps → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => SvJumps → ℕ → List ℕ → List ℕ) (fun _ _ _ => [])
    fun n _ ih L V ws => svPop n (fun L V => List.rec (motive := fun _ => List ℕ) []
      (fun w ws' _ => svForce (Nat.mul w V) fun w => w :: ih L V ws') ws) L V

/-- The head of a list, or 0. -/
def svHead (l : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun a _ _ => a) l

/-- The tail of a list. -/
def svTail (l : List ℕ) : List ℕ := List.rec (motive := fun _ => List ℕ) [] (fun _ t _ => t) l

/-! ### The caps -/

/-- The cap at p ≤ 7 from the four values at 2, 3, 5, 7. -/
def svSmall (c₂ c₃ c₅ c₇ p : ℕ) : ℕ :=
  svIf (Nat.ble p 2) c₂ (svIf (Nat.ble p 3) c₃ (svIf (Nat.ble p 5) c₅ c₇))

/-- Bounds on the cap (19) in units 1/Q, for q₀ ∈ [e, e+1]/Q and 1000 J₁ = j. -/
def svLarge (p j e : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  svForce (Nat.mul 4 (Nat.sub p 1)) fun q =>
  svForce (svMin (Nat.sub (Nat.add e j) 55000000) (Nat.sub (Nat.add (Nat.add e (Nat.mul 2 j))
    (Nat.div (Nat.mul p e) q)) 110000000)) fun al =>
  svForce (svMin (Nat.sub (Nat.add (Nat.succ e) j) 55000000) (Nat.sub (Nat.add (Nat.add (Nat.succ e)
    (Nat.mul 2 j)) (Nat.succ (Nat.div (Nat.mul p (Nat.succ e)) q))) 110000000)) fun ah => k al ah

/-! ### Tables -/

/-- (p, L, e) for the primes p ≤ 173, with L ≤ Q log p ≤ L+300 and e = ⌊Q q₀⌋ in (19). -/
def svTable : List (ℕ × ℕ × ℕ) :=
  [(2, 693147030, 0), (3, 1098612138, 0), (5, 1609437762, 0), (7, 1945909999, 0), (11, 2397895122,
   148848000), (13, 2564949207, 143229000), (17, 2833213194, 136018000), (19, 2944438829,
   135345000), (23, 3135494065, 130886000), (29, 3367295679, 127483000), (31, 3433987054,
   126554000), (37, 3610917762, 124475000), (41, 3713571916, 123307000), (43, 3761199965,
   122845000), (47, 3850147451, 122044000), (53, 3970291763, 132467924), (59, 4077537293,
   130549152), (61, 4110873714, 129993442), (67, 4204692469, 128525373), (71, 4262679727,
   127684507), (73, 4290459291, 127298630), (79, 4369447702, 126258227), (83, 4418840457,
   125648192), (89, 4488636219, 124835955), (97, 4574710828, 123909278), (101, 4615120366,
   123500990), (103, 4634728838, 123308737), (107, 4672828684, 122945794), (109, 4691347732,
   122774311), (113, 4727387668, 122449557), (127, 4844186936, 121474015), (131, 4875197173,
   121233587), (137, 4919980775, 120899270), (139, 4934473783, 120794244), (149, 5003946155,
   120311409), (151, 5017279686, 120222516), (157, 5056245655, 119969426), (163, 5093750050,
   119734969), (167, 5117993662, 119588023), (173, 5153291444, 119380346)]

/-- The caps α_p at p = 2, 3, 5, 7 by strip, `smallCap` in a form that is faster to look up. -/
def svCapTable : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  [(0, 257601, 194096, 171261, 146265), (625, 256892, 193725, 170920, 146162), (1250, 256184,
   193358, 170582, 146061), (2500, 254776, 192633, 169915, 145862), (3750, 253377, 191921, 169258,
   145670), (5000, 252030, 191223, 168613, 145483), (6250, 250713, 190536, 167979, 145302), (7500,
   249425, 189863, 167355, 145127), (8750, 248164, 189201, 166742, 144957), (10000, 246929,
   188552, 166140, 144793), (11250, 245720, 187914, 165547, 144635), (12500, 244537, 187287,
   164965, 144481), (13750, 243377, 186672, 164392, 144333), (15000, 242241, 186068, 163829,
   144191), (16250, 241128, 185475, 163276, 144054), (17500, 240037, 184893, 162732, 143921),
   (18125, 239499, 184606, 162464, 143857), (18750, 238967, 184321, 162198, 143794), (19375,
   238440, 184039, 161934, 143733), (20000, 237919, 183760, 161672, 143672), (20625, 237402,
   183483, 161413, 143613), (21250, 236891, 183208, 161155, 143555), (21875, 236384, 182936,
   160900, 143499), (22500, 235883, 182667, 160648, 143443), (23125, 235386, 182400, 160397,
   143389), (23437, 235140, 182268, 160273, 143362), (23750, 234894, 182136, 160149, 143336),
   (24062, 234650, 182004, 160026, 143310), (24375, 234407, 181873, 159902, 143284), (25000,
   233924, 181614, 159658, 143234), (25312, 233685, 181485, 159537, 143209), (25625, 233446,
   181356, 159416, 143184), (26250, 232972, 181101, 159176, 143136), (26562, 232738, 180975,
   159057, 143113), (26875, 232503, 180849, 158939, 143089), (27187, 232271, 180724, 158821,
   143066), (27500, 232039, 180599, 158703, 143044), (27812, 231809, 180474, 158586, 143021),
   (28125, 231579, 180351, 158469, 142999), (28750, 231123, 180105, 158237, 142956), (29375,
   230671, 179861, 158008, 142913), (30000, 230224, 179620, 157780, 142872), (30625, 229781,
   179381, 157554, 142832), (31250, 229342, 179144, 157331, 142793), (31875, 228907, 178910,
   157109, 142756), (32500, 228476, 178678, 156889, 142719), (33750, 227626, 178219, 156456,
   142649), (35000, 226792, 177770, 156030, 142584), (36250, 224099, 176562, 155611, 142523),
   (37500, 221212, 174695, 155200, 142467), (38750, 218384, 172855, 154797, 142414), (40000,
   215612, 171042, 154400, 142366), (42500, 210229, 167495, 153629, 142283), (45000, 205047,
   164049, 152885, 142217), (47500, 200051, 160699, 152169, 142166), (50000, 195229, 157441,
   151479, 142132)]

/-- Looks up the four caps on the strip starting at J₀. -/
def svCaps (J₀ : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun e _ ih => svIf (Nat.beq e.1 J₀) (k e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2) ih) svCapTable

/-- The entry i of the list of proposed bounds. -/
def svCert : List (ℕ × ℕ) → ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ × ℕ) (fun _ => (0, 0))
    fun e _ ih i => Nat.rec (motive := fun _ => ℕ × ℕ) e (fun i _ => ih i) i

/-- Bounds on the cap at p. -/
def svCap (c₂ c₃ c₅ c₇ p j e : ℕ) (k : ℕ → ℕ → Bool) : Bool :=
  svIf (Nat.ble p 7) (svForce (Nat.mul (svSmall c₂ c₃ c₅ c₇ p) 1000) fun a => k a a)
    (svLarge p j e k)

/-! ### One row -/

/-- The product over the primes p ≤ P_s. Here W is the value near 0, ws are the values after the
breakpoints ns, z is the proposed bound in the units of the product and R the residual sum. -/
def svLoop (Ps c₂ c₃ c₅ c₇ j : ℕ) (ns : List ℕ)
    (prime : ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → SvJumps → ℕ → Bool) → Bool)
    (fin : ℕ → List ℕ → ℕ → ℕ → Bool) : List (ℕ × ℕ × ℕ) → List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => List ℕ → ℕ → List ℕ → ℕ → ℕ → Bool) (fun _ => fin)
    fun e _ ih ts W ws z R => svForce e.1 fun p => svIf (Nat.ble p Ps)
      (svForce (svHead ts) fun t =>
        svCap c₂ c₃ c₅ c₇ p j e.2.2 fun al ah => prime p e.2.1 t al ah fun V L R' =>
            svForce (Nat.mul W V) fun W => svForce (Nat.mul z 1000000000) fun z =>
            svForce (Nat.add R R') fun R => ih (svTail ts) W (svMul ns L V ws) z R)
      (fin W ws z R)

/-- The check of `BoxRow.VolumeOK` for a row that is not excluded. The hints are C, which sets the
number of levels, a lower bound ly on Q log Y, the breakpoints ns in tenths, and the values vs of
(x₀/t)^(d₀-1) at the breakpoints t > x₀. -/
def svRow (r : BoxRow) (C ly : ℕ) (ns vs : List ℕ) : Bool :=
  svForce r.T fun T => svForce r.Y fun Y => svForce r.Ps fun Ps => svForce r.ellLo fun l =>
  svForce (Nat.mul 1000000000 T) fun TQ => svForce (Nat.mul 19 Y) fun Y₁ =>
  svForce (Nat.mul 3 (Nat.succ (svMin Ps (Nat.div Y₁ 20)))) fun ρ =>
  svForce (Nat.div (Nat.mul 4000000000 (Nat.sub (Nat.mul ρ l) 4000000)) (Nat.mul 10000000 ρ))
    fun b => svForce (svB l b Y₁) fun β =>
  svForce (Nat.mul 10000000000000000000 r.d0) fun d =>
  svForce (Nat.mul 1000000000 r.lam) fun lam =>
  svForce (Nat.div d (Nat.add lam (Nat.mul 1000 (Nat.succ β)))) fun gl =>
  svForce (Nat.succ (Nat.div d (Nat.add lam (Nat.mul 1000 β)))) fun gh =>
  svIf (Nat.ble (svUp ly) (Nat.mul 1000000000 Y)) (svIf (Nat.ble (Nat.mul 1000000000 Y)
    (svLo (Nat.add ly 300))) (
  svForce (Nat.sub TQ (Nat.succ (Nat.div (Nat.mul gh (Nat.add ly 300)) 1000000000))) fun b₀ =>
  svForce (Nat.sub TQ (Nat.div (Nat.mul gl ly) 1000000000)) fun b₁ =>
  svForce (Nat.sub r.d0 100) fun e =>
  svIf (svSorted ns 0) (svCaps r.jLo fun c₂ c₃ c₅ c₇ =>
    svForce (Nat.mul 1000 r.jHi) fun j => svForce (Nat.div b₀ 2) fun h₀ =>
    svForce (Nat.succ (Nat.div b₁ 2)) fun h₁ => svForce (Nat.mul 500000000 T) fun TH =>
    svForce (Nat.mul 1000000 (Nat.mul T r.xi)) fun X =>
    svForce (Nat.succ (Nat.div (Nat.mul gh 744440675) 1000000000)) fun κ =>
    svLoop Ps c₂ c₃ c₅ c₇ j ns
      (fun p L t al ah => svPrime TQ TH X b₀ b₁ h₀ h₁ κ gl gh C p L t al ah)
      (fun W ws z R => svIf
        (Nat.ble (Nat.mul 1000000 R) (Nat.mul (svCert scalarCert (Nat.sub r.line 1)).2
          1000000000000000000000000000))
        (svAbel Y₁ e r.d0 (Nat.mul (Nat.pow 10 700) (Nat.pow Y₁ e))
          (Nat.succ (Nat.div (Nat.mul (Nat.mul Y₁ r.d0) 1000000000) (Nat.mul 10 e))) z
          ns vs ws W 0) false)
      svTable r.theta 1000000000 (svWeights T l b ns)
      (Nat.mul (svCert scalarCert (Nat.sub r.line 1)).1 1000000000000000000) 0)
    false) false) false

/-- The hints of one row. -/
structure SvHint where
  (C ly : ℕ)
  (ns vs : List ℕ)

/-- The check of a list of rows with their hints. -/
def svAll : List BoxRow → List SvHint → Bool :=
  List.rec (motive := fun _ => List SvHint → Bool) (fun _ => true)
    fun r _ ih hs => List.rec (motive := fun _ => Bool) false
      (fun h hs' _ => svIf (svIf (Nat.ble r.sLo r.sHi) (svRow r h.C h.ly h.ns h.vs) true)
        (ih hs') false) hs

/-- The check of a list in three parts, which keeps the memory of the kernel small. -/
def SvCheck (l : List BoxRow) (a b c : List SvHint) : Prop :=
  svAll (l.take 20) a = true ∧ svAll ((l.drop 20).take 20) b = true ∧ svAll (l.drop 40) c = true

end LonelyRunner.Gain55
