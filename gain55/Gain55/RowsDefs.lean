module

public import Gain55.BoxData
public import Gain55.EulerProductTail
public import Gain55.HighDefs
public import Gain55.PrimeCapRows

@[expose] public section

/-!
The rows of the parameter file of Section 8. A row keeps the ten integers of the file and the
tilts. It also records the certificate of the function *geometry*: z₀, the column of (20b),
the lower bound b₀ of (28) and the lower end of the interval for s. Everything is an integer.
-/

noncomputable section
namespace LonelyRunner.Gain55

/-- One row. The fields J₀, J₁, ℓ₀, ℓ₁, b₀ and sLo are in millionths, λ, ξ and the tilts in
thousandths, d₀ in hundredths and z₀ in units of 10⁻⁹. -/
structure BoxRow where
  (line jLo jHi ellLo ellHi lam T d0 Y Ps xi : ℕ)
  (z0 col b0 sLo : ℕ)
  theta : List ℕ

namespace BoxRow
variable (r : BoxRow)

/-- The first four columns. -/
def box : GainBox := ⟨r.jLo, r.jHi, r.ellLo, r.ellHi⟩

/-- The upper end 0.945 + J₁ - ℓ₀ of the interval for s, in millionths. -/
def sHi : ℕ := 945000 + r.jHi - r.ellLo

/-- The rows whose interval for s is empty. They carry no tilts. -/
def Excluded : Prop := r.sHi < r.sLo

instance : Decidable r.Excluded := by unfold Excluded; infer_instance

/-- The parameters of Section 7. -/
def params : EulerParams where
  lam := r.lam/1000
  T := r.T
  d0 := r.d0/100
  xi := r.xi/1000
  ell := r.ellLo/1000000
  Y := r.Y
  Ps := r.Ps

/-- The caps α_p on the strip of the row. -/
def cap : ℕ → ℝ := stripCap r.jLo r.jHi

/-- The common cap for p > 2048. -/
def tailCap : ℝ := largeCap 2048 (r.jHi/1000000)

end BoxRow
end LonelyRunner.Gain55
