module

public import Gain55.PairingQuadrature
public import Gain55.Quadrature
public import Gain55.PairingCharge
public import Gain55.PairingGeometry
public import Gain55.Discount
public import Gain55.Bounds
public import Gain55.SelectedBounds
public import Gain55.PairCost
public import Gain55.SmallPrime
public import Gain55.BoxData
public import Gain55.WeightedDivisibility
public import Gain55.DivisorComparison
public import Gain55.LocalExpansion
public import Gain55.Kernels
public import Gain55.ProfileTables
public import Gain55.ProfileData
public import Gain55.TransportGrid
public import Gain55.TransportCount
public import Gain55.TransportError
public import Gain55.PrimeShift
public import Gain55.PrimeCaps
public import Gain55.ChargeSums
public import Gain55.ChargeTests
public import Gain55.ChargeCount
public import Gain55.ChargeCenter
public import Gain55.ChargeRow
public import Gain55.ChargeJoint
public import Gain55.TableTests
public import Gain55.PrimeJoint
public import Gain55.PrimeCapData
public import Gain55.PrimeCapRows
public import Gain55.ExteriorRows
public import Gain55.ExteriorShift
public import Gain55.ExteriorTables
public import Gain55.ExteriorChecks
public import Gain55.EulerDefs
public import Gain55.EulerProductLocal
public import Gain55.EulerProductVolume
public import Gain55.EulerProduct
public import Gain55.EulerProductTail
public import Gain55.EulerProductCover
public import Gain55.HighDefs
public import Gain55.HighMass
public import Gain55.HighGraphRow
public import Gain55.HighGraphMixed
public import Gain55.HighGraph
public import Gain55.HighEntry
public import Gain55.RowsDefs
public import Gain55.RowsData
public import Gain55.RowsGeometry
public import Gain55.RowsValid
public import Gain55.RowsCover
public import Gain55.Reduction
public import Gain55.LatticeLowDefs
public import Gain55.LatticeLowBasic
public import Gain55.LatticeLowFinite
public import Gain55.LatticeLowCells
public import Gain55.LatticeLowTransport
public import Gain55.LatticeLow
public import Gain55.LatticeMixedDefs
public import Gain55.LatticeMixedKernel
public import Gain55.LatticeMixedFinite
public import Gain55.LatticeMixedTransport
public import Gain55.LatticeMixed
public import Gain55.LatticeMixedChecks
public import Gain55.LatticeMixedTree
public import Gain55.LatticeMixedMesh
public import Gain55.LatticeMixedMeshAux
public import Gain55.ArrangeTables
public import Gain55.Arrange
public import Gain55.ArrangeSound
public import Gain55.ArrangeCertMain
public import Gain55.ArrangeCover
public import Gain55.ArrangeMain
public import Gain55.ArrangeCertLargeA
public import Gain55.ArrangeCertLargeB
public import Gain55.ArrangeCertLargeC
public import Gain55.ArrangeCertLargeD
public import Gain55.ArrangeCertLargeE
public import Gain55.ArrangeCertLargeF
public import Gain55.ArrangeCertLargeG
public import Gain55.ArrangeCertJoint2
public import Gain55.ArrangeCertJoint3a
public import Gain55.ArrangeCertJoint3b
public import Gain55.ArrangeCertJoint5A
public import Gain55.ArrangeCertJoint5B
public import Gain55.ArrangeCertJoint7A
public import Gain55.ArrangeCertJoint7B
public import Gain55.ArrangeCaps
public import Gain55.LatticeLowTree
public import Gain55.LatticeLowTreeCert
public import Gain55.LatticeLowMesh
public import Gain55.LatticeLowMeshData
public import Gain55.LatticeLowMeshSizeA
public import Gain55.LatticeLowMeshSize
public import Gain55.LatticeMixedSizeLanes
public import Gain55.LatticeMixedSizeEval
public import Gain55.LatticeMixedSizeForm
public import Gain55.LatticeMixedSizeCount
public import Gain55.LatticeMixedSizeCheck
public import Gain55.LatticeMixedSizeData
public import Gain55.LatticeMixedSizeRunA
public import Gain55.LatticeMixedSizeRunB
public import Gain55.LatticeMixedSize
public import Gain55.ScalarDefs
public import Gain55.ScalarVolumeDefs
public import Gain55.ScalarVolumeExp
public import Gain55.ScalarVolumeDensity
public import Gain55.ScalarVolumeFactor
public import Gain55.ScalarVolumeTables
public import Gain55.ScalarVolumeRow
public import Gain55.ScalarVolumeRows0
public import Gain55.ScalarVolumeRows1
public import Gain55.ScalarVolumeRows2
public import Gain55.ScalarVolumeRows3
public import Gain55.ScalarVolumeRows4
public import Gain55.ScalarVolumeRows5
public import Gain55.ScalarVolumeRows6
public import Gain55.ScalarVolumeRows7
public import Gain55.ScalarVolume
public import Gain55.ScalarLocalEval
public import Gain55.ScalarLocalSpec
public import Gain55.ScalarLocalSound
public import Gain55.ScalarLocalPrime
public import Gain55.ScalarLocalRow
public import Gain55.ScalarLocalData
public import Gain55.ScalarLocalTable
public import Gain55.ScalarLocalChecksA
public import Gain55.ScalarLocalChecksB
public import Gain55.ScalarLocal
public import Gain55.LocalCost
public import Gain55.ProductBound
public import Gain55.Comparison

@[expose] public section

/-! Lean proof of the 5.5 percent gain. The unconditional measure bound is
`LonelyRunner.Gain55.general` in Gain55/Comparison.lean. -/

open MeasureTheory
noncomputable section
namespace LonelyRunner.Gain55
open DoubleGap DoubleGap.CommonShift

variable {V : Finset ℕ}

/-- The actual radius, with no defined abbreviation for distance or good time. -/
theorem up_to_eight (h2 : 2 ≤ V.card) (h8 : V.card ≤ 8) (hp : ∀ v ∈ V, 0 < v) :
    1/100000000000000 <
      volume.real {t ∈ Set.Icc (0:ℝ) 1 | ∀ v ∈ V,
        211/(400*V.card) < |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)|} :=
  small_case h2 h8 hp

/-- Equations (10) and (13), including the retained overlap, for every power.
In this file n is the real scale N in the paper. -/
def power_estimates (n : ℝ) (V : Finset ℕ) (p k : ℕ) : Prop :=
  let A := mult (p^(k+1)) V
  let C := charge n V A
  let q := fracN n A
  let a := fracN n (exc (p^(k+1)) V)
  let R := S n V p (k+1)
  a - 0.055 + excess n A - 2 * holes n V ≤ R ∧
  R ≤ p / ((p:ℝ)-1) * a^2 ∧
  a + 0.055 - min (2*C + 2*J n V) (C + 2*J n V + p*q/(4*((p:ℝ)-1))) -
    4*holes n V ≤ R ∧
  max 0 (C - 0.055 + J n V - holes n V) ≤ excess n A

/-- What follows from the small-measure hypothesis in §§2,4.
This is a necessary condition. It does not assert that the hypothesis
is impossible for arbitrary cardinality. -/
theorem necessary (hv : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v)
    (hl : volume.real {t ∈ Set.Icc (0:ℝ) 1 | ∀ v ∈ V,
      211/(400*V.card) < |(v:ℝ)*t - (round ((v:ℝ)*t) : ℝ)|} ≤ 1/100000000000000) :
    let n := scale V
    9 ≤ V.card ∧ Almost n V ∧
      (∃ G : ℕ, Core n V G ∧ ∀ p : ℕ, p.Prime →
        ∃ k : ℕ, p^k ∣ G ∧ fracN n (exc (p^k) V) ≤ 0.063 ∧
          fracN n (mult (p^(k+1)) V) < 1/(p:ℝ) + 0.118) ∧
      (∀ p k : ℕ, p.Prime → power_estimates n V p k) := by
  have H := almost_of_small hv hp hl
  obtain ⟨G,hG⟩ := H.core
  refine ⟨?_,H,⟨G,hG,fun _ h => H.first_power hG h⟩,fun p k h => ?_⟩
  · by_contra! h
    exact (not_lt.mpr hl) (up_to_eight hv (by omega) hp)
  · exact ⟨H.shift_lower h k,H.shift_upper h k,H.shift_retained h k,H.mult_excess _⟩

end LonelyRunner.Gain55
