module
public import GapChallenge.Shards.Part07
public import Gap.Core.Schur.Bound
public import Gap.Moving.SobolevOperators
public import Gap.Moving.DensityTransport
public import Gap.Core.Schur.Product
public import Gap.Moving.MovingBivector
public import Gap.Endpoint.CommonPhysicalDensity
public import Gap.Endpoint.RetainedBands
public import Gap.Endpoint.PositiveBaseMarker
public import Gap.Endpoint.ActualSignedObstacle
public import Gap.Endpoint.DyadicTailBudget
public import Gap.Recovery.RoundHeatWeak
public import Gap.Core.Replacement.Initial
public import Gap.Selection.FirstVariationEvolution
public import Gap.Recovery.RoundTwoStress
public import Gap.Endpoint.CutoffLaplacian
public import Gap.Selection.PotentialLimit
public import Gap.Geometry.RoundScalarHessianBound
public import Gap.Selection.PhysicalMajorant
public import Gap.Moving.IntrinsicHeatFlow
public import Gap.Recovery.LpHeatContinuity
public import Gap.Selection.GraphMajorantAlgebra
public import Gap.Moving.IntrinsicMarkov
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Gap.Endpoint.WeightedCoefficientErrorAE
public import Gap.Endpoint.CommonWeightSupports
public import Gap.Endpoint.CommonSpatialJets
public import Gap.Endpoint.BoundedHeatGraphApproximation
public import Gap.Geometry.PointwiseRoundBochner
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Gap.Recovery.RoundSkew
public import Gap.Geometry.CorrectedDivergence
public import Gap.Endpoint.WeakPositiveTrace


/- Original independently audited shadow block: GapChallenge.Core.Components.Trace -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Components
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

open YauGap.Moving YauGap.Recovery YauGap.Endpoint YauGap.Comparison
variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {S : CommonPhysicalSources hn p h s ι}
  (B : Transport.Range S c C T)

def traceConstant (C : ℝ) :=
  (2 + 4/(1-(2 : ℝ)^(-(49/200 : ℝ)))^2) * (24*C*Real.exp 1935000)

end YauGap.Components

end
end

/- Original independently audited shadow block: GapChallenge.Core.Mixed.Exterior -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

abbrev Form (n : ℕ) := Lp (Amb n) 2 (round n)
abbrev Two (n : ℕ) := Lp (TensorCoordinates n) 2 (round n)

/-- Both orders of each pair are kept in the array. -/
def alternation : End n →ₗ[ℝ] TensorCoordinates n where
  toFun T := WithLp.toLp _ fun ij =>
    let b := EuclideanSpace.basisFun (Fin (n+2)) ℝ
    ⟪b ij.2, T (b ij.1)⟫_ℝ - ⟪b ij.1, T (b ij.2)⟫_ℝ
  map_add' S T := by ext ⟨i,j⟩; simp [inner_add_right]; ring
  map_smul' c T := by ext ⟨i,j⟩; simp [real_inner_smul_right,mul_sub]

def classOf {α : Amb n → Amb n} (hα : ContDiff ℝ ∞ α) : Form n :=
  (Moving.memLp_roundSupport (round_support n) hα.continuous).toLp α

def dClass {α : Amb n → Amb n} (hα : ContDiff ℝ ∞ α) : Two n :=
  (Moving.memLp_roundSupport (round_support n)
    (alternation.continuous_of_finiteDimensional.comp (contDiff_covD hα).continuous)).toLp _

def dNorm (d : Two n) : ℝ := Real.sqrt ((1/2 : ℝ)*‖d‖^2)

/-- Graph closure in the two volume L² spaces. The stress and all scales are
absent from the domain, and the derivative is the antisymmetric derivative. -/
def Exterior (q : Form n) (d : Two n) : Prop :=
  ∃ β : ℕ → Amb n → Amb n, ∃ hs : ∀ j, ContDiff ℝ ∞ (β j),
    (∀ j, Tangent (β j)) ∧ Tendsto (fun j => classOf (hs j)) atTop (𝓝 q) ∧
      Tendsto (fun j => dClass (hs j)) atTop (𝓝 d)

end YauGap.Mixed

end
end

/- Original independently audited shadow block: GapChallenge.Core.Mixed.Graph -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Mixed
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint
variable {n : ℕ} {A : Amb n → End n} {ρ a b f g u w z : Amb n → ℝ}
  {α η : Amb n → Amb n} {s : ℝ}

def bound (ρ : Amb n → ℝ) (A : Amb n → End n) (s : ℝ) (q : Form n) (d : Two n) :=
  Real.sqrt (intrinsic ρ A q) + Real.sqrt s * (‖q‖ + dNorm d)

end YauGap.Mixed

end
end

/- Original independently audited shadow block: GapChallenge.Core.RankOne.Graph -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.RankOne
open scoped ENNReal
open YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

abbrev ValueJet (n : ℕ) := WithLp 2 (Amb n × TensorCoordinates n)

def valueJet (Y : Amb n → Amb n) (x : Amb n) : ValueJet n :=
  WithLp.toLp 2 (Y x, derivative Y x)

theorem valueJet_cont {Y : Amb n → Amb n} (hY : ContDiff ℝ ∞ Y) :
    Continuous (valueJet Y) :=
  (WithLp.prod_continuous_toLp 2 (Amb n) (TensorCoordinates n)).comp
    (hY.continuous.prodMk (derivative_continuous hY))

end YauGap.RankOne

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transport.Normalization -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)


def transportConstant (C : ℝ) := massConstant C*((3/2:ℝ)*C*(100/49))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]


end YauGap.Transport

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transport.Vector -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def integrateHeat (u : ℝ) (σ : Measure (Amb n)) (v : Amb n → E) (x : Amb n) :=
  ∫ l in Ioo 0 u, ∫ y, kernel n l x y • v y ∂σ

end YauGap.Transport

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transport.Summed -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v : ℝ × Amb n → E} {Y : ℝ → Amb n → E}

def projected (s r T : ℝ) (ρ : Amb n → ℝ) (Y : ℝ → Amb n → E) (x : Amb n) :=
  s⁻¹ • ∫ t, integrateHeat (r*t) (weighted ρ) (Y t) x ∂logTime T

end YauGap.Transport

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transport.Ratio -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v : ℝ × Amb n → E} {Y : ℝ → Amb n → E}

def sourceCost (S : CommonPhysicalSources hn p h s ι) (T : ℝ) (Y : ℝ → Amb n → E) :=
  ∫⁻ t, ∫⁻ y, ‖Y t y‖ₑ^2 / ENNReal.ofReal (S.weight y) ∂weighted ρ ∂logTime T

def centralSource (S : CommonPhysicalSources hn p h s ι) (c C T : ℝ)
    (Y : ℝ → Amb n → E) : Prop :=
  ∀ᵐ t ∂logTime T, ∀ᵐ y ∂weighted ρ, y ∉ centralBand c C s S.scale t → Y t y = 0

end YauGap.Transport

end
end

/- Original independently audited shadow block: GapChallenge.Core.Transport.ZeroSet -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Transport
open scoped ENNReal
open YauGap.Comparison YauGap.Transfer YauGap.Heat
open YauGap.Geometry YauGap.Selection YauGap.Recovery YauGap.Endpoint YauGap.Moving
variable {n : ℕ} {A U : Amb n → End n} {ρ F G L b w p W f g u : Amb n → ℝ}
  {s δ M K H : ℝ}

variable {hn : 0 < n} {p : RoundDensityBounds ρ} {h : SmoothPair ρ A} {ι : Type*}
  {c C T D t l r : ℝ} {Z : ℝ → Amb n → ℝ}
  {S : CommonPhysicalSources hn p h s ι}
variable (B : Range S c C T)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {v : ℝ × Amb n → E} {Y : ℝ → Amb n → E}


def commonGradient (S : CommonPhysicalSources hn p h s ι) (x : Amb n) :=
  ∑ i ∈ S.indices, S.c i • obstacleWeightedGrad (S.component i).b p (S.component i).u x

open scoped TensorProduct

end YauGap.Transport

end
end

/- Original independently audited shadow block: GapChallenge.Endpoint.CommonPruneZero -/
section
@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Moving Selection
open scoped ENNReal Topology

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {s : ℝ} {ι : Type*}


/-- Identically zero sources can be erased without changing either
part of the corrected heat, its reference law, or its saturated scale. -/
def CommonPhysicalSources.pruneZero (X : CommonPhysicalSources hn p pair s ι) :
    CommonPhysicalSources hn p pair s ι := by
  classical
  refine { X with
    indices := X.indices.filter fun i => weightedH2Value p (X.component i).q ≠ 0
    positive := fun i hi => X.positive i (Finset.mem_filter.mp hi).1
    within_times := fun i hi => X.within_times i (Finset.mem_filter.mp hi).1
    nontrivial := ?_ }
  obtain ⟨i,hi,hq⟩ := X.nontrivial
  exact ⟨i,Finset.mem_filter.mpr ⟨hi,hq⟩,hq⟩

end YauGap.Endpoint

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonLocalTensorTimeBudget -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection
  YauGap.Recovery YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonBandLength (c C : ℝ) : ℝ :=
  8*Real.log (C/c)+Real.log ((2^52 : ℝ)*C/c)/48

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Endpoint.SkewIntrinsicProducts -/
section
@[expose] public noncomputable section

namespace YauGap.Endpoint

open MeasureTheory Filter Set Geometry Moving Selection Recovery Mixed InnerProductSpace
open scoped ContDiff Topology ENNReal InnerProductSpace

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}

/-- Intrinsic energy of a pointwise physical derivative. -/
def weakStressEnergyDensity (A : Amb n → End n) (d : Amb n → Amb n) (x : Amb n) : ℝ :=
  ⟪A x (d x),d x⟫_ℝ

end YauGap.Endpoint

end
end
