module
public import GapChallenge.Shards.Part10
public import Gap.Geometry.CommonScaleGradientTime
public import Gap.Endpoint.ActualTemporalActivation
public import Gap.Moving.TimeAbsorption
public import Gap.Angular.CommonPotentialWeakEarly
public import Gap.Moving.PrimitiveMellin
public import Gap.Angular.CommonWeakInitial
public import Gap.Angular.CommonPotentialWeakLate
public import Gap.Moving.ActualMovingTrace
public import Gap.Recovery.CommonWeight
public import Gap.Geometry.CommonPhysicalTimeScore
public import Gap.Moving.MovingTimeContinuity
public import Gap.Moving.ActualPrimitiveMeasurable
public import Gap.Moving.ActualTimeScoreMeasurable
public import Gap.Angular.MovingDualBandApprox
public import Gap.Angular.ActualSingleCentralTrace
public import Gap.Angular.RoundLengthTrace
public import Gap.Geometry.RankThreeStabilizer
public import Gap.Geometry.TensorHeatCovariance
public import Gap.Angular.DyadicRankThreeTrace
public import Gap.Geometry.TensorGradientTrace
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Gap.Moving.ActualScaleJointDerivative
public import Gap.Geometry.CommonMovingGradientDeriv
public import Gap.Geometry.CommonAuxiliaryScore
public import Gap.Moving.StressHeatPointBounds
public import Gap.Moving.PrimitiveGradientODE
public import Gap.Moving.PrimitiveGradientIntegrable
public import Gap.Geometry.CommonPhysicalEarlyLinear
public import Gap.Moving.ActualAuxiliaryTimeBudget
public import Gap.Endpoint.CommonScaleVolumeDensity
public import Gap.Geometry.CommonTailGradientBudget
public import Gap.Geometry.CommonBandHeatUniform
public import Gap.Moving.StressHeatSourceMoments
public import Gap.Moving.ActualAuxiliaryZeroBandMoment
public import Gap.Endpoint.CommonLawMassBudget
public import Gap.Moving.ActualBandJointMeasure
public import Gap.Geometry.CommonParetoMoment
public import Gap.Moving.ParetoPhysicalTime
public import Gap.Moving.HeatErrorMoments
public import Gap.Moving.PositivePrimitiveSymmetric
public import Gap.Geometry.CommonPrimitiveNormalBudget
public import Gap.Moving.ParetoPrimitive
public import Gap.Moving.SharpHighObstacleStrain
public import Gap.Moving.PositiveIntegralSquare
public import Gap.Moving.PrimitiveNormalBudget
public import Gap.Moving.EarlyObstacleMassBudget
public import Gap.Geometry.CommonHighSourceMoment
public import Gap.Angular.ProjectedScore
public import Gap.Moving.ActualPrimitiveTime
public import Gap.Moving.ActualScaleUniformJet
public import Gap.Moving.ActualCentralProfileZero
public import Gap.Moving.ActualTimeAbsorptionLog
public import Gap.Moving.LogTimeFubini
public import Gap.Moving.TimeEnergyIntegralSplit
public import Gap.Geometry.WeakAngularRotationActions
public import Gap.Geometry.WeakRotationPairHeat
public import Gap.Moving.UniformJetProduct
public import Gap.Geometry.WeakRotationPairBorel
public import Gap.Moving.WeightedGraphIdentities
public import Gap.Geometry.HalfGraphTools
public import Gap.Moving.SignedParetoPrimitive
public import Gap.Moving.CrossingJets
public import Gap.Moving.BandHeatPair
public import Gap.Moving.HighSourceMoment
public import Gap.Moving.ObstacleComparison
public import Gap.Moving.CentralPrimitiveGradientSplit
public import Gap.Moving.EarlyAuxiliaryZeroGradient
public import Gap.Moving.LogTimeScoreProduct
public import Gap.Moving.ObstacleForcing
public import Gap.Moving.LogDoubleAbsolute
public import Gap.Geometry.CommonHighBandPair
public import Gap.Moving.ClippedParetoPhysicalTime
public import Gap.Angular.ActualCommonHighCutoffBorel
public import Gap.Geometry.CommonPrimitiveHighBounds
public import Gap.Moving.CompactHeatMoment
public import Gap.Moving.LogSignedAngular
public import Gap.Moving.LogBandLength
public import Gap.Geometry.SmoothVolumeDensity
public import Gap.Selection.LpJointRepresentative
public import Gap.Moving.ActualPrimitivePairBudget
public import Gap.Moving.ActualLogTimeDrift
public import Gap.Moving.SmoothLogApprox
public import Gap.Angular.MovingDualTransition
public import Gap.Angular.MovingDualParetoSum
public import Gap.Endpoint.ActualActivationSupport
public import Gap.Angular.ActualSingleW16Partition
public import Gap.Angular.W3FinalAbsorption
public import Gap.Angular.CommonHighBandBorel
public import Gap.Angular.ActualCommonMovingDualBandApprox
public import Gap.Moving.ObstacleLinkedBudget
public import Gap.Angular.SingleWeightTimeChoice
public import Gap.Endpoint.CommonScaleMassReduction
public import Gap.Endpoint.PositivePrimitiveAlgebra
public import Gap.Endpoint.WeakCutoffHeatAbsorption
public import Gap.Endpoint.ActivationCutoffs
public import Gap.Geometry.RoughHeatSecondDerivativeBound
public import Gap.Moving.PositiveStressPrimitive
public import Gap.Moving.ActualPrimitiveHighBounds
public import Gap.Angular.W16SquareRootBudget
public import Gap.Moving.ActualCrossingBudget
public import Gap.Moving.ActualLogScale
public import Gap.Moving.ActualScalePrimitive
public import Gap.Core.Heat
public import Gap.Paper.FixedRankIsometry
public import Gap.Paper.FixedRankLieGreen
public import Gap.Geometry.TensorHeatDifferentiation


/- Original independently audited shadow block: GapChallenge.Geometry.CommonM5Mass -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonM5MassCoeff (ε M : ℝ) :=
  (145+8*Real.exp 2/ε+commonAuxiliaryCorrectionCoeff ε)*M^2

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonScalarPrimitiveSup -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Transport YauGap.Heat
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Geometry

variable {n : ℕ} {ρ W : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonScalarHeatPrimitive (n : ℕ) (τ : Measure (Amb n)) (g : ℝ → Amb n → ℝ)
    (r T : ℝ) (x : Amb n) :=
  ∫ t,Transport.integrateHeat (r*t) τ (g t) x ∂logTime T

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.Proposition83 -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Geometry YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint YauGap.Comparison YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace YauGap.Paper

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

structure CommonMovingTraceBounds (X : CommonPhysicalSources hn p pair s ι)
    (c C T K A₀ : ℝ) : Prop where
  logRates : ∀ t ∈ Ioc 0 T, ∀ x, ‖x‖ = Real.sqrt n →
    0 < X.scale t x ∧
    (-48 ≤ t*deriv (fun l => Real.log (X.scale l x)) t ∧ t*deriv (fun l => Real.log (X.scale l x)) t ≤ 96) ∧
    ‖gradS (Real.log ∘ X.scale t) x‖ ≤ 68/Real.sqrt t ∧ |lapS (Real.log ∘ X.scale t) x| ≤ 9360/t
  occupation : ∀ j : ℤ, ∀ x, ‖x‖ = Real.sqrt n →
    volume {w : ℝ | Real.exp w ≤ T ∧ (2:ℝ)^j*s ≤ X.scale (Real.exp w) x ∧
      X.scale (Real.exp w) x < (2:ℝ)^(j+1)*s} ≤
        ENNReal.ofReal (8*Real.log 2+Real.log (2^53:ℝ)/48)
  gradient : (∫⁻ t,∫⁻ x in centralBand c C s X.scale t,
    ENNReal.ofReal (commonNormalizedScaleStressEnergy X t x) ∂X.law ∂logTime T) ≤ ENNReal.ofReal (A₀*K)
  heat : ∀ t ∈ Ioc 0 T, ∀ l ∈ Ioc 0 t, ∀ x, ‖x‖ = Real.sqrt n →
    let σ := X.law.restrict (centralBand c C s X.scale t)
    let B := logBandDistance (Real.log (c*s)) (Real.log (C*s)) (Real.log (X.scale t x))
    measureHeat σ l x ≤ (24*C*Real.exp 1935000)*(s/t)*(t/l)^(51/100:ℝ)*Real.exp (-(B^2/245760000))
  volumeBound : (∫⁻ t,ENNReal.ofReal (s/t)*(round n) (centralBand c C s X.scale t) ∂logTime T) ≤
    ENNReal.ofReal (A₀*K)
  trace : ∀ t ∈ Ioc 0 T, ∀ r ∈ Ioc 0 1, ∀ f : Amb n → ℝ, ContDiff ℝ ∞ f →
    (∫ x in centralBand c C s X.scale t, f x^2 ∂X.law) ≤
      Components.traceConstant C*s*r^(49/100:ℝ)*scalarFirstEnergy (r*t) f

end YauGap.Paper

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.TensorHeatLemma24 -/
section
@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace YauGap.Paper

open YauGap.Geometry YauGap.Selection YauGap.Recovery

/-- The smooth domain of the two true tensor semigroups on the sphere. -/
def SmoothSymmetricRoundTensor {n : ℕ} (V : Amb n → End n) : Prop :=
  ContDiff ℝ ∞ V ∧ TangentRoundTensor V ∧
    ∀ x, ‖x‖ = Real.sqrt (n : ℝ) → ∀ a b, ⟪a,V x b⟫_ℝ = ⟪b,V x a⟫_ℝ

/-- The two formulas (T13), with all contractions intrinsic on the scaled sphere. -/
def TensorHeatDivergence {n : ℕ} (hn : 0 < n) (V : Amb n → End n) : Prop :=
  (∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    divTensor (roughLapTensor V) x =
      roughLapVector (divTensor V) x + (((n : ℝ)+2)/(n : ℝ)) • divTensor V x -
        (2/(n : ℝ)) • gradS (roundTensorTrace V) x) ∧
  (∀ t : NNReal, ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    (∀ y, ‖y‖ = Real.sqrt (n : ℝ) → divTensor V y = gradS (roundTensorTrace V) y) →
    divTensor (roundRoughHeat hn t V) x =
      roughDivergenceFactor n (t : ℝ) • gradS (scalarRotationHeat hn t (roundTensorTrace V)) x)

/-- The real tensor half of (T15) with a common dimension-free constant. -/
def TensorHeatSmoothing {n : ℕ} (hn : 0 < n) (C : ℝ) (V : Amb n → End n) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    let U := roundRoughHeat hn (Real.toNNReal t) V
    (2*t*Real.exp (-C*t)*tensorGradientSq U x ≤
      heatApply (Heat.kernel n) t (fun y => hsSq (V y)) x - hsSq (U x)) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ y, ‖y‖ = Real.sqrt (n : ℝ) → ‖Geometry.tensorCoordinates (V y)‖ ≤ M) →
      Real.sqrt (tensorGradientSq U x) ≤ C*M/Real.sqrt t ∧
      Real.sqrt (tensorHessianSq U x) ≤ C*M/t

/-- The real scalar half of (T15) with the same constant. -/
def ScalarHeatSmoothing {n : ℕ} (C : ℝ) (f : Amb n → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x, ‖x‖ = Real.sqrt (n : ℝ) →
    let u := heatApply (Heat.kernel n) t f
    (2*t*Real.exp (-C*t)*‖gradS u x‖^2 ≤
      heatApply (Heat.kernel n) t (fun y => f y^2) x - u x^2) ∧
    ∀ M : ℝ, 0 ≤ M → (∀ y, ‖y‖ = Real.sqrt (n : ℝ) → |f y| ≤ M) →
      ‖gradS u x‖ ≤ C*M/Real.sqrt t ∧
      ‖Geometry.tensorCoordinates (hessS u x)‖ ≤ C*M/t

end YauGap.Paper

end
end

/- Original independently audited shadow block: GapChallenge.Moving.SingleWeightBounds -/
section
@[expose] public noncomputable section
open MeasureTheory Set Filter Function InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace YauGap.Moving
open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection YauGap.Endpoint

/-- The original central gradients and both original angles, in log time. -/
def singleWeightW3 {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n}
    (hn : 0 < n) (W : Amb n → ℝ) (σ : Measure (Amb n))
    (v : ℝ → Amb n → ℝ) (s c C T : ℝ) : ℝ≥0∞ :=
  let Ω t := centralBand c C s v t
  let Q w x := (movingPrimitiveEnergy A v (Real.exp w) x+
    ⟪A x (gradS (v (Real.exp w)) x),gradS (v (Real.exp w)) x⟫_ℝ)/s
  let I p := RoundNormal.angularI n hn ρ A (p.2*Real.exp p.1)
    (((Ω (Real.exp p.1)).indicator W) ∘ radial n) (W ∘ radial n)
  let J p := RoundNormal.angularIHat n hn ρ A (p.2*Real.exp p.1)
    (((Ω (Real.exp p.1)).indicator W) ∘ radial n) (W ∘ radial n)
  (∫⁻ w in Iic (Real.log T),∫⁻ x,ENNReal.ofReal (Q w x) ∂σ.restrict (Ω (Real.exp w)))+
    Comparison.average T (fun p => ENNReal.ofReal (I p))+
    Comparison.average T (fun p => ENNReal.ofReal (J p))

end YauGap.Moving

end
end

/- Original independently audited shadow block: GapChallenge.Paper.AbsoluteDensity -/
section
@[expose] public noncomputable section
open MeasureTheory Set
open scoped ContDiff
namespace YauGap.Paper
open YauGap.Geometry YauGap.Heat YauGap.Selection YauGap.Recovery

variable {n : ℕ}

def heatMass (τ : Measure (Amb n)) (t : ℝ) (x : Amb n) : ℝ :=
  ∫ y, kernel n t x y ∂τ

end YauGap.Paper

end
end

/- Original independently audited shadow block: GapChallenge.Paper.AngularEnergy -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Selection YauGap.Endpoint

def primitiveRep {n : ℕ} (hn : 0 < n) (ρ G u : Amb n → ℝ) (t : ℝ) (x : Amb n) :=
  u x - scalarRotationHeat hn (Real.toNNReal t) u x + t * (∫ y,G y ∂weighted ρ)

def AngularIdentity {n : ℕ} (hn : 0 < n) (ρ : Amb n → ℝ) (A : Amb n → End n)
    (G u : Amb n → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∫ x, u x ∂round n) = 0 ∧
  (∀ x, ‖x‖ = Real.sqrt n → -lapS u x = ρ x*G x - (∫ y,G y ∂weighted ρ)) ∧
  Real.sqrt (∫ x, ‖gradS u x‖^2 ∂round n) ≤ C*Real.sqrt (massSq (weighted ρ) G) ∧
  ∀ t : ℝ, 0 < t →
    let J := primitiveRep hn ρ G u t
    (∀ x, ‖x‖ = Real.sqrt n → J x = roundHeatPrimitive n t (fun y => ρ y*G y) x) ∧
    chargeAngularAt hn (Real.toNNReal t) ρ A G =
      normalDefect ρ A G +
        (chargeCorrectedPair hn 0 ρ A G u - chargeCorrectedPair hn (Real.toNNReal t) ρ A G u) -
        2 * mixedEnergy (weighted ρ) A G J +
        (∫ x, G x * roundHeatPrimitive n t (fun y => ρ y*G y) x ∂weighted ρ) -
        t * (∫ x, G x ∂weighted ρ)^2

end YauGap.Paper

end
end

/- Original independently audited shadow block: GapChallenge.Paper.Clipping -/
section
@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace
namespace YauGap.Paper
open YauGap.Geometry YauGap.Selection YauGap.Endpoint YauGap.Moving

def Clipping {I : ℕ → Input} {B : ℝ} (r : CommonTestResponses I B) : Prop :=
  ∃ D C : ℝ, 0 ≤ D ∧ 0 ≤ C ∧ ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
  ∃ p : ∀ i, RoundDensityBounds (I i).ρ, ∀ᶠ i in atTop,
    (∀ (H : Amb (I i).dim → ℝ) (dH : Amb (I i).dim → Amb (I i).dim),
      VolumeHOne H dH →
      clipRegionBudget (I i).dim (I i).ρ (I i).A (r.s i) (r.a i) H ≤
        D * sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H dH +
          ε i * (1 + sobolevFormNorm (I i).dim (I i).ρ (I i).A (r.s i) H dH)) ∧
     (let hn : 0 < (I i).dim := by have := (I i).dim_ge; omega
      let h := (I i).pair
      let a := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.a i) (r.smooth i).2.1
      let b := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.b i) (r.smooth i).2.2.1
      let c := smoothRoundH2 (round (I i).dim) (round_support (I i).dim) (r.c₂ i) (r.smooth i).2.2.2
      let M := actualAmplitudeMajorant hn (p i) h (r.scale_pos i) a b c
      let V := weightedH2Value (p i)
      let X := weightedH2X (p i) h.1.continuous (r.s i)
      graphClipNorm (p i) h (r.s i) M ≤ C ∧
      (∀ᵐ x ∂weighted (I i).ρ, |r.a i x| + |r.b i x| ≤ V M x) ∧
      (∀ᵐ x ∂weighted (I i).ρ, -(V M x) ≤ X M x))


end YauGap.Paper

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankSemigroup -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1600000
variable {n k:ℕ}

theorem fixedRankRotationHeat_semigroup (hn : 0 < n) (s t : NNReal)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) (x : Amb n) :
    fixedRankRotationHeat hn (s+t) V x = fixedRankRotationHeat hn t (fixedRankRotationHeat hn s V) x := by
  let μ := tensorHeatLaw n hn s
  let ν := tensorHeatLaw n hn t
  let : IsProbabilityMeasure μ := tensorHeatLaw_probability hn s
  let : IsProbabilityMeasure ν := tensorHeatLaw_probability hn t
  let : IsFiniteMeasure μ := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : IsFiniteMeasure ν := ⟨by rw [measure_univ]; exact ENNReal.one_lt_top⟩
  let : SigmaFinite μ := IsFiniteMeasure.toSigmaFinite μ
  let : SigmaFinite ν := IsFiniteMeasure.toSigmaFinite ν
  let : SFinite μ := inferInstance
  let : SFinite ν := inferInstance
  have he : tensorHeatLaw n hn (s+t) = μ ∗ₘ ν := rotationHeatProbability_convolution
    (EuclideanSpace.basisFun (Fin (n+2)) ℝ) (show 0 < (n : ℝ) by exact_mod_cast hn) s t
  have hC (y : Amb n) : Continuous (fun g : TensorRotationGroup n => rotateFixedRank g V y) := by
    let I : TensorRotationGroup n → Amb n × TensorRotationGroup n := fun g => (y,g)
    let W : Amb n × TensorRotationGroup n → FixedRank n k := fun p => rotateFixedRank p.2 V p.1
    change Continuous (W ∘ I)
    exact (rotateFixedRank_joint_continuous hV).comp
      (show Continuous I from continuous_const.prodMk continuous_id)
  have hi : Integrable (fun g : TensorRotationGroup n => rotateFixedRank g V x) (μ ∗ₘ ν) := by
    rw [← he]
    exact (hC x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold fixedRankRotationHeat
  rw [he,integral_mconv hi]
  let F := fun p : TensorRotationGroup n × TensorRotationGroup n => rotateFixedRank (p.1*p.2) V x
  have hF : Continuous F := (hC x).comp continuous_mul
  have hFn : Integrable F (μ.prod ν) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ h, ∫ g, F (h,g) ∂ν ∂μ) = _
  rw [integral_integral_swap hFn]
  apply integral_congr_ae
  apply ae_of_all
  intro g
  change (∫ h, rotateFixedRank (h*g) V x ∂μ) =
    fixedRankPullback (g : End n) (∫ h, rotateFixedRank h V ((g : End n) x) ∂μ)
  have hi' : Integrable (fun h : TensorRotationGroup n => rotateFixedRank h V ((g : End n) x)) μ :=
    (hC _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← (fixedRankPullback (g : End n)).integral_comp_comm hi']
  apply integral_congr_ae
  exact ae_of_all _ fun h => (rotateFixedRank_comp g h V x).symm

/-- Actual simultaneous projection on all covariant slots. -/
def TangentFixedRank (V:Amb n→FixedRank n k):Prop:=
  ∀x,‖x‖=Real.sqrt n→fixedRankPullback (proj x) (V x)=V x

theorem fixedRankProject_idempotent (hn:0<n){x:Amb n}(hx:‖x‖=Real.sqrt n)(V:FixedRank n k):
    fixedRankPullback (proj x) (fixedRankPullback (proj x) V)=fixedRankPullback (proj x) V:=by
  rw [fixedRankPullback_comp]
  have he:proj x*proj x=proj x:=by ext1 u;exact proj_idempotent hn hx u
  rw [he]

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankHeatPDE -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000
variable {n k:ℕ}

theorem coordinateRotation_fixedRankProbe_deriv2 (a b x:Amb n)
    {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)(L:FixedRank n k→L[ℝ]ℝ):
    deriv (deriv (fun t=>L (rotateFixedRank (coordinateRotation a b t) V x))) 0=
      L (fixedRankLieDerivative (planeKilling a b) (fixedRankLieDerivative (planeKilling a b) V) x):=by
  let K:=planeKilling a b
  have hEq:deriv (fun t=>L (rotateFixedRank (coordinateRotation a b t) V x))=
      fun t=>L (rotateFixedRank (coordinateRotation a b t) (fixedRankLieDerivative K V) x):=by
    funext t
    exact (L.hasFDerivAt.comp_hasDerivAt t (coordinateRotation_fixedRank_derivative a b x hV t)).deriv
  rw [hEq]
  have hD:=coordinateRotation_fixedRank_derivative_zero a b x (fixedRankLieDerivative_contDiff K hV)
  exact (L.hasFDerivAt.comp_hasDerivAt 0 hD).deriv

theorem fixedRankProbe_Casimir_at_identity {V:Amb n→FixedRank n k}(hV:ContDiff ℝ ∞ V)
    (x:Amb n)(L:FixedRank n k→L[ℝ]ℝ):
    let F:=fun g:TensorRotationGroup n=>L (rotateFixedRank g V x)
    rotationLaplacian (EuclideanSpace.basisFun (Fin (n+2)) ℝ) n F (1:TensorRotationGroup n)=
      L (fixedRankCasimir V x):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let K:=fun i j=>planeKilling (e i) (e j)
  let F:=fun g:TensorRotationGroup n=>L (rotateFixedRank g V x)
  let H:=fun i j=>fixedRankLieDerivative (K i j) (fixedRankLieDerivative (K i j) V) x
  have he(p:Fin (n+2)×Fin (n+2)):
      deriv (deriv (F ∘ rotationPath e p (1:TensorRotationGroup n))) 0=L (H p.1 p.2):=by
    unfold rotationPath
    simp only [mul_one,F]
    exact coordinateRotation_fixedRankProbe_deriv2 (e p.1) (e p.2) x hV L
  change rotationLaplacian e n F (1:TensorRotationGroup n)=_
  unfold rotationLaplacian
  simp_rw [he]
  rw [Fintype.sum_prod_type]
  have hSum:(∑i,∑j,L (H i j))=L (∑i,∑j,H i j):=by simp only [map_sum]
  change (1/(2*(n:ℝ)))*(∑i,∑j,L (H i j))=L ((1/(2*(n:ℝ)))•∑i,∑j,H i j)
  rw [hSum,map_smul,smul_eq_mul]

theorem fixedRankHeat_probe_derivative_zero (hn:0<n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n)(L:FixedRank n k→L[ℝ]ℝ):
    HasDerivWithinAt (fun t:ℝ=>L (fixedRankRotationHeat hn (Real.toNNReal t) V x))
      (L (fixedRankCasimir V x)) (Ici 0) 0:=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  let C:End n→FixedRank n k:=fun T=>fixedRankPullback T (V (T x))
  let f:End n→ℝ:=fun T=>L (C T)
  let F:TensorRotationGroup n→ℝ:=fun g=>L (rotateFixedRank g V x)
  let i:End n→Amb n×End n:=fun T=>(x,T)
  let W:Amb n×End n→FixedRank n k:=fun p=>fixedRankPullback p.2 (V (p.2 p.1))
  have hi:ContDiff ℝ ∞ i:=contDiff_const.prodMk contDiff_id
  have hC:ContDiff ℝ ∞ C:=show ContDiff ℝ ∞ (W ∘ i) from
    (fixedRankPullback_contDiff_param hV).comp hi
  have hf:ContDiff ℝ 2 f:=(L.contDiff.comp hC).of_le (by simp)
  have hd:=rotationHeat_derivative_smooth_probe_at_zero hn hf
  change HasDerivWithinAt (fun t=>∫g,f (g:End n)∂tensorHeatLaw n hn (Real.toNNReal t))
    (rotationLaplacian e n (fun g:TensorRotationGroup n=>f (g:End n)) 1) (Ici 0) 0 at hd
  have hF:(fun g:TensorRotationGroup n=>f (g:End n))=F:=rfl
  rw [hF,fixedRankProbe_Casimir_at_identity hV x L] at hd
  have hEq:(fun t:ℝ=>L (fixedRankRotationHeat hn (Real.toNNReal t) V x))=
      fun t=>∫g,F g∂tensorHeatLaw n hn (Real.toNNReal t):=by
    funext t
    let μ:=tensorHeatLaw n hn (Real.toNNReal t)
    let : IsFiniteMeasure μ:=⟨by rw [measure_univ];exact ENNReal.one_lt_top⟩
    let I:TensorRotationGroup n→Amb n×TensorRotationGroup n:=fun g=>(x,g)
    let G:Amb n×TensorRotationGroup n→FixedRank n k:=fun p=>rotateFixedRank p.2 V p.1
    have hG:Continuous (G ∘ I):=(rotateFixedRank_joint_continuous hV).comp
      (show Continuous I from continuous_const.prodMk continuous_id)
    have hj:Integrable (fun g:TensorRotationGroup n=>rotateFixedRank g V x) μ:=
      hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change L (∫g,rotateFixedRank g V x∂μ)=∫g,L (rotateFixedRank g V x)∂μ
    exact (L.integral_comp_comm hj).symm
  rw [hEq]
  exact hd

theorem fixedRankHeat_derivative_zero (hn:0<n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n):
    HasDerivWithinAt (fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) V x)
      (fixedRankCasimir V x) (Ici 0) 0:=by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  apply hasFDerivWithinAt_euclidean.mpr
  intro a
  let L:FixedRank n k→L[ℝ]ℝ:=PiLp.proj 2 (fun _:Fin k→Fin (n+2)=>ℝ) a
  exact (fixedRankHeat_probe_derivative_zero hn hV x L).hasFDerivWithinAt

theorem fixedRankHeat_derivative_right (hn:0<n){V:Amb n→FixedRank n k}
    (hV:ContDiff ℝ ∞ V)(x:Amb n){s:ℝ}(hs:0≤s):
    HasDerivWithinAt (fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) V x)
      (fixedRankCasimir (fixedRankRotationHeat hn (Real.toNNReal s) V) x) (Ici s) s:=by
  let W:=fixedRankRotationHeat hn (Real.toNNReal s) V
  have hW:ContDiff ℝ ∞ W:=fixedRankRotationHeat_contDiff hn _ hV
  have hD:=fixedRankHeat_derivative_zero hn hW x
  have hInner:HasDerivAt (fun t:ℝ=>t-s) (1-0) s:=(hasDerivAt_id s).sub (hasDerivAt_const s s)
  have hMap:MapsTo (fun t=>t-s) (Ici s) (Ici 0):=fun t ht=>sub_nonneg.mpr ht
  have hC:=hD.scomp_of_eq s hInner.hasDerivWithinAt hMap (sub_self s).symm
  simp only [sub_zero,one_smul] at hC
  have he:EqOn ((fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) W x) ∘ (fun t=>t-s))
      (fun t:ℝ=>fixedRankRotationHeat hn (Real.toNNReal t) V x) (Ici s):=by
    intro t ht
    have ht':0≤t-s:=sub_nonneg.mpr ht
    have hh:=fixedRankRotationHeat_semigroup hn (Real.toNNReal s) (Real.toNNReal (t-s)) hV x
    rw [←Real.toNNReal_add hs ht',show s+(t-s)=t by ring] at hh
    exact hh.symm
  exact hC.congr he.symm (he self_mem_Ici).symm

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankSmoothFamily -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000
variable {n k:ℕ}

theorem fixedRankPullback_smooth {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    {A:E→End n}{V:E→FixedRank n k}(hA:ContDiff ℝ ∞ A)(hV:ContDiff ℝ ∞ V):
    ContDiff ℝ ∞ (fun p=>fixedRankPullback (A p) (V p)):=by
  let e:=EuclideanSpace.basisFun (Fin (n+2)) ℝ
  apply contDiff_euclidean.mpr
  intro a
  have he(p:E):(fixedRankPullback (A p) (V p)).ofLp a=
      ∑b,(V p).ofLp b*∏j,⟪e (b j),A p (e (a j))⟫_ℝ:=by
    rw [fixedRankPullback_apply]
    apply Finset.sum_congr rfl
    intro b _
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact fixedRankAmbientMatrix_apply (A p) (b j) (a j)
  simp_rw [he]
  apply ContDiff.sum
  intro b _
  refine ((contDiff_euclidean.mp hV) b).mul (contDiff_prod fun j _=>?_)
  exact (contDiff_const (c:=e (b j))).inner ℝ (hA.clm_apply contDiff_const)

theorem fixedRankLieDerivative_smooth_family (K:End n)
    {W:Amb n→End n→FixedRank n k}(hW:ContDiff ℝ ∞ (Function.uncurry W)):
    ContDiff ℝ ∞ (Function.uncurry (fun x B=>fixedRankLieDerivative K (fun y=>W y B) x)):=by
  let H:End n×(Amb n×End n)→FixedRank n k:=fun p=>fixedRankPullback p.1 (W (p.1 p.2.1) p.2.2)
  let I:End n×(Amb n×End n)→Amb n×End n:=fun p=>(p.1 p.2.1,p.2.2)
  have hI:ContDiff ℝ ∞ I:=(contDiff_fst.clm_apply contDiff_snd.fst).prodMk contDiff_snd.snd
  have hH:ContDiff ℝ ∞ H:=fixedRankPullback_smooth contDiff_fst
    (show ContDiff ℝ ∞ (Function.uncurry W ∘ I) from hW.comp hI)
  have hF:ContDiff ℝ ∞ (fun p:Amb n×End n=>fderiv ℝ (fun A:End n=>H (A,p)) 1):=
    contDiff_fderiv_prod_left hH 1
  change ContDiff ℝ ∞ (fun p:Amb n×End n=> (fderiv ℝ (fun A:End n=>H (A,p)) 1) K)
  exact hF.clm_apply contDiff_const

section
variable {E F:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
  [NormedAddCommGroup F][NormedSpace ℝ F]
theorem fixedRankGenericRotation_fderiv (hn : 0 < n) (t : NNReal)
    {k : E → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : E) :
    HasFDerivAt (fun y => ∫ g : TensorRotationGroup n, k y (g : End n) ∂tensorHeatLaw n hn t)
      (∫ g : TensorRotationGroup n,
        fderiv ℝ (fun y => k y (g : End n)) x ∂tensorHeatLaw n hn t) x := by
  let U := fun y (g : TensorRotationGroup n) => k y (g : End n)
  let μ := tensorHeatLaw n hn t
  have hC : Continuous (Function.uncurry U) :=
    hk.continuous.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hD : Continuous (fun p : E × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  have hD' : Continuous (fun p : E × TensorRotationGroup n =>
      fderiv ℝ (fun y => U y p.2) p.1) :=
    hD.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hSlice (g : TensorRotationGroup n) : Differentiable ℝ (fun y => U y g) :=
    (hk.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)
  have hM : μ (univ : Set (TensorRotationGroup n)) ≠ ⊤ := by
    dsimp only [μ]
    rw [measure_univ]
    exact ENNReal.one_ne_top
  have hh := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := μ)
    (F := U) (x₀ := x) (u := univ) (k := univ) (s := univ) univ_mem
    isCompact_univ MeasurableSet.univ hM Subset.rfl hC.continuousOn
    (fun g _ => (hSlice g).differentiableOn) hD'.continuousOn
  simpa only [Measure.restrict_univ] using hh

theorem fixedRankGenericRotation_fderiv_integrable (hn : 0 < n) (t : NNReal)
    {k : E → End n → F} (hk : ContDiff ℝ ∞ (Function.uncurry k)) (x : E) :
    Integrable (fun g : TensorRotationGroup n => fderiv ℝ (fun y => k y (g : End n)) x)
      (tensorHeatLaw n hn t) := by
  have hD : Continuous (fun p : E × End n => fderiv ℝ (fun y => k y p.2) p.1) := by
    apply continuousOn_univ.mp
    have hs : ContDiffOn ℝ (0+1) (Function.uncurry k) (univ ×ˢ univ) :=
      (hk.of_le (by simp)).contDiffOn
    simpa only [univ_prod_univ] using (hs.fderiv_left (n := 0) isOpen_univ).continuousOn
  exact (rotationHeat_compact_param hn t).integrable
    (hD.comp (continuous_const.prodMk continuous_id))

end

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Paper.FixedRankLieAverage -/
section
@[expose] public noncomputable section
namespace YauGap.Geometry
open Filter MeasureTheory Set InnerProductSpace
open scoped ContDiff Topology InnerProductSpace
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {n k:ℕ}

theorem fixedRankLieDerivative_rotation_integral (hn:0<n)(t:NNReal)(K:End n)
    {W:Amb n→End n→FixedRank n k}(hW:ContDiff ℝ ∞ (Function.uncurry W))(x:Amb n):
    fixedRankLieDerivative K (fun y=>∫g:TensorRotationGroup n,W y (g:End n)∂tensorHeatLaw n hn t) x=
      ∫g:TensorRotationGroup n,fixedRankLieDerivative K (fun y=>W y (g:End n)) x∂tensorHeatLaw n hn t:=by
  let μ:=tensorHeatLaw n hn t
  let : IsFiniteMeasure μ:=⟨by rw [measure_univ];exact ENNReal.one_lt_top⟩
  let F (A B:End n):FixedRank n k:=fixedRankPullback A (W (A x) B)
  let I:End n×End n→Amb n×End n:=fun q=>(q.1 x,q.2)
  have hI:ContDiff ℝ ∞ I:=(contDiff_fst.clm_apply contDiff_const).prodMk contDiff_snd
  have hF:ContDiff ℝ ∞ (Function.uncurry F):=fixedRankPullback_smooth contDiff_fst
    (show ContDiff ℝ ∞ (Function.uncurry W ∘ I) from hW.comp hI)
  have he:(fun A:End n=>fixedRankPullback A (∫g:TensorRotationGroup n,W (A x) (g:End n)∂μ))=
      fun A=>∫g:TensorRotationGroup n,F A (g:End n)∂μ:=by
    funext A
    let J:TensorRotationGroup n→Amb n×End n:=fun g=>(A x,(g:End n))
    have hj:Continuous J:=continuous_const.prodMk continuous_subtypeVal
    have hC:Continuous (Function.uncurry W ∘ J):=hW.continuous.comp hj
    have hi:Integrable (fun g:TensorRotationGroup n=>W (A x) (g:End n)) μ:=
      hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    exact ((fixedRankPullback A).integral_comp_comm hi).symm
  have hD:=(fixedRankGenericRotation_fderiv hn t hF (1:End n)).fderiv
  letI:NormedAddCommGroup (End n→L[ℝ]FixedRank n k):=ContinuousLinearMap.toNormedAddCommGroup
  let R:TensorRotationGroup n→(End n→L[ℝ]FixedRank n k):=
    fun g=>fderiv ℝ (fun A=>F A (g:End n)) 1
  have hi:Integrable R μ:=fixedRankGenericRotation_fderiv_integrable hn t hF (1:End n)
  unfold fixedRankLieDerivative
  rw [he,hD]
  change (∫g,R g∂μ) K=∫g,R g K∂μ
  exact ContinuousLinearMap.integral_apply hi K

theorem fixedRankLieDerivative_second_rotation_integral (hn : 0 < n) (t : NNReal) (K : End n)
    {W : Amb n → End n → FixedRank n k} (hW : ContDiff ℝ ∞ (Function.uncurry W)) (x : Amb n) :
    fixedRankLieDerivative K
      (fixedRankLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
        ∂tensorHeatLaw n hn t)) x =
      ∫ g : TensorRotationGroup n, fixedRankLieDerivative K
        (fixedRankLieDerivative K (fun y => W y (g : End n))) x ∂tensorHeatLaw n hn t := by
  let U : Amb n → End n → FixedRank n k := fun x B => fixedRankLieDerivative K (fun y => W y B) x
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := fixedRankLieDerivative_smooth_family K hW
  have he : fixedRankLieDerivative K (fun y => ∫ g : TensorRotationGroup n, W y (g : End n)
      ∂tensorHeatLaw n hn t) = fun x => ∫ g : TensorRotationGroup n, U x (g : End n) ∂tensorHeatLaw n hn t :=
    funext fun x => fixedRankLieDerivative_rotation_integral hn t K hW x
  rw [he]
  exact fixedRankLieDerivative_rotation_integral hn t K hU x

theorem fixedRankLieDerivative_second_heat_joint_continuous (hn : 0 < n) (K : End n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fixedRankLieDerivative K (fixedRankLieDerivative K
      (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2) := by
  let W : Amb n → End n → FixedRank n k := fun x A => fixedRankPullback A (V (A x))
  let U : Amb n → End n → FixedRank n k := fun x A => fixedRankLieDerivative K (fun y => W y A) x
  let U' : Amb n → End n → FixedRank n k := fun x A => fixedRankLieDerivative K (fun y => U y A) x
  have hW : ContDiff ℝ ∞ (Function.uncurry W) := fixedRankPullback_contDiff_param hV
  have hU : ContDiff ℝ ∞ (Function.uncurry U) := fixedRankLieDerivative_smooth_family K hW
  have hU' : ContDiff ℝ ∞ (Function.uncurry U') := fixedRankLieDerivative_smooth_family K hU
  let I : Amb n × TensorRotationGroup n → Amb n × End n := fun p => (p.1,(p.2 : End n))
  have hI : Continuous I := continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
  have hC : Continuous (fun p : Amb n × TensorRotationGroup n => U' p.1 (p.2 : End n)) :=
    Continuous.comp (g := Function.uncurry U') (f := I) hU'.continuous hI
  have he (p : ℝ × Amb n) : fixedRankLieDerivative K (fixedRankLieDerivative K
      (fixedRankRotationHeat hn (Real.toNNReal p.1) V)) p.2 =
      ∫ g : TensorRotationGroup n, U' p.2 (g : End n) ∂tensorHeatLaw n hn (Real.toNNReal p.1) :=
    fixedRankLieDerivative_second_rotation_integral hn (Real.toNNReal p.1) K hW p.2
  simp_rw [he]
  exact tensorHeatLaw_integral_joint_continuous hn hC

theorem fixedRankCasimir_heat_joint_continuous (hn : 0 < n)
    {V : Amb n → FixedRank n k} (hV : ContDiff ℝ ∞ V) :
    Continuous (fun p : ℝ × Amb n => fixedRankCasimir
      (fixedRankRotationHeat hn (Real.toNNReal p.1) V) p.2) := by
  unfold fixedRankCasimir
  dsimp only
  exact (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    fixedRankLieDerivative_second_heat_joint_continuous hn _ hV).const_smul (1/(2*(n : ℝ)))

end YauGap.Geometry

end
end
