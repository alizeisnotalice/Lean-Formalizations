module
public import GapChallenge.Shards.Part08
public import Gap.Angular.CommonPrimitiveBorel
public import Gap.Angular.ActualPrimitiveJetApprox
public import Gap.Moving.ActualPotentialWeakLaplacian
public import Gap.Angular.PrimitiveJetImproper
public import Gap.Endpoint.CommonLogDisplacement
public import Gap.Moving.ActualMovingScore
public import Gap.Moving.WeakObstacleTestLimit
public import Gap.Moving.UniformJetMeasurable
public import Gap.Moving.ObstacleMassBudget
public import Gap.Moving.WeakCutoffHeatTransport
public import Gap.Recovery.RoundHeatHOneSmoothing
public import Gap.Endpoint.ChargeDomination
public import Gap.Moving.SharpHighCutoffApprox
public import Gap.Moving.WeakBivectorTransport
public import Gap.Moving.MovingScoreCS
public import Gap.Moving.WeakCutoffKilling
public import Gap.Moving.WeakCutoffEnergyIdentity
public import Gap.Moving.StressHeatPrimitive
public import Gap.Moving.WeakScoreContinuity
public import Gap.Moving.HeatObstacleMajorant
public import Gap.Recovery.AnnulusTimeActual
public import Gap.Recovery.SingleTimeTrace
public import Gap.Endpoint.ActualRoundHeat
public import Gap.Recovery.PositiveTraceLength
public import Gap.Geometry.RankThreeLieGreen
public import Gap.Angular.ZonalRotationGenerator
public import Gap.Angular.MeasurableNormalLaw
public import Gap.Geometry.RankThreeLieAverage
public import Gap.Recovery.PotentialGradientHeat
public import Gap.Recovery.VectorPrimitiveDual
public import Gap.Recovery.AnnulusKillingAdjoint
public import Gap.Recovery.FixedBivectorHeat
public import Gap.Recovery.HilbertDisplacementEnergy
public import Gap.Moving.ActualTimeIdentity
public import Gap.Moving.ActualGradientTimeIntegral
public import Gap.Moving.ActualActiveGradient
public import Gap.Moving.ActualScoreAngleBudget
public import Gap.Moving.EarlyAuxiliaryGradient
public import Gap.Moving.TailGradientBudget
public import Gap.Moving.ActualBandHeatMoments
public import Gap.Moving.ActualAuxiliaryBandMoment
public import Gap.Moving.EndpointSourceMajorant
public import Gap.Moving.ActualTimeEnergyMeasurable
public import Gap.Moving.ActualCentralProfileBand


/- Original independently audited shadow block: GapChallenge.Geometry.CommonFisherTimeM10 -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonFisherBase (S : CommonPhysicalSources hn p pair s ι) (x : Amb n) : ℝ :=
  S.weight x+⟪A x (Transport.commonGradient S x),Transport.commonGradient S x⟫_ℝ/S.weight x

def commonCutoffRootCost (S : CommonPhysicalSources hn p pair s ι) (D : Amb n → Amb n) (x : Amb n) : ℝ :=
  S.weight x*⟪A x (D x),D x⟫_ℝ

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonScaleVolumeJet -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}


def commonScaleFactor (S : CommonPhysicalSources hn p pair s ι) (f : ℝ → ℝ) (t : ℝ) (x : Amb n) :=
  f (S.scale t x/s)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonScaleFisherM10 -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
  YauGap.Recovery YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}


def commonScaleGradientEnergy (S : CommonPhysicalSources hn p pair s ι) (t : ℝ) (x : Amb n) :=
  commonCutoffRootCost S (fun x => s⁻¹ • gradS (S.scale t) x) x

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonGradientLawM6 -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Recovery YauGap.Selection
  YauGap.Moving YauGap.Endpoint
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s c C T : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

def commonScaleGradientBudget (_B : Transport.Range S c C T) : ℝ≥0∞ :=
  ∫⁻ t,∫⁻ x in centralBand c C s S.scale t, ENNReal.ofReal (commonScaleGradientEnergy S t x)
    ∂weighted ρ ∂logTime T

def commonNormalizedScaleStressEnergy (S : CommonPhysicalSources hn p pair s ι)
    (t : ℝ) (x : Amb n) : ℝ :=
  let v := s⁻¹ • gradS (S.scale t) x
  ⟪A x v,v⟫_ℝ

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonWeakStressGreen -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonStressSource (S : CommonPhysicalSources hn p pair s ι) (x : Amb n) : ℝ :=
  ∑ i ∈ S.indices,S.c i*obstacleStressExpression (S.component i).b p pair (S.component i).u x

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonWeakTangential -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace TensorProduct YauGap.Selection YauGap.Moving
  YauGap.Endpoint YauGap.Heat YauGap.Transport
open scoped ContDiff Topology InnerProductSpace ENNReal TensorProduct

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonRelativeStrain (Q : CommonPhysicalSources hn p pair s ι) (x : Amb n) :=
  ⟪A x (commonGradient Q x),commonGradient Q x⟫_ℝ/Q.weight x

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.CommonPositiveM5 -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set InnerProductSpace YauGap.Selection YauGap.Endpoint
  YauGap.Moving YauGap.Transport
open scoped ContDiff Topology InnerProductSpace

namespace YauGap.Geometry

variable {n : ℕ} {ρ : Amb n → ℝ} {A : Amb n → End n} {s : ℝ}
  {hn : 0 < n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}

def commonFixedHeatAverage (O : CommonObstacle hn p pair s) : Lp ℝ 2 (weighted ρ) :=
  obstacleForcing (O.ε^2) (fun r => intrinsicHeatFlow hn p pair r.toNNReal) |weightedH2Value p O.q|

def commonFixedFourth (X : CommonPhysicalSources hn p pair s ι) (x : Amb n) : ℝ :=
  ∑ i ∈ X.indices, X.c i*((4*1600^3*((X.component i).ε⁻¹)^4)*(commonFixedHeatAverage (X.component i) x)^4)

end YauGap.Geometry

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.WeightedAnnulusHeat -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint InnerProductSpace Moving Metric
open scoped ContDiff Topology InnerProductSpace Interval ENNReal

variable {n : ℕ}

def weightedAnnulusHeat (n : ℕ) (a b : ℝ) (θ : ℝ → ℝ) (f : Amb n → ℝ) (x : Amb n) : ℝ :=
  ∫ t in a..b, θ t * heatApply (Heat.kernel n) t f x

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.AnnulusDerivativeSlice -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Filter Set Geometry Selection Heat Endpoint Moving InnerProductSpace TensorProduct
open scoped ContDiff Topology InnerProductSpace Interval TensorProduct

variable {n : ℕ}

/-- Unscaled positive-time annulus primitive on an ambient charge. -/
def chargeAnnulusPrimitive (n : ℕ) (l : ℝ) (ρ p : Amb n → ℝ) : Amb n → ℝ :=
  weightedAnnulusHeat n (l/2) l (fun _ => 1) (ρ*p)

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Moving.ActualTimeEnergySplit -/
section
@[expose] public noncomputable section

open MeasureTheory Set Filter InnerProductSpace
open scoped ContDiff InnerProductSpace TensorProduct ENNReal

namespace YauGap.Moving

open YauGap.Heat YauGap.Comparison YauGap.Geometry YauGap.Selection

/-- The actual projected primitive energy obtained from the same finite
normal law used in the time identity. -/
def movingPrimitiveEnergy {n : ℕ} (A : Amb n → End n) (v : ℝ → Amb n → ℝ) (t : ℝ) (x : Amb n) : ℝ :=
  ⟪A x (scalePrimitiveGradient v t x),scalePrimitiveGradient v t x⟫_ℝ

end YauGap.Moving

end
end

/- Original independently audited shadow block: GapChallenge.Selection.LpFirstComponentScale -/
section
@[expose] public noncomputable section

open Filter MeasureTheory Set Function InnerProductSpace
open scoped Topology InnerProductSpace ENNReal

namespace YauGap.Selection

variable {X H E : Type*} [MeasurableSpace X]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {μ : Measure X}

def scaleFirstComponent (a : ℝ) : WithLp 2 (H × E) →L[ℝ] WithLp 2 (H × E) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ H E).symm.toContinuousLinearMap.comp
    ((a • WithLp.fstL 2 ℝ H E).prod (WithLp.sndL 2 ℝ H E))

theorem scaleFirstComponent_apply (a : ℝ) (v : WithLp 2 (H × E)) :
    scaleFirstComponent a v = WithLp.toLp 2 (a • v.fst,v.snd) := rfl

def scaleFirstSquare (a : ℝ) : Lp (WithLp 2 (H × E)) 2 μ →L[ℝ] Lp (WithLp 2 (H × E)) 2 μ :=
  (scaleFirstComponent (H := H) (E := E) a).compLpL 2 μ

theorem scaleFirstSquare_ae (a : ℝ) (v : Lp (WithLp 2 (H × E)) 2 μ) :
    scaleFirstSquare a v =ᵐ[μ] fun x => scaleFirstComponent a (v x) :=
  (scaleFirstComponent (H := H) (E := E) a).coeFn_compLpL v

end YauGap.Selection

end
end

/- Original independently audited shadow block: GapChallenge.Geometry.WeakCurlAdjointJet -/
section
@[expose] public noncomputable section

open MeasureTheory Filter Set InnerProductSpace YauGap.Selection YauGap.Moving
open scoped ContDiff Topology InnerProductSpace ENNReal
namespace YauGap.Geometry

variable {n : ℕ}

def curlTestJetField (W : SmoothSymTangentTensorFields n) (x : Amb n) : RankThreeValueJet n :=
  WithLp.toLp 2 (roundCurlRankThree W.val x,0)

theorem curlTestJetField_continuous (W : SmoothSymTangentTensorFields n) :
    Continuous (curlTestJetField W) :=
  (WithLp.prod_continuous_toLp 2 (RankThree n) (RankThreeLieJetSpace n)).comp
    ((roundCurlRankThree_contDiff (smoothSymTangent W).1).continuous.prodMk continuous_const)

def curlTestJetLp (W : SmoothSymTangentTensorFields n) : Lp (RankThreeValueJet n) 2 (round n) :=
  (memLp_roundSupport (round_support n) (curlTestJetField_continuous W)).toLp (curlTestJetField W)

theorem curlTestJetLp_ae (W : SmoothSymTangentTensorFields n) :
    curlTestJetLp W =ᵐ[round n] curlTestJetField W := MemLp.coeFn_toLp _

theorem rankThreeFullJet_curlPair (F : SmoothRankThreeFields n) (W : SmoothSymTangentTensorFields n) :
    ⟪rankThreeFullJetLp F,curlTestJetLp W⟫_ℝ =
    roundRankThreePair n F.val (roundCurlRankThree W.val) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rankThreeFullJetLp_ae F,curlTestJetLp_ae W] with x f g
  rw [f,g,curlTestJetField,rankThreeFullJet,rankThreeScaledCutJet,WithLp.prod_inner_apply]
  change ⟪(Real.sqrt (1:ℝ)⁻¹ * 1) • F.val x,roundCurlRankThree W.val x⟫_ℝ +
    ⟪_,(0 : RankThreeLieJetSpace n)⟫_ℝ = _
  simp

theorem rankThreeRoundH1JetClosure_eq (n : ℕ) :
    (rankThreeRoundH1JetClosure n : Set (Lp (RankThreeValueJet n) 2 (round n))) =
      closure (Set.range (rankThreeFullJetLpLinear n)) := by
  change closure (↑(Submodule.span ℝ (Set.range (rankThreeFullJetLpLinear n))) :
    Set (Lp (RankThreeValueJet n) 2 (round n))) = _
  rw [← LinearMap.coe_range,Submodule.span_eq]

theorem rankThreeWeakCurlPair_bound (hn : 0 < n) (J : Lp (RankThreeValueJet n) 2 (round n))
    (hJ : J ∈ rankThreeRoundH1JetClosure n) (W : SmoothSymTangentTensorFields n) :
    |⟪J,curlTestJetLp W⟫_ℝ| ≤ 3*‖J‖*‖smoothSymTangentToLp W‖ := by
  obtain ⟨W₀,hW₀,hEq⟩ := round_curl_fixed_valueJet_test hn (smoothSymTangent W).1
    (smoothSymTangent W).2.1 (smoothSymTangent W).2.2
  have hSame (F : SmoothRankThreeFields n) :
      ⟪rankThreeFullJetLp F,curlTestJetLp W⟫_ℝ = ⟪rankThreeFullJetLp F,W₀⟫_ℝ := by
    rw [rankThreeFullJet_curlPair,L2.inner_def]
    refine (hEq F.val (smoothRankThree F)).symm.trans (integral_congr_ae ?_)
    filter_upwards [rankThreeFullJetLp_ae F] with x hx
    rw [hx]
  have hClosed : IsClosed {F : Lp (RankThreeValueJet n) 2 (round n) |
      ⟪F,curlTestJetLp W⟫_ℝ = ⟪F,W₀⟫_ℝ} :=
    isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
  have hJJ : ⟪J,curlTestJetLp W⟫_ℝ = ⟪J,W₀⟫_ℝ := by
    have h := closure_minimal (Set.range_subset_iff.mpr hSame) hClosed
    exact h ((rankThreeRoundH1JetClosure_eq n) ▸ hJ)
  have hNW : Real.sqrt (∫ x, hsSq (W.val x) ∂round n) = ‖smoothSymTangentToLp W‖ := by
    rw [← smoothSymTangentToLp_normSq,Real.sqrt_sq (norm_nonneg _)]
  rw [hJJ]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (hW₀.trans_eq (congrArg (fun a : ℝ => 3*a) hNW)) (norm_nonneg _)).trans_eq (by ring))

end YauGap.Geometry

end
end
