module
public import GapChallenge.Shards.Part15
public import Gap.Geometry.TensorHeatDivergence
public import Gap.Angular.TensorHeatJointEnergy
public import Gap.Recovery.VectorHeatEnergy
public import Gap.Angular.TensorHeatDissipationActual
public import Gap.Recovery.Perturbation
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Convex.Integral
public import Gap.Recovery.DisplacementMoment
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Gap.Endpoint.PhaseResidualSplit
public import Gap.Recovery.PhysicalRecoveryNested
public import Gap.Moving.SingleWeightObstacle
public import Gap.Endpoint.LimitOrder
public import Gap.Endpoint.CommonOrderShiftBudget
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Gap.Endpoint.RoundHeatSmoothingBudget
public import Gap.Endpoint.ObstacleMarkerRetention
public import Gap.Endpoint.ActivationProfiles
public import Gap.Endpoint.PhaseTangentMultiplier
public import Gap.Endpoint.ActivationEnlargement
public import Gap.Endpoint.LpFamilyRepresentative
public import Gap.Recovery.RoundChargeRegularization
public import Gap.Recovery.RoundTraceTest
public import Gap.Geometry.TensorHeatInfinitesimal
public import Gap.Endpoint.ProjectionDual
public import Gap.Endpoint.CoefficientApproximation
public import Gap.Endpoint.LogMarkerOverlap
public import Gap.Recovery.RoundTraceSmoothing
public import Gap.Recovery.RoundHeatRough
public import Gap.Recovery.DisplacementNear
public import Gap.Endpoint.DyadicTimeMeasure
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Gap.Recovery.Section10.ActualM13ProductCauchy
public import Gap.Moving.WeakProjectedMovingScore
public import Gap.Angular.MovingDualBandSummation
public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Gap.Moving.MovingScoreBudget
public import Gap.Angular.CommonShortHighBounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Gap.Recovery.RoundPrimitiveRegularization
public import Gap.Recovery.PolynomialBandHeat
public import Gap.Recovery.CommonScoreInputCutoff
public import Gap.Recovery.RestrictedScoreSquare
public import Gap.Endpoint.RoundHeatPrimitiveGraph
public import Gap.Selection.RoundGraphPoincare
public import Gap.Recovery.WeakRestrictedScoreIntegral
public import Gap.Moving.MovingKernelContinuity
public import Mathlib.Data.Int.Log
public import Gap.Recovery.Section10.PhaseNormalKernelTensor
public import Gap.Endpoint.PositivePrimitiveReal
public import Gap.Recovery.Section10.PhaseBracketFatou
public import Gap.Endpoint.MarkerIntegral
public import Mathlib.Analysis.Normed.Lp.SmoothApprox
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Gap.Core.Schur.Real
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.Prod


/- Original independently audited shadow block: GapChallenge.Recovery.WeakNormalCurlApproximation -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

def weakAnnulusNormalCurl (hn : 0 < n) {ρ : Amb n → ℝ} {A : Amb n → End n}
    (h : SmoothPair ρ A) (u : Lp ℝ 2 (round n)) (du : Lp (Amb n) 2 (round n)) :
    Lp (RankThree n) 2 (round n) :=
  roundProductCurlLp (smoothTensorScalarMul h.1 (smoothComplementTensor hn h)) u du

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.RoundFisherRegularization -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint InnerProductSpace
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n : ℕ}

def weakFisherDensity (A : Amb n → End n) (v : Amb n → ℝ) (dv : Amb n → Amb n) (x : Amb n) :=
  ⟪A x (dv x),dv x⟫_ℝ/v x

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.PerturbationWeakPadded -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Transfer InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

noncomputable def perturbationDefectBudget (s D E H : ℝ) : ℝ :=
  let c := 16+8/(1-Real.exp (-1))
  s⁻¹*(4*D+24*(8+c/2)*E+12*(8+5*c)*H)

noncomputable def perturbationFisherConstant : ℝ :=
  let g := 1-Real.exp (-1)
  4*(1+180/g)+8*(264/g+1)

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.ActualPhaseP31FixedAngleComparison -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ENNReal ContDiff Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ G:Amb n→ℝ}{A:Amb n→End n}{dG:Amb n→Amb n}
  {s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {X:CommonPhysicalSources hn p pair s (ℕ×(ℕ×Bool))}{B:Transport.Range X c C T}
  {f:ℝ→ℝ}

def actualM22Target (u:RoundDomain n)(M:ℝ):Amb n→ℝ:=fun x=>min (M^2) ((roundH2Value u x)^2)

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.ActualM22CapProfile -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport Comparison Transfer
open scoped ContDiff ENNReal Topology InnerProductSpace NNReal
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
  {ι:Type*}{X:CommonPhysicalSources hn p pair s ι}{f:ℝ→ℝ}

/-- Scale the cutoff amplitude, not the nonlinear moving scale, so that the
exact original common source and central bands are retained. -/
def M22CapProfile (P:ℝ) (f:ℝ→ℝ):ℝ→ℝ:=fun a=>Real.sqrt P⁻¹*f a

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.ActualSingleTimeAngularWeak -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open MeasureTheory Set Filter Geometry Moving Selection Heat Endpoint Transfer InnerProductSpace
open scoped ContDiff Topology InnerProductSpace

variable {n : ℕ}

theorem physicalDensity_memLp {ρ f : Amb n → ℝ} (hρ : Continuous ρ)
    (hf : MemLp f 2 (round n)) : MemLp (ρ*f) 2 (round n) := by
  obtain ⟨C,hC⟩ := norm_ae_bounded_round (round_support n) hρ.continuousOn
  exact memLp_round_bdd_smul hρ.aestronglyMeasurable hf
    (hC.mono fun x hx => by simpa only [Real.norm_eq_abs] using hx)

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.Section8.ActualM20NearTrace -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal ContDiff Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}

def M20NearConstant (c C r L:ℝ):ℝ:=4*massConstant (C*Real.exp L)*r^Comparison.gainExponent/(1-Real.exp (-1))*
  (Real.exp (Comparison.rate*L^2)*residence c C)

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.Section8.ActualM20VectorComponents -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison Transfer
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
 {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
 (Q:CommonPhysicalSources hn p pair s ι)
variable {E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E][FiniteDimensional ℝ E]
 [MeasurableSpace E][BorelSpace E]
 {κ:Type*}[Fintype κ]
def M20Component (b:OrthonormalBasis κ ℝ E)(Y:ℝ→Amb n→E)(j:κ)(t:ℝ)(x:Amb n):ℝ:=⟪b j,Y t x⟫_ℝ

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.Section8.ActualM23GeneralDerivative -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Selection Moving Endpoint Comparison Transport Heat Components
open scoped ENNReal ContDiff Topology InnerProductSpace Interval TensorProduct
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}
def M23GeneralDerivative (A:Amb n→End n)(dg:ℝ→Amb n→Amb n)(t:ℝ)(x:Amb n):RoundBivector n:=
  sphereBivectorCLM n x (A x (dg t x))

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.Section8.ActualM23GeneralSources -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
 {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
 {Q:CommonPhysicalSources hn p pair s ι}

/-- General common-weight sources for the literal score part of (M:23).
No selection, activation, special phase, or additional analytic bound. -/
structure M23GeneralSources (Q:CommonPhysicalSources hn p pair s ι) (c C T M:ℝ) where
  g : ℝ→Amb n→ℝ
  v : ℝ→Amb n→ℝ
  gm : Measurable (Function.uncurry g)
  vm : Measurable (Function.uncurry v)
  Mnonneg : 0≤M
  support : ∀t,∀ᵐy∂weighted ρ,g t y≠0→v t y>0
  vdom : ∀t,∀ᵐy∂weighted ρ,0≤v t y ∧ v t y≤(centralBand c C s Q.scale t).indicator Q.weight y
  gdom : ∀t,∀ᵐy∂weighted ρ,|g t y|≤M*v t y

theorem M23GeneralSources.bound (B:Transport.Range Q c C T){M:ℝ}(J:M23GeneralSources Q c C T M):
    ∃ P≥0,∀t,∀ᵐy∂weighted ρ,‖J.g t y‖≤P ∧ ‖J.v t y‖≤P :=by
  let P:=∑ i∈Q.indices,Q.c i*(Q.component i).M^4
  have hP:0≤P:=Finset.sum_nonneg fun i hi=>mul_nonneg ((Q.positive i hi).le) (by positivity)
  refine ⟨max P (M*P),hP.trans (le_max_left _ _),?_⟩
  intro t
  filter_upwards [J.gdom t,J.vdom t,(Q.weight_bounded B.hs.le).2.2] with y hg hv hy
  have hp: J.v t y≤P:=hv.2.trans ((Set.indicator_le_self' (fun _ _=>(Q.weight_bounded B.hs.le).1 _) _).trans hy)
  rw [Real.norm_eq_abs,Real.norm_of_nonneg hv.1]
  exact ⟨(hg.trans (mul_le_mul_of_nonneg_left hp J.Mnonneg)).trans (le_max_right _ _),hp.trans (le_max_left _ _)⟩

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.Section8.ActualM23GeneralGraph -/
section
@[expose] public noncomputable section
namespace YauGap.Recovery
open Set Filter MeasureTheory Geometry Heat Endpoint Selection Moving Limit Components Transport Comparison
open scoped ENNReal ContDiff NNReal Topology InnerProductSpace TensorProduct Moving Interval
variable {n:ℕ}{ρ:Amb n→ℝ}{A:Amb n→End n}{s c C T:ℝ}
  {hn:0<n}{p:RoundDensityBounds ρ}{pair:SmoothPair ρ A}{ι:Type*}
  {Q:CommonPhysicalSources hn p pair s ι}{M:ℝ}
theorem M23GeneralSources.round_charge_bound (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M):
    ∃ P≥0,∀t,∀ᵐx∂round n,‖ρ x*J.g t x‖≤P:=by
  obtain ⟨P,hP,hPB⟩:=J.bound B
  have hρ:0<p.upper:=by
    obtain ⟨x,hx⟩:=(NormedSpace.sphere_nonempty (x:=(0:Amb n)) (r:=Real.sqrt n)).mpr (Real.sqrt_nonneg _)
    exact p.lower_pos.trans_le ((p.lower_le _ (mem_sphere_zero_iff_norm.mp hx)).trans (p.le_upper _ (mem_sphere_zero_iff_norm.mp hx)))
  refine ⟨p.upper*P,mul_nonneg hρ.le hP,?_⟩
  intro t
  filter_upwards [round_support n,(Measure.absolutelyContinuous_of_le_smul p.le_weighted).ae_le (hPB t)] with x hx hp
  rw [norm_mul,Real.norm_of_nonneg (pair.2.2.2 x hx).1.le]
  exact mul_le_mul (p.le_upper x hx) hp.1 (norm_nonneg _) hρ.le

theorem M23GeneralSources.round_charge_memLp (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)(t:ℝ):
    MemLp (fun x=>ρ x*J.g t x) 2 (round n):=by
  obtain ⟨P,hP,hPB⟩:=J.round_charge_bound B
  exact MemLp.of_bound (pair.1.continuous.measurable.mul (Measurable.of_uncurry_left J.gm)).aestronglyMeasurable P (hPB t)

def M23GeneralSources.loadLp (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)(t:ℝ):RoundL2 n:=
  (J.round_charge_memLp B t).toLp (fun x=>ρ x*J.g t x)

def M23GeneralSources.graph (B:Transport.Range Q c C T)(J:M23GeneralSources Q c C T M)(h t:ℝ):RoundDomain n:=
  s⁻¹ • roundPrimitiveGraphMap hn (le_max_left 0 (h*t)) (J.loadLp B t)

end YauGap.Recovery

end
end

/- Original independently audited shadow block: GapChallenge.Recovery.SingleTimeAngularComplex -/
section
@[expose] public noncomputable section

namespace YauGap.Recovery

open Set Filter MeasureTheory Geometry Selection Heat Endpoint InnerProductSpace
open scoped ContDiff InnerProductSpace

variable {n : ℕ}

def chargeComponent (G : Amb n → ℂ) (im : Bool) : Amb n → ℝ :=
  fun x => if im then (G x).im else (G x).re

end YauGap.Recovery

end
end
