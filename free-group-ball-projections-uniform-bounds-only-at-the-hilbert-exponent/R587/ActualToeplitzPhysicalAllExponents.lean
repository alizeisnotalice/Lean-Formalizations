module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualNormalWeakToeplitzInfinity
public import R587.ActualTracialLpFaithfulInclusion
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

abbrev CompleteP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:=Completion (TracialDataCore τ p)
abbrev TimeCoreP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:=Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability
abbrev TimeCompleteP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:=Completion (TimeCoreP τ p)
abbrev ActualTimeP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]:=Lp (CompleteP τ p) (ENNReal.ofReal p) circleProbability

def actualTimeRealizationP (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:
    TimeCompleteP τ p ≃ₗᵢ[ℂ]ActualTimeP τ p:=
  LinearIsometryEquiv.ofSurjective
    {toLinearMap:=(realizeTimeCompletion circleProbability (ENNReal.ofReal p)).toLinearMap,
      norm_map':=realizeTimeCompletion_norm circleProbability (ENNReal.ofReal p)}
    (realizeTimeCompletion_surjective circleProbability (ENNReal.ofReal p) ENNReal.ofReal_ne_top)

theorem actualTimeRealizationP_on_core (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:TimeCoreP τ p):
    (actualTimeRealizationP τ p (f:TimeCompleteP τ p):Circle → CompleteP τ p)=ᵐ[circleProbability]
      fun z=>((f z:TracialDataCore τ p):CompleteP τ p):=by
  change (realizeTimeCompletion circleProbability (ENNReal.ofReal p) (f:TimeCompleteP τ p):Circle → CompleteP τ p)=ᵐ[circleProbability] _
  rw [realizeTimeCompletion_on_coe]
  exact timeCompletionEmbedding_coe circleProbability _ f

def physicalTimeInclusion (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q):ActualTimeP τ q→L[ℂ]ActualTimeP τ p:=
  (lpLowerCLM circleProbability (ENNReal.ofReal_le_ofReal hpq)).comp
    ((completedTracialInclusion τ p q hpq).compLpL (ENNReal.ofReal q) circleProbability)

theorem physicalTimeInclusion_coe (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q)(f:ActualTimeP τ q):
    (physicalTimeInclusion τ p q hpq f:Circle → CompleteP τ p)=ᵐ[circleProbability]
      fun z=>completedTracialInclusion τ p q hpq (f z):=by
  change (lpLower circleProbability (ENNReal.ofReal_le_ofReal hpq)
    ((completedTracialInclusion τ p q hpq).compLp f):Circle → CompleteP τ p)=ᵐ[circleProbability] _
  exact (lpLower_coe circleProbability (ENNReal.ofReal_le_ofReal hpq) _).trans
    ((completedTracialInclusion τ p q hpq).coeFn_compLp f)

theorem physicalTimeInclusion_injective (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q)(hq:1<q):Function.Injective (physicalTimeInclusion τ p q hpq):=by
  intro f g h
  apply Lp.ext
  filter_upwards [physicalTimeInclusion_coe τ p q hpq f,physicalTimeInclusion_coe τ p q hpq g] with z h1 h2
  exact completedTracialInclusion_injective τ p q hpq hq
    (h1.symm.trans ((congrArg (fun v:ActualTimeP τ p=>v z) h).trans h2))

theorem time_realization_inclusion_commutes (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q)(f:TimeCompleteP τ q):
    actualTimeRealizationP τ p (timeFullInclusion τ p q hpq f)=
      physicalTimeInclusion τ p q hpq (actualTimeRealizationP τ q f):=by
  induction f using Completion.induction_on with
  | hp=>
    apply isClosed_eq
    · exact (actualTimeRealizationP τ p).continuous.comp (timeFullInclusion τ p q hpq).continuous
    · exact (physicalTimeInclusion τ p q hpq).continuous.comp (actualTimeRealizationP τ q).continuous
  | ih f=>
    rw [timeFullInclusion,ContinuousLinearMap.completion_apply_coe]
    apply Lp.ext
    filter_upwards [actualTimeRealizationP_on_core τ p (timeCoreInclusion τ p q hpq f),
      actualTimeRealizationP_on_core τ q f,timeCoreInclusion_coe τ p q hpq f,
      physicalTimeInclusion_coe τ p q hpq (actualTimeRealizationP τ q (f:TimeCompleteP τ q))] with z h1 h2 h3 h4
    rw [h1,h4,h2,completedTracialInclusion,ContinuousLinearMap.completion_apply_coe]
    exact congrArg (fun a:A=>((show TracialDataCore τ p from a):CompleteP τ p)) h3

/-- Actual Toeplitz compression on the full Bochner field space for
every finite p ≥1. In particular the physical field need not be an
operator-norm Bochner field or a simple-function datum. -/
def physicalToeplitzMap (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:
    ActualTimeP τ p→L[ℂ]CompleteP (matrixTracialState τ hk) p:=
  (fullToeplitzMap τ hk p).comp (actualTimeRealizationP τ p).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem physicalToeplitzMap_contract (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:ActualTimeP τ p):‖physicalToeplitzMap τ hk p f‖≤‖f‖:=by
  change ‖fullToeplitzMap τ hk p ((actualTimeRealizationP τ p).symm f)‖≤‖f‖
  exact (fullToeplitzMap_contract τ hk p _).trans_eq ((actualTimeRealizationP τ p).symm.norm_map f)

theorem physicalToeplitzMap_on_realization (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:TimeCompleteP τ p):
    physicalToeplitzMap τ hk p (actualTimeRealizationP τ p f)=fullToeplitzMap τ hk p f:=by
  change fullToeplitzMap τ hk p ((actualTimeRealizationP τ p).symm (actualTimeRealizationP τ p f))=_
  rw [LinearIsometryEquiv.symm_apply_apply]

theorem physicalToeplitzMap_same_field (τ:ComplexTracialState A)(hk:0<k)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q)(f:ActualTimeP τ q):
    completedTracialInclusion (matrixTracialState τ hk) p q hpq (physicalToeplitzMap τ hk q f)=
      physicalToeplitzMap τ hk p (physicalTimeInclusion τ p q hpq f):=by
  obtain ⟨g,rfl⟩:∃g,actualTimeRealizationP τ q g=f:=⟨(actualTimeRealizationP τ q).symm f,(actualTimeRealizationP τ q).apply_symm_apply f⟩
  rw [physicalToeplitzMap_on_realization,←time_realization_inclusion_commutes,physicalToeplitzMap_on_realization]
  exact paperLemma5_1_same_field_exponents τ hk p q hpq g

section L2
attribute [local instance] originalScopeFactTwo
attribute [local instance] originalScopeFactTwoENNReal

theorem physicalToeplitzMap_L2_integral (τ:ComplexTracialState A)(hk:0<k)
    (f:ActualTime2 τ)(i j:Fin k):
    completed2Entry τ hk i j (physicalToeplitzMap τ hk 2 f)=
      ∫z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability:=by
  obtain ⟨g,rfl⟩:∃g,actualTimeRealizationP τ 2 g=f:=⟨(actualTimeRealizationP τ 2).symm f,(actualTimeRealizationP τ 2).apply_symm_apply f⟩
  rw [physicalToeplitzMap_on_realization]
  exact actual_full_L2_field_entries τ hk i j g

end L2
end R587
