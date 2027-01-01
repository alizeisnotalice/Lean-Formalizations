module
public import R587.ActualToeplitzPhysicalAllExponents
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory UniformSpace Completion
open scoped ENNReal Topology CStarAlgebra ComplexOrder
universe u
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def physicalLocalize (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]
    (I:Set Circle)(hI:MeasurableSet I)(f:ActualTimeP τ p):ActualTimeP τ p:=
  ((Lp.memLp f).indicator hI.nullMeasurableSet).toLp (I.indicator (f:Circle → CompleteP τ p))

theorem physicalLocalize_coe (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)]
    (I:Set Circle)(hI:MeasurableSet I)(f:ActualTimeP τ p):
    (physicalLocalize τ p I hI f:Circle → CompleteP τ p)=ᵐ[circleProbability]
      I.indicator (f:Circle → CompleteP τ p):=
  ((Lp.memLp f).indicator hI.nullMeasurableSet).coeFn_toLp

theorem physicalLocalize_inclusion (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q)(I:Set Circle)(hI:MeasurableSet I)(f:ActualTimeP τ q):
    physicalTimeInclusion τ p q hpq (physicalLocalize τ q I hI f)=
      physicalLocalize τ p I hI (physicalTimeInclusion τ p q hpq f):=by
  apply Lp.ext
  filter_upwards [physicalTimeInclusion_coe τ p q hpq (physicalLocalize τ q I hI f),
    physicalLocalize_coe τ q I hI f,physicalLocalize_coe τ p I hI (physicalTimeInclusion τ p q hpq f),
    physicalTimeInclusion_coe τ p q hpq f] with z h1 h2 h3 h4
  rw [h1,h2,h3]
  by_cases hz:z∈I
  · rwa [indicator_of_mem hz,indicator_of_mem hz,h4]
  · rw [indicator_of_notMem hz,indicator_of_notMem hz,map_zero]

def rawPhysicalSimple (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](f:SimpleFunc Circle A):ActualTimeP τ p:=
  let s:=f.map (fun a=>((show TracialDataCore τ p from a):CompleteP τ p))
  (s.memLp_of_isFiniteMeasure (ENNReal.ofReal p) circleProbability).toLp s

theorem rawPhysicalSimple_coe (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](f:SimpleFunc Circle A):
    (rawPhysicalSimple τ p f:Circle → CompleteP τ p)=ᵐ[circleProbability]
      fun z=>((show TracialDataCore τ p from f z):CompleteP τ p):=
  ((f.map (fun a=>((show TracialDataCore τ p from a):CompleteP τ p))).memLp_of_isFiniteMeasure (ENNReal.ofReal p) circleProbability).coeFn_toLp

theorem physicalToeplitzMap_rawSimple (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)
    [Fact (1≤p)][Fact (1≤ENNReal.ofReal p)](f:SimpleFunc Circle A):
    physicalToeplitzMap τ hk p (rawPhysicalSimple τ p f)=
      ((show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz f):CompleteP (matrixTracialState τ hk) p):=by
  let s:=f.map (fun a=>show TracialDataCore τ p from a)
  let hs:=s.memLp_of_isFiniteMeasure (ENNReal.ofReal p) circleProbability
  let g:=s.toLp hs
  have he:rawPhysicalSimple τ p f=actualTimeRealizationP τ p ((g:TimeCoreP τ p):TimeCompleteP τ p):=by
    apply Lp.ext
    filter_upwards [rawPhysicalSimple_coe τ p f,
      actualTimeRealizationP_on_core τ p (g:TimeCoreP τ p),hs.coeFn_toLp] with z h1 h2 h3
    rw [h1,h2]
    change _=((hs.toLp s z:TracialDataCore τ p):CompleteP τ p)
    rw [h3]
    rfl
  rw [he,physicalToeplitzMap_on_realization,fullToeplitz_simple τ hk p g]
  apply congrArg (fun X:CStarMatrix (Fin k) (Fin k) A=>((show TracialDataCore (matrixTracialState τ hk) p from X):CompleteP (matrixTracialState τ hk) p))
  apply measurableToeplitz_congr
  filter_upwards [Lp.simpleFunc.toSimpleFunc_toLp s hs] with z hz
  change (show A from Lp.simpleFunc.toSimpleFunc g z)=f z
  rw [show Lp.simpleFunc.toSimpleFunc g z=s z from hz]
  rfl

/-- Public contractive full Bochner fields, actual matrix and time
identity inclusions, and localization commute for all finite p≤q.
The maps are concretely identified on every raw algebra-valued simple
field. The stronger exponent cannot collapse different fields. -/
theorem paperLemma5_1_physical_finite_exponents
    (τ:ComplexTracialState A)(hk:0<k)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)]
    (hpq:p≤q):
    ∃Tp:ActualTimeP τ p→L[ℂ]CompleteP (matrixTracialState τ hk) p,
    ∃Tq:ActualTimeP τ q→L[ℂ]CompleteP (matrixTracialState τ hk) q,
    ∃J:CompleteP τ q→L[ℂ]CompleteP τ p,
    ∃K:CompleteP (matrixTracialState τ hk) q→L[ℂ]CompleteP (matrixTracialState τ hk) p,
    ∃L:ActualTimeP τ q→L[ℂ]ActualTimeP τ p,
      (∀f,‖Tp f‖≤‖f‖) ∧ (∀f,‖Tq f‖≤‖f‖) ∧
      (∀s:SimpleFunc Circle A,Tp (rawPhysicalSimple τ p s)=
        ((show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz s):CompleteP (matrixTracialState τ hk) p)) ∧
      (∀s:SimpleFunc Circle A,Tq (rawPhysicalSimple τ q s)=
        ((show TracialDataCore (matrixTracialState τ hk) q from measurableToeplitz s):CompleteP (matrixTracialState τ hk) q)) ∧
      (∀a:A,J ((show TracialDataCore τ q from a):CompleteP τ q)=
        ((show TracialDataCore τ p from a):CompleteP τ p)) ∧
      (∀X:CStarMatrix (Fin k) (Fin k) A,K ((show TracialDataCore (matrixTracialState τ hk) q from X):CompleteP (matrixTracialState τ hk) q)=
        ((show TracialDataCore (matrixTracialState τ hk) p from X):CompleteP (matrixTracialState τ hk) p)) ∧
      (∀f,(L f:Circle → CompleteP τ p)=ᵐ[circleProbability] fun z=>J (f z)) ∧
      (∀f,K (Tq f)=Tp (L f)) ∧
      (∀f (I:Set Circle)(hI:MeasurableSet I),L (physicalLocalize τ q I hI f)=physicalLocalize τ p I hI (L f)) ∧
      (1<q→ Function.Injective J ∧ Function.Injective K ∧ Function.Injective L):=by
  refine ⟨physicalToeplitzMap τ hk p,physicalToeplitzMap τ hk q,completedTracialInclusion τ p q hpq,
    completedTracialInclusion (matrixTracialState τ hk) p q hpq,physicalTimeInclusion τ p q hpq,
    physicalToeplitzMap_contract τ hk p,physicalToeplitzMap_contract τ hk q,
    physicalToeplitzMap_rawSimple τ hk p,physicalToeplitzMap_rawSimple τ hk q,?_,?_,
    physicalTimeInclusion_coe τ p q hpq,physicalToeplitzMap_same_field τ hk p q hpq,
    ?_,?_⟩
  · intro a;let b:TracialDataCore τ q:=a
    change (tracialCoreInclusion τ p q hpq).completion (b:CompleteP τ q)=_
    rw [ContinuousLinearMap.completion_apply_coe];rfl
  · intro a;let b:TracialDataCore (matrixTracialState τ hk) q:=a
    change (tracialCoreInclusion (matrixTracialState τ hk) p q hpq).completion (b:CompleteP (matrixTracialState τ hk) q)=_
    rw [ContinuousLinearMap.completion_apply_coe];rfl
  · intro f I hI;exact physicalLocalize_inclusion τ p q hpq I hI f
  · intro hq;exact ⟨completedTracialInclusion_injective τ p q hpq hq,
      completedTracialInclusion_injective (matrixTracialState τ hk) p q hpq hq,physicalTimeInclusion_injective τ p q hpq hq⟩

end R587
