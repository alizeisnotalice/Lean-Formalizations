module
public import R587.ActualTracialLpInclusion
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped CStarAlgebra ComplexOrder ENNReal Topology
attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def timeCoreInclusion (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)](hpq:p≤q):
    Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability→L[ℂ]
    Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability:=
  (lpLowerCLM circleProbability (ENNReal.ofReal_le_ofReal hpq)).comp
    ((tracialCoreInclusion τ p q hpq).compLpL (ENNReal.ofReal q) circleProbability)

def timeFullInclusion (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)](hpq:p≤q):
    Completion (Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability)→L[ℂ]
    Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability):=
  (timeCoreInclusion τ p q hpq).completion

theorem timeCoreInclusion_coe (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)](hpq:p≤q)
    (f:Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability):
    (fun z=>show A from timeCoreInclusion τ p q hpq f z)=ᵐ[circleProbability] (fun z=>show A from f z):=by
  change (fun z=>show A from lpLower circleProbability (ENNReal.ofReal_le_ofReal hpq)
    ((tracialCoreInclusion τ p q hpq).compLp f) z)=ᵐ[circleProbability] _
  filter_upwards [lpLower_coe circleProbability (ENNReal.ofReal_le_ofReal hpq)
    ((tracialCoreInclusion τ p q hpq).compLp f),
    (tracialCoreInclusion τ p q hpq).coeFn_compLp f] with z h₁ h₂
  dsimp only
  rw [h₁,h₂]
  rfl

def lowerSimpleRep (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)]
    (f:TracialSimpleData τ q):SimpleFunc Circle (TracialDataCore τ p):=
  (Lp.simpleFunc.toSimpleFunc f).map (fun x=>show A from x)

def lowerSimple (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)]
    (f:TracialSimpleData τ q):TracialSimpleData τ p:=
  (lowerSimpleRep τ p q f).toLp ((lowerSimpleRep τ p q f).memLp_of_isFiniteMeasure _ _)

theorem lowerSimple_rep_ae (τ:ComplexTracialState A)(p q:ℝ)[Fact (1≤p)][Fact (1≤q)]
    (f:TracialSimpleData τ q):
    (tracialSimpleFunc τ p (lowerSimple τ p q f):Circle→A)=ᵐ[circleProbability]
      (tracialSimpleFunc τ q f:Circle→A):=by
  have H:=Lp.simpleFunc.toSimpleFunc_toLp (lowerSimpleRep τ p q f)
    ((lowerSimpleRep τ p q f).memLp_of_isFiniteMeasure (ENNReal.ofReal p) circleProbability)
  filter_upwards [H] with z hz
  change (show A from Lp.simpleFunc.toSimpleFunc (lowerSimple τ p q f) z)=
    (show A from Lp.simpleFunc.toSimpleFunc f z)
  rw [show Lp.simpleFunc.toSimpleFunc (lowerSimple τ p q f) z=lowerSimpleRep τ p q f z from hz]
  rfl

theorem timeCoreInclusion_simple (τ:ComplexTracialState A)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)](hpq:p≤q)
    (f:TracialSimpleData τ q):
    timeCoreInclusion τ p q hpq (f:Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability)=
      (lowerSimple τ p q f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability):=by
  apply Lp.ext
  filter_upwards [timeCoreInclusion_coe τ p q hpq (f:Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability),
    ((lowerSimpleRep τ p q f).memLp_of_isFiniteMeasure (ENNReal.ofReal p) circleProbability).coeFn_toLp,
    Lp.simpleFunc.toSimpleFunc_eq_toFun f] with z h₁ h₂ h₃
  change (show A from timeCoreInclusion τ p q hpq (f:Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability) z)=
    (show A from (lowerSimple τ p q f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability) z)
  rw [h₁]
  change (show A from (f:Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability) z)=
    (show A from ((lowerSimpleRep τ p q f).memLp_of_isFiniteMeasure (ENNReal.ofReal p) circleProbability).toLp (lowerSimpleRep τ p q f) z)
  rw [h₂,←h₃]
  rfl

theorem fullToeplitz_simple (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:TracialSimpleData τ p):
    fullToeplitzMap τ hk p (show Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability) from
      (f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability))=
      (show Completion (TracialDataCore (matrixTracialState τ hk) p) from
        (show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz (tracialSimpleFunc τ p f))):=by
  rw [fullToeplitzMap_onData,completedToeplitzMap_simple_agreement]

/-- The finite-p extensions act on one and the same tracial field:
all exponent-lowering maps are induced by the identity on actual
operator simple functions, and the entire completed Toeplitz diagram
commutes. In particular p and 2 agree on the canonical intersection
without any operator-norm measurability requirement. -/
theorem paperLemma5_1_same_field_exponents (τ:ComplexTracialState A)(hk:0<k)(p q:ℝ)
    [Fact (1≤p)][Fact (1≤q)][Fact (1≤ENNReal.ofReal p)][Fact (1≤ENNReal.ofReal q)](hpq:p≤q)
    (f:Completion (Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability)):
    completedTracialInclusion (matrixTracialState τ hk) p q hpq (fullToeplitzMap τ hk q f)=
      fullToeplitzMap τ hk p (timeFullInclusion τ p q hpq f):=by
  let U:Completion (Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability)→L[ℂ]
      Completion (TracialDataCore (matrixTracialState τ hk) p):=
    (completedTracialInclusion (matrixTracialState τ hk) p q hpq).comp (fullToeplitzMap τ hk q)
  let V:Completion (Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability)→L[ℂ]
      Completion (TracialDataCore (matrixTracialState τ hk) p):=
    (fullToeplitzMap τ hk p).comp (timeFullInclusion τ p q hpq)
  let e:=fun f:TracialSimpleData τ q=>
    (show Completion (Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability) from
      (f:Lp (TracialDataCore τ q) (ENNReal.ofReal q) circleProbability))
  have hd:DenseRange e:=Completion.denseRange_coe.comp
    (Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top) (Completion.continuous_coe _)
  change U f=V f
  refine hd.induction_on (p:=fun x=>U x=V x) f (isClosed_eq U.continuous V.continuous) ?_
  intro g
  change completedTracialInclusion (matrixTracialState τ hk) p q hpq (fullToeplitzMap τ hk q (e g))=
    fullToeplitzMap τ hk p (timeFullInclusion τ p q hpq (e g))
  let Xq:TracialDataCore (matrixTracialState τ hk) q:=measurableToeplitz (tracialSimpleFunc τ q g)
  let gp:=lowerSimple τ p q g
  let Xp:TracialDataCore (matrixTracialState τ hk) p:=measurableToeplitz (tracialSimpleFunc τ p gp)
  have hq:fullToeplitzMap τ hk q (e g)=(Xq:Completion _):=fullToeplitz_simple τ hk q g
  have hp:fullToeplitzMap τ hk p (show Completion (Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability) from
      (gp:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability))=(Xp:Completion _):=fullToeplitz_simple τ hk p gp
  rw [hq]
  unfold timeFullInclusion completedTracialInclusion e
  rw [ContinuousLinearMap.completion_apply_coe,ContinuousLinearMap.completion_apply_coe,timeCoreInclusion_simple τ p q hpq g,hp]
  apply congrArg (fun X:TracialDataCore (matrixTracialState τ hk) p=>
    (X:Completion (TracialDataCore (matrixTracialState τ hk) p)))
  change measurableToeplitz (k:=k) (tracialSimpleFunc τ q g)=
    measurableToeplitz (tracialSimpleFunc τ p (lowerSimple τ p q g))
  exact measurableToeplitz_congr _ _ (lowerSimple_rep_ae τ p q g).symm

end R587
