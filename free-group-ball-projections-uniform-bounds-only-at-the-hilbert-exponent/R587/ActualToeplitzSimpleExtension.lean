module
public import R587.ActualTracialDataCore
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import Mathlib.Analysis.Normed.Operator.Extend
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter UniformSpace Completion CStarMatrix
open scoped CStarAlgebra ComplexOrder ENNReal
attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace
set_option maxHeartbeats 1000000
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

theorem measurableToeplitz_congr (f g:Circle→A)(h:f=ᵐ[circleProbability] g):
    measurableToeplitz (k:=k) f=measurableToeplitz g:=by
  apply CStarMatrix.ext
  intro i j
  change (∫z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability)=∫z,circleMode ((j:ℤ)-(i:ℤ)) z•g z ∂circleProbability
  exact integral_congr_ae (h.mono fun z hz=>by dsimp only;rw [hz])

theorem measurableToeplitz_add (f g:Circle→A)(hf:Integrable f circleProbability)(hg:Integrable g circleProbability):
    measurableToeplitz (k:=k) (f+g)=measurableToeplitz f+measurableToeplitz g:=by
  apply CStarMatrix.ext
  intro i j
  change (∫z,circleMode ((j:ℤ)-(i:ℤ)) z•(f z+g z) ∂circleProbability)=
    (∫z,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability)+(∫z,circleMode ((j:ℤ)-(i:ℤ)) z•g z ∂circleProbability)
  simp only [smul_add]
  apply integral_add
  · apply hf.bdd_smul 1 (circleMode _).continuous.aestronglyMeasurable
    exact Eventually.of_forall fun z=>by rw [circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow]
  · apply hg.bdd_smul 1 (circleMode _).continuous.aestronglyMeasurable
    exact Eventually.of_forall fun z=>by rw [circleMode_apply,norm_zpow,Circle.norm_coe,one_zpow]

theorem measurableToeplitz_smul (z:ℂ)(f:Circle→A):
    measurableToeplitz (k:=k) (z•f)=z•measurableToeplitz f:=by
  apply CStarMatrix.ext
  intro i j
  change (∫t,circleMode ((j:ℤ)-(i:ℤ)) t•(z•f t) ∂circleProbability)=z•∫t,circleMode ((j:ℤ)-(i:ℤ)) t•f t ∂circleProbability
  simp_rw [smul_comm (circleMode ((j:ℤ)-(i:ℤ)) _) z]
  exact integral_smul z _

abbrev TracialSimpleData (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)] :=
  Lp.simpleFunc (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability

def tracialSimpleFunc (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](f:TracialSimpleData τ p):SimpleFunc Circle A :=
  (Lp.simpleFunc.toSimpleFunc f).map (fun x=>show A from x)

theorem tracialSimpleFunc_integrable (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](f:TracialSimpleData τ p):
    Integrable (tracialSimpleFunc τ p f) circleProbability:=
  memLp_one_iff_integrable.mp ((tracialSimpleFunc τ p f).memLp_of_isFiniteMeasure 1 _)

theorem tracialSimpleFunc_add (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](f g:TracialSimpleData τ p):
    (tracialSimpleFunc τ p (f+g):Circle→A)=ᵐ[circleProbability] tracialSimpleFunc τ p f+tracialSimpleFunc τ p g:=by
  apply (Lp.simpleFunc.add_toSimpleFunc f g).mono
  intro z hz
  change (show A from (Lp.simpleFunc.toSimpleFunc (f+g)) z)=(show A from (Lp.simpleFunc.toSimpleFunc f) z)+(show A from (Lp.simpleFunc.toSimpleFunc g) z)
  exact hz

theorem tracialSimpleFunc_smul (τ:ComplexTracialState A)(p:ℝ)[Fact (1≤p)](z:ℂ)(f:TracialSimpleData τ p):
    (tracialSimpleFunc τ p (z•f):Circle→A)=ᵐ[circleProbability] z•(tracialSimpleFunc τ p f:Circle→A):=by
  apply (Lp.simpleFunc.smul_toSimpleFunc z f).mono
  intro t ht
  change (show A from (Lp.simpleFunc.toSimpleFunc (z•f)) t)=z•(show A from (Lp.simpleFunc.toSimpleFunc f) t)
  exact ht

def tracialSimpleToeplitzLM (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)]:
    TracialSimpleData τ p→ₗ[ℂ]TracialDataCore (matrixTracialState τ hk) p where
  toFun f:=show TracialDataCore (matrixTracialState τ hk) p from measurableToeplitz (tracialSimpleFunc τ p f)
  map_add' f g:=by
    change measurableToeplitz (k:=k) (tracialSimpleFunc τ p (f+g))=
      measurableToeplitz (tracialSimpleFunc τ p f)+measurableToeplitz (tracialSimpleFunc τ p g)
    rw [measurableToeplitz_congr _ _ (tracialSimpleFunc_add τ p f g),
      measurableToeplitz_add _ _ (tracialSimpleFunc_integrable τ p f) (tracialSimpleFunc_integrable τ p g)]
    rfl
  map_smul' z f:=by
    change measurableToeplitz (k:=k) (tracialSimpleFunc τ p (z•f))=z•measurableToeplitz (tracialSimpleFunc τ p f)
    rw [measurableToeplitz_congr _ _ (tracialSimpleFunc_smul τ p z f),measurableToeplitz_smul]

theorem tracialSimpleToeplitz_bound (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)]
    [Fact (1≤ENNReal.ofReal p)] (f:TracialSimpleData τ p):
    ‖tracialSimpleToeplitzLM τ hk p f‖≤‖f‖:=by
  have hp:1≤p:=Fact.out
  have hp0:0<p:=by linarith
  let g:=tracialSimpleFunc τ p f
  have hG:MemLp (fun t=>freeTracialNorm τ.realTrace (g t) p) (ENNReal.ofReal p) circleProbability:=
    (g.map (fun x=>freeTracialNorm τ.realTrace x p)).memLp_of_isFiniteMeasure _ _
  have hf:=Lp.simpleFunc.memLp f
  have hnorm:‖f‖=(∫t,(freeTracialNorm τ.realTrace (g t) p)^p ∂circleProbability)^(1/p):=by
    rw [Lp.simpleFunc.norm_toSimpleFunc,hf.eLpNorm_eq_integral_rpow_norm (by positivity) ENNReal.ofReal_ne_top]
    rw [ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_ofReal hp0.le,one_div]
    rfl
  change freeTracialNorm (matrixTracialState τ hk).realTrace (measurableToeplitz g) p≤‖f‖
  rw [hnorm]
  rcases eq_or_lt_of_le hp with h|h
  · subst p
    norm_num
    exact measurableToeplitz_L1_contraction τ hk g (tracialSimpleFunc_integrable τ 1 f) (memLp_one_iff_integrable.mp (by simpa using hG))
  · exact measurableToeplitz_Lp_contraction τ hk g (tracialSimpleFunc_integrable τ p f) h hG

/-- The Toeplitz compression on all finite-Lp tracial time data, built
by continuous dense extension from the actual measurable simple functions.
Its range is the completed matrix tracial Lp space; no operator norm
integrability premise survives this extension. -/
def completedToeplitzMap (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]:
    Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability→L[ℂ]
      Completion (TracialDataCore (matrixTracialState τ hk) p):=
  ((Completion.toComplL.toLinearMap).comp (tracialSimpleToeplitzLM τ hk p)).extendOfNorm
    (Lp.simpleFunc.coeToLp Circle (TracialDataCore τ p) ℂ).toLinearMap

theorem completedToeplitzMap_contract (τ:ComplexTracialState A)(hk:0<k)(p:ℝ)[Fact (1≤p)][Fact (1≤ENNReal.ofReal p)]
    (f:Lp (TracialDataCore τ p) (ENNReal.ofReal p) circleProbability):
    ‖completedToeplitzMap τ hk p f‖≤‖f‖:=by
  unfold completedToeplitzMap
  simpa only [one_mul] using
    (LinearMap.norm_extendOfNorm_apply_le
      (f:=(Completion.toComplL.toLinearMap).comp (tracialSimpleToeplitzLM τ hk p))
      (e:=(Lp.simpleFunc.coeToLp Circle (TracialDataCore τ p) ℂ).toLinearMap)
      (Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top) (1:ℝ)
      (fun g=>by rw [LinearMap.comp_apply];change ‖(show Completion (TracialDataCore (matrixTracialState τ hk) p) from (tracialSimpleToeplitzLM τ hk p g))‖≤1*‖g‖
                 rw [Completion.norm_coe,one_mul];exact tracialSimpleToeplitz_bound τ hk p g) f)

end R587
