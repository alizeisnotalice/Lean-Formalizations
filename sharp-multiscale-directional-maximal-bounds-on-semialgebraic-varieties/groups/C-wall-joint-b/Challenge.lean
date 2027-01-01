module
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Analysis.Analytic.Polynomial
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Polynomial.Sturm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.Separation.Connected

-- Vocabulary from R604.ActualProjectiveDefinitions
@[expose] public section
namespace R604
open Set
noncomputable section
abbrev Ambient (n:ℕ) := EuclideanSpace ℝ (Fin n)

/-- Quantifier-free real polynomial Boolean syntax. Keep the actual
polynomials, their total degrees, and Boolean formula length. -/
inductive SAExpr (n:ℕ)
  | truth
  | falsity
  | eqZero (p:MvPolynomial (Fin n) ℝ)
  | gtZero (p:MvPolynomial (Fin n) ℝ)
  | conj (a b:SAExpr n)
  | disj (a b:SAExpr n)
  | neg (a:SAExpr n)

def SAExpr.holds {n:ℕ} (x:Ambient n):SAExpr n→Prop
  | .truth=> True
  | .falsity=> False
  | .eqZero p=> MvPolynomial.eval (fun i=> x i) p=0
  | .gtZero p=>0< MvPolynomial.eval (fun i=> x i) p
  | .conj a b=> a.holds x ∧ b.holds x
  | .disj a b=> a.holds x ∨ b.holds x
  | .neg a=>¬a.holds x

def SAExpr.denotation {n:ℕ} (a:SAExpr n):Set (Ambient n):={x|a.holds x}

def SAExpr.size {n:ℕ}:SAExpr n→ℕ
  | .truth|.falsity|.eqZero _|.gtZero _=>1
  | .conj a b|.disj a b=>1+a.size+b.size
  | .neg a=>1+a.size

def SAExpr.degree {n:ℕ}:SAExpr n→ℕ
  | .truth|.falsity=>0
  | .eqZero p|.gtZero p=> p.totalDegree
  | .conj a b|.disj a b=> max a.degree b.degree
  | .neg a=> a.degree

/-- Complexity bounds both expression length (hence the number of
polynomial occurrences) and every describing polynomial's total degree. -/
def SemialgebraicComplexity {n:ℕ} (D:ℕ) (S:Set (Ambient n)):Prop :=
  ∃ a:SAExpr n,a.size≤ D ∧ a.degree≤ D ∧ a.denotation=S

/-- The actual coordinate-projection characterization of real
semialgebraic dimension. No abstract dimension oracle is stipulated. -/
def coordinateProjection {n k:ℕ} (e:Fin k ↪ Fin n) (x:Ambient n):Ambient k :=
  WithLp.toLp 2 (fun j=> x (e j))

def hasCoordinateInterior {n:ℕ} (S:Set (Ambient n)) (k:ℕ):Prop :=
  ∃e:Fin k ↪ Fin n,(interior (coordinateProjection e '' S)).Nonempty

def realDimensionLE {n:ℕ} (S:Set (Ambient n)) (k:ℕ):Prop :=
  ∀j:ℕ,k < j → ¬hasCoordinateInterior S j

end
end R604

-- Vocabulary from R604.ActualOperatorDefinitions
@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal BigOperators
noncomputable section
/-- Genuine centered line average: no frequency proxy and no
finite-radius truncation of the supremum. -/
def lineAverage {n:ℕ} (v:Ambient n) (R:ℝ)
    (f:Ambient n→ℂ) (x:Ambient n):ℝ :=
  (2*R)⁻¹ * ∫ t in -R..R, ‖f (x - t • v)‖

/-- Actual finite-label independent-radius group box averages, over
the formal cube of integration variables. Zero/repeated/linearly
dependent vectors are permitted by the definition. -/
def groupAverage {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (f:Ambient n→ℂ) (x:Ambient n):ℝ :=
  ((2:ℝ)^s)⁻¹ * ∫ t in {t:Ambient s|∀i:Fin s, t i∈Icc (-1:ℝ) 1},
    ‖f (x - ∑ i:Fin s,(r i*t i) • v i)‖

def groupMaximal {n s:ℕ} {α:Type*} (E:Finset α) (V:α→Fin s→Ambient n)
    (f:Ambient n→ℂ) (x:Ambient n):ℝ≥0∞ :=
  ⨆ z∈E, ⨆ r:Fin s→ℝ, ⨆ (_:∀i:Fin s,0< r i),
    ENNReal.ofReal (groupAverage (V z) r f x)

def groupGraphPoint {a n s:ℕ} (V:Ambient a→Fin s→Ambient n)
    (z:Ambient a):Ambient (a+s*n) :=
  WithLp.toLp 2 (Fin.addCases (fun i=> z i)
    (fun j=> V z (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2))

def GroupCarrier {a n s:ℕ} (D k:ℕ)
    (S:Set (Ambient a)) (V:Ambient a→Fin s→Ambient n):Prop :=
  SemialgebraicComplexity D S ∧
    SemialgebraicComplexity D (groupGraphPoint V '' S) ∧ realDimensionLE S k

abbrev PlaneMatrix (n:ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Real Grassmannian represented by its actual orthogonal projection
matrices, precisely rank d, symmetric and idempotent. -/
def IsPlaneProjection {n:ℕ} (d:ℕ) (P:PlaneMatrix n):Prop :=
  P.transpose=P ∧ P*P=P ∧ P.rank=d

def planeRange {n:ℕ} (P:PlaneMatrix n):Set (Ambient n) :=
  {x | ∀i:Fin n, (P.mulVec (fun j=> x j)) i=x i}

/-- Actual normalized Euclidean Hausdorff measure (Mathlib μHE[d],
not the unnormalized diameter gauge μH[d]). -/
def planeAverage {n:ℕ} (d:ℕ) (P:PlaneMatrix n) (R:ℝ)
    (f:Ambient n→ℂ) (x:Ambient n):ℝ :=
  (R^d)⁻¹ * ∫ h in planeRange P ∩ Metric.ball (0:Ambient n) R,
    ‖f (x-h)‖ ∂Measure.euclideanHausdorffMeasure d

abbrev MaxOperator (n:ℕ) := (Ambient n→ℂ) → Ambient n→ℝ≥0∞

/-- Actual operator seminorm: all nonzero input functions with genuine
finite Lp norm, not just a discrete or finite Fourier family. -/
def strongOperatorNorm {n:ℕ} (p:ℝ≥0∞) (M:MaxOperator n):ℝ≥0∞ :=
  ⨆ f:Ambient n→ℂ, ⨆ (_:MemLp f p volume),
    ⨆ (_:eLpNorm f p volume ≠ 0), eLpNorm (M f) p volume / eLpNorm f p volume

end
end R604

-- Vocabulary from R604.ActualFrequencyProjection
@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
abbrev AmbientL2 (n:ℕ):=Lp ℂ 2 (volume:Measure (Ambient n))

def frequencyRestriction (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):AmbientL2 n:=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator (f:Ambient n→ℂ))

theorem frequencyRestriction_ae (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    (frequencyRestriction n S hS f :Ambient n→ℂ)=ᵐ[volume] S.indicator (f:Ambient n→ℂ):=
  MemLp.coeFn_toLp _

theorem frequencyRestriction_add (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f g:AmbientL2 n):
    frequencyRestriction n S hS (f+g)=frequencyRestriction n S hS f+frequencyRestriction n S hS g:=by
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (f+g),frequencyRestriction_ae n S hS f,frequencyRestriction_ae n S hS g,
    Lp.coeFn_add f g,Lp.coeFn_add (frequencyRestriction n S hS f) (frequencyRestriction n S hS g)] with x h hF hG hA hB
  rw [h,hB,Pi.add_apply,hF,hG]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx];exact hA
  · simp [hx]

theorem frequencyRestriction_smul (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (c:ℂ) (f:AmbientL2 n):
    frequencyRestriction n S hS (c • f)=c • frequencyRestriction n S hS f:=by
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (c • f),frequencyRestriction_ae n S hS f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (frequencyRestriction n S hS f)] with x h hF hA hB
  rw [h,hB,Pi.smul_apply,hF]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx];exact hA
  · simp [hx]

/-- The actual orthogonal Fourier restriction on a measurable frequency
set, conjugated by the genuine unitary Plancherel transform. -/
def actualFrequencyProjection (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) :
    AmbientL2 n→ₗ[ℂ] AmbientL2 n where
  toFun f:= (Lp.fourierTransformₗᵢ (Ambient n) ℂ).symm (frequencyRestriction n S hS ((Lp.fourierTransformₗᵢ (Ambient n) ℂ) f))
  map_add' f g:=by rw [map_add,frequencyRestriction_add,map_add]
  map_smul' c f:=by rw [map_smul,frequencyRestriction_smul,map_smul];rfl

end
end R604

-- Vocabulary from R604.ActualBoundedMultiplier
@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
structure BoundedFrequencySymbol (n:ℕ) where
  value : Ambient n→ℂ
  measurable : Measurable value
  bound : ℝ
  bounded : ∀ξ,‖value ξ‖≤ bound

def BoundedFrequencySymbol.mul {n:ℕ} (m k:BoundedFrequencySymbol n):BoundedFrequencySymbol n where
  value ξ:=m.value ξ*k.value ξ
  measurable:=m.measurable.mul k.measurable
  bound:=max m.bound 0*max k.bound 0
  bounded ξ:=by
    rw [norm_mul]
    exact mul_le_mul (m.bounded ξ |>.trans (le_max_left _ _)) (k.bounded ξ |>.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

theorem BoundedFrequencySymbol.memLp_mul {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    MemLp (fun ξ=> m.value ξ*f ξ) 2 volume:=by
  exact (Lp.memLp f).of_le_mul (m.measurable.aestronglyMeasurable.mul (Lp.memLp f).aestronglyMeasurable)
    (Filter.Eventually.of_forall (fun ξ=> by rw [norm_mul];exact mul_le_mul_of_nonneg_right (m.bounded ξ) (norm_nonneg _)))

def boundedFrequencyMul {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):AmbientL2 n:=
  (m.memLp_mul f).toLp (fun ξ=> m.value ξ*f ξ)

theorem boundedFrequencyMul_ae {n:ℕ} (m:BoundedFrequencySymbol n) (f:AmbientL2 n):
    (boundedFrequencyMul m f:Ambient n→ℂ)=ᵐ[volume] (fun ξ=> m.value ξ*f ξ):=
  MemLp.coeFn_toLp _

/-- Literal Fourier conjugation of multiplication by an honest
measurable bounded symbol, not an abstract comparison operator. -/
def actualBoundedMultiplier {n:ℕ} (m:BoundedFrequencySymbol n) :
    AmbientL2 n→ₗ[ℂ] AmbientL2 n where
  toFun f:=(Lp.fourierTransformₗᵢ (Ambient n) ℂ).symm
    (boundedFrequencyMul m ((Lp.fourierTransformₗᵢ (Ambient n) ℂ) f))
  map_add' f g:=by
    let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
    apply F.injective
    change F (F.symm (boundedFrequencyMul m (F (f+g))))=
      F (F.symm (boundedFrequencyMul m (F f))+F.symm (boundedFrequencyMul m (F g)))
    simp only [map_add,LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [boundedFrequencyMul_ae m ((F f)+(F g)),boundedFrequencyMul_ae m (F f),
      boundedFrequencyMul_ae m (F g),Lp.coeFn_add (F f) (F g),
      Lp.coeFn_add (boundedFrequencyMul m (F f)) (boundedFrequencyMul m (F g))] with ξ h hF hG hA hB
    rw [h,hA,hB,Pi.add_apply,Pi.add_apply,hF,hG,mul_add]
  map_smul' c f:=by
    let F:=Lp.fourierTransformₗᵢ (Ambient n) ℂ
    apply F.injective
    change F (F.symm (boundedFrequencyMul m (F (c • f))))=
      F (c • F.symm (boundedFrequencyMul m (F f)))
    simp only [map_smul,LinearIsometryEquiv.apply_symm_apply]
    apply Lp.ext
    filter_upwards [boundedFrequencyMul_ae m (c • F f),boundedFrequencyMul_ae m (F f),
      Lp.coeFn_smul c (F f),Lp.coeFn_smul c (boundedFrequencyMul m (F f))] with ξ h hF hA hB
    simp only [h,hA,hB,Pi.smul_apply,hF,smul_eq_mul]
    ring

end
end R604

-- Vocabulary from R604.ActualAmbientFourierL1L2
@[expose] public section
namespace R604
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap TemperedDistribution ContDiff InnerProductSpace
noncomputable section
abbrev AmbientPacket (n:ℕ):=SchwartzMap (Ambient n) ℂ

end
end R604

-- Vocabulary from R604.ActualFormalKernelMajorant
@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
def formalLinear {n s:ℕ} (v:Fin s→Ambient n):Ambient s→L[ℝ] Ambient n:=
  ({toFun:=fun t=>∑i:Fin s,t i • v i
    map_add':=by intro x y;simp [add_smul,Finset.sum_add_distrib]
    map_smul':=by intro c x;simp [smul_smul,Finset.smul_sum]}:Ambient s→ₗ[ℝ] Ambient n).toContinuousLinearMap

end
end R604

-- Vocabulary from R604.ActualSmoothL2Lower
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
def ambientAbsFun {n:ℕ} (f:AmbientL2 n):Ambient n→ℂ:=fun x=>(‖f x‖:ℂ)

theorem ambientAbsFun_memLp {n:ℕ} (f:AmbientL2 n):MemLp (ambientAbsFun f) 2 volume:=by
  apply (Lp.memLp f).of_le_mul (c:=1) (Complex.continuous_ofReal.measurable.comp (Lp.stronglyMeasurable f).measurable.norm).aestronglyMeasurable
  -- direct a.e. norm identity
  filter_upwards [] with x
  simp [ambientAbsFun,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]

def ambientAbsLp {n:ℕ} (f:AmbientL2 n):AmbientL2 n:=(ambientAbsFun_memLp f).toLp _

end
end R604

-- Vocabulary from R604.ActualNormalizedChain
@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
/-- Genuine local analytic derivative chain hypotheses. Distinguished
pivot vanishing, independence, dimension bound and weight mass are
consequences, not baked into this data. The global semialgebraic
preparation is a separate theorem and is not assumed here. -/
structure FiberChainData (n:ℕ) (a c:ℝ) where
  b:ℕ
  X:ℕ→ℝ→Ambient n
  w:ℕ→ℝ→ℝ
  pivot:ℕ→Fin n
  sign:ℕ→ℝ
  sign_unit:∀j≤ b,|sign j|=1
  pivot_value:∀j≤ b,∀t∈Ioo a c,X j t (pivot j)=sign j
  coordinate_bound:∀j≤ b,∀t∈Ioo a c,∀i:Fin n,|X j t i|≤1
  weight_pos:∀j< b,∀t∈Ioo a c,0< w j t
  weight_cont:∀j< b,ContinuousOn (w j) (Ioo a c)
  deriv_eq:∀j< b,∀t∈Ioo a c,HasDerivAt (X j) (w j t • X (j+1) t) t
  last_constant:∃V:Ambient n,∀t∈Ioo a c,X b t=V

end
end R604

-- Vocabulary from R604.ActualChainExtension
@[expose] public section
namespace R604
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
def chainVectorIntegrand {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ):ℝ→Ambient n:=
  (Ioo a c).indicator (fun t=> D.w j t • D.X (j+1) t)

def chainExtended {n:ℕ} {a c:ℝ} (D:FiberChainData n a c) (j:ℕ) (t:ℝ):Ambient n:=
  if j< D.b then D.X j ((a+c)/2)+(∫u in ((a+c)/2)..t,chainVectorIntegrand D j u)
  else D.X j ((a+c)/2)

end
end R604

-- Vocabulary from R604.ActualCurveComparisonData
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
noncomputable section
def curvePatternCount (s m:ℕ):ℕ:=(2^m)^s

def curveFlatCount (s m:ℕ):ℕ:=curvePatternCount s m*(s*m)

end
end R604

-- Vocabulary from R604.ActualComparisonTelescope
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
def ennL2Size {X:Type*}[MeasurableSpace X](μ:Measure X)(f:X→ℝ≥0∞):ℝ≥0∞:=
  (∫⁻x,(f x)^2∂μ)^(1/2:ℝ)

end
end R604

-- Vocabulary from R604.ActualSAAtomPolynomial
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
def saEval {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x:Ambient n):ℝ:=
    MvPolynomial.eval (fun i=> x i) p

end
end R604

-- Vocabulary from R604.ActualScalarParameterFibers
@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section
def concatAmbient {n m:ℕ}(y:Ambient n)(x:Ambient m):Ambient (n+m):=
  WithLp.toLp 2 (Fin.addCases (fun i=> y i) (fun i=> x i))

end
end R604

-- Vocabulary from R604.ActualUnivariateCut
@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section
def scalarPoint (t:ℝ):Ambient 1:=WithLp.toLp 2 (fun _=> t)

end
end R604

-- Vocabulary from R604.ActualMixedCurveBranchCount
@[expose] public section
namespace R604
open Set Polynomial
noncomputable section
universe u
def actualTopologicalComponents {X:Type u}[TopologicalSpace X](S:Set X):Type u :=
  {C:Set X//∃x∈S,C=connectedComponentIn S x}

end
end R604

-- Vocabulary from R604.ActualCADInduction
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
def cadProjectionBudget (M:ℕ):ℕ:=
  M*(M+1)*(M+1)+(M*(M+1))^2*(M+1)^2*(2*M+1)+4*M^2+1

def cadStackCountBudget (M:ℕ):ℕ:=2*(M*(M+1)*M+1)

def cadStackSizeCost (M:ℕ):ℕ:=2+M*(M+1)*(2*M+2)

def cadBudget : ℕ→ℕ→ℕ
  | 0,_=>1
  | n+1,M=>
    let B:=cadBudget n (cadProjectionBudget M)
    B*cadStackCountBudget M+B+cadStackSizeCost M+2*M+1

end
end R604

-- Vocabulary from R604.ActualCADQuantitativeQE
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical Topology
noncomputable section
def cadQEBudget (n M:ℕ):ℕ:=
  let B:=cadBudget n (cadProjectionBudget M)
  1+B*(B+1)

end
end R604

-- Vocabulary from R604.ActualCADQuantitativeBlock
@[expose] public section
namespace R604
open Polynomial Set
open scoped Classical
noncomputable section
def cadProjectionBudgetPoly:ℕ[X]:=
  X*(X+1)*(X+1)+(X*(X+1))^2*(X+1)^2*(2*X+1)+4*X^2+1

def cadStackCountBudgetPoly:ℕ[X]:=2*(X*(X+1)*X+1)

def cadStackSizeCostPoly:ℕ[X]:=2+X*(X+1)*(2*X+2)

def cadBudgetPoly:ℕ→ℕ[X]
  | 0=>1
  | n+1=>
    let B:=(cadBudgetPoly n).comp cadProjectionBudgetPoly
    B*cadStackCountBudgetPoly+B+cadStackSizeCostPoly+2*X+1

def cadQEBudgetPoly (n:ℕ):ℕ[X]:=
  let B:=(cadBudgetPoly n).comp cadProjectionBudgetPoly
  1+B*(B+1)

def cadExistBlockBudget (n:ℕ):ℕ→ℕ→ℕ
  | 0,M=> M
  | m+1,M=> cadExistBlockBudget n m (cadQEBudget (n+m) M)

def cadExistBlockBudgetPoly (n:ℕ):ℕ→ℕ[X]
  | 0=> X
  | m+1=>(cadExistBlockBudgetPoly n m).comp (cadQEBudgetPoly (n+m))

end
end R604

-- Vocabulary from R604.ActualCADFreeChart
@[expose] public section
namespace R604
open Set Filter Polynomial MeasureTheory
open scoped Classical Topology
noncomputable section
/-- Free-coordinate charts use an actual open domain and analytic coordinate
maps; the designated coordinate projection is inverse on that domain. -/
structure CADFreeChart {n:ℕ}(S:Set (Ambient n)) where
  m:ℕ
  e:Fin m↪Fin n
  U:Set (Ambient m)
  openU:IsOpen U
  nonemptyU:U.Nonempty
  f:Ambient m→Ambient n
  range_eq:f '' U=S
  inverse_coordinates:∀x∈U,coordinateProjection e (f x)=x
  analytic_coordinates:∀x∈U,∀j,AnalyticAt ℝ (fun y=> f y j) x

theorem CADFreeChart.mapsTo {n:ℕ}{S:Set (Ambient n)}(A:CADFreeChart S):
    MapsTo A.f A.U S:=by
  intro x hx
  have H:A.f x∈A.f '' A.U:=⟨x,hx,rfl⟩
  exact Eq.mp (congrArg (fun T:Set (Ambient n)=> A.f x∈T) A.range_eq) H

end
end R604

-- Vocabulary from R604.ActualGeneralMixedBranchCount
@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000
def actualBranchDomainBudgetPoly (n:ℕ):ℕ[X]:=
  ∑i:Fin (n+1),(cadExistBlockBudgetPoly i.val n).comp (cadBudgetPoly n+Polynomial.C (2*i.val+2))

def actualBranchFrameBudgetPoly (n:ℕ):ℕ[X]:=
  1+Polynomial.C n*(2*(cadBudgetPoly n+1))+cadBudgetPoly n

def actualBranchCoefficientPoly (n:ℕ):ℕ[X]:=
  cadBudgetPoly n*(2*(actualBranchDomainBudgetPoly n)^2+Polynomial.C n*actualBranchFrameBudgetPoly n+5)^n*
    (actualBranchFrameBudgetPoly n+1)^(n+1)

end
end R604

-- Vocabulary from R604.ActualWallFrequencyFormula
@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial Polynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
def wallZeroBudgetPoly (k n d:ℕ):ℕ[X]:=
  1+Polynomial.C d*((cadExistBlockBudgetPoly k n).comp (Polynomial.X+2)+1)

end
end R604

-- Vocabulary from R604.ActualWallFrequencyProjectionFormula
@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial Polynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
def wallFrequencySet {k n d:ℕ}(C:Set (Ambient k))(X:Fin d→Ambient k→Ambient n):Set (Ambient n):=
  {ξ|∃z∈C,∃i,⟪ξ,X i z⟫_ℝ=0}

end
end R604

-- Vocabulary from R604.ActualWallOrthogonality
@[expose] public section
namespace R604
open Set MeasureTheory Filter MvPolynomial Polynomial
open scoped Classical Topology ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
def wallOverlapPoly (k n d:ℕ):ℕ[X]:=(actualBranchCoefficientPoly k).comp (wallZeroBudgetPoly k n d)

end
end R604

-- Vocabulary from R604.ActualWallEndpointFormula
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
def wallEndpointBudgetPoly (m:ℕ):ℕ[X]:=
  2*Polynomial.X+ (cadQEBudgetPoly (m+2)).comp (Polynomial.X+6)+9

end
end R604

-- Vocabulary from R604.ActualAllowedRadiusMax
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000
def allowedRadiusMax {α:Type*}{n s:ℕ}(E:Finset α)(U:α→Set (Fin s→ℝ))
    (R:α→(Fin s→ℝ)→Ambient n→ℂ)(x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r∈U z,ENNReal.ofReal ‖R z r x‖

end
end R604

-- Vocabulary from R604.ActualGroupScaleSquared
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000
def groupScaleSquared (k N:ℕ):ℝ≥0∞:=
  if k=0 then 1 else if k=1 then (ENNReal.ofReal (Real.log (2+(N:ℝ))))^2
  else (N:ℝ≥0∞)^(((k:ℝ)-1)/(k:ℝ))

end
end R604

-- Vocabulary from R604.ActualWallFiberClosureQE
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2000000
def wallFiberClosureBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadQEBudgetPoly (m+1+n)).comp
    ((cadExistBlockBudgetPoly (m+1+n+1) (1+n)).comp (Polynomial.X+Polynomial.C (6+4*n))+4)+1

end
end R604

-- Vocabulary from R604.ActualWallSquareReceiver
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 2000000
def wallCellLabels {α β:Type*}(E:Finset α)(κ:α→β)(i:β):Finset α:=E.filter (fun z=>κ z=i)

end
end R604

-- Vocabulary from R604.ActualWallPreparedGraphData
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology
noncomputable section
/-- Original Section 9 prepared graph. The finite roster is exactly
the nonzero normalized derivative columns of the actual chains.
The graph's independent/free coordinates are y,t; the actual
polynomial wall remains in original graph coordinates. The
dependent data are the analytic chart and actual polynomial
descriptions, not hypotheses about operator energies or dimension
of the comparison vectors. -/
structure WallPreparedGraphData (m a n s q D:ℕ) where
  S:Set (Ambient a)
  hS:SemialgebraicComplexity D S
  e:Fin (m+1)↪Fin a
  U:Set (Ambient (m+1))
  hUOpen:IsOpen U
  hUNonempty:U.Nonempty
  J:Ambient (m+1)→Ambient a
  hJRange:J '' U=S
  hJInverse:∀z∈U,coordinateProjection e (J z)=z
  hJAnalytic:∀z∈U,∀j,AnalyticAt ℝ (fun y=> J y j) z
  Y:Set (Ambient m)
  l:Ambient m→ℝ
  r:Ambient m→ℝ
  hLR:∀y,l y< r y
  hU:∀y t,concatAmbient y (scalarPoint t)∈U↔y∈Y∧t∈Ioo (l y) (r y)
  C:∀y,Fin s→FiberChainData n (l y) (r y)
  b:Fin s→ℕ
  hb:∀y i,(C y i).b=b i
  hq:∀i,b i< q
  B:Fin s→Fin q→SAExpr ((m+1)+n)
  hBS:∀i j,(B i j).size≤ D
  hBD:∀i j,(B i j).degree≤ D
  hB:∀y∈Y,∀i j t w,(B i j).holds (concatAmbient (concatAmbient y (scalarPoint t)) w)↔
      t∈Ioo (l y) (r y)∧w=chainExtended (C y i) j.val t
  d:ℕ
  col:Fin d≃(Σ i:Fin s,Fin (b i+1))
  X:Fin d→Ambient a→Ambient n
  hX:∀y∈Y,∀t∈Ioo (l y) (r y),∀j,
    X j (J (concatAmbient y (scalarPoint t)))=chainExtended (C y (col j).1) (col j).2.val t
  hXNonzero:∀i,∀z∈S,X i z≠0
  G:Fin d→SAExpr (a+n)
  hGS:∀i,(G i).size≤ D
  hGD:∀i,(G i).degree≤ D
  hG:∀i z v,(G i).holds (concatAmbient z v)↔z∈S∧v=X i z

def WallPreparedGraphData.chart {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D):
    CADFreeChart P.S:=⟨m+1,P.e,P.U,P.hUOpen,P.hUNonempty,P.J,P.hJRange,P.hJInverse,P.hJAnalytic⟩

def WallPreparedGraphData.graphPoint {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (y:Ambient m)(t:ℝ):Ambient a:=P.J (concatAmbient y (scalarPoint t))

theorem WallPreparedGraphData.graphPoint_mem {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    {y:Ambient m}{t:ℝ}(hy:y∈P.Y)(ht:t∈Ioo (P.l y) (P.r y)):
    P.graphPoint y t∈P.S:=
  P.chart.mapsTo ((P.hU y t).2 ⟨hy,ht⟩)

end
end R604

-- Vocabulary from R604.ActualWallPreparedGeometry
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
def WallPreparedGraphData.wallComplement {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D)(Q:MvPolynomial (Fin a) ℝ):Set (Ambient a):=
  {z∈P.S|saEval Q z≠0}

def WallPreparedGraphData.offWallLabels {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D)(Q:MvPolynomial (Fin a) ℝ):Type:=
  {z:Ambient m×ℝ|z.1∈P.Y∧z.2∈Ioo (P.l z.1) (P.r z.1)∧saEval Q (P.graphPoint z.1 z.2)≠0}

def WallPreparedGraphData.cellOf {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(z:P.offWallLabels Q):actualTopologicalComponents (P.wallComplement Q):=
  ⟨connectedComponentIn (P.wallComplement Q) (P.graphPoint z.val.1 z.val.2),
    P.graphPoint z.val.1 z.val.2,⟨P.graphPoint_mem z.property.1 z.property.2.1,z.property.2.2⟩,rfl⟩

end
end R604

-- Vocabulary from R604.ActualWallAllLabels
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000
def WallPreparedGraphData.labels {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D):Type:=
  {z:Ambient m×ℝ|z.1∈P.Y∧z.2∈Ioo (P.l z.1) (P.r z.1)}

def WallPreparedGraphData.onWall {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(z:P.labels):Prop:=saEval Q (P.graphPoint z.val.1 z.val.2)=0

def WallPreparedGraphData.offWallEmbed {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ):P.offWallLabels Q↪P.labels where
  toFun z:=⟨z.val,z.property.1,z.property.2.1⟩
  inj' :=fun x y h=> Subtype.ext (congrArg (fun z:P.labels=> z.val) h)

def WallPreparedGraphData.original {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (z:P.labels)(i:Fin s):Ambient n:=chainExtended (P.C z.val.1 i) 0 z.val.2

def WallPreparedGraphData.offWallFinset {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(E:Finset P.labels):Finset (P.offWallLabels Q):=
  E.preimage (P.offWallEmbed Q) (P.offWallEmbed Q).injective.injOn

end
end R604

-- Vocabulary from R604.HelperSignSymbol
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 1000000
/-- Literal sign, with value zero at the original zero hyperplane. -/
def actualComplexSign (t:ℝ):ℂ:=if 0< t then 1 else if t<0 then -1 else 0

theorem actualComplexSign_measurable:Measurable actualComplexSign:=by
  unfold actualComplexSign
  exact measurable_const.piecewise (measurableSet_lt measurable_const measurable_id)
    (measurable_const.piecewise (measurableSet_lt measurable_id measurable_const) measurable_const)

theorem actualComplexSign_norm (x:ℝ):‖actualComplexSign x‖≤1:=by
  unfold actualComplexSign
  by_cases hp:0< x
  · rw [if_pos hp,norm_one]
  · by_cases hn:x<0
    · rw [if_neg hp,if_pos hn,norm_neg,norm_one]
    · rw [if_neg hp,if_neg hn,norm_zero];norm_num

def actualDirectionalSign {n:ℕ}(u:Ambient n):BoundedFrequencySymbol n where
  value ξ:=actualComplexSign ⟪ξ,u⟫_ℝ
  measurable:=actualComplexSign_measurable.comp (by fun_prop)
  bound:=1
  bounded ξ:=actualComplexSign_norm _

def actualDirectionalSignProduct {n q:ℕ}(u:Fin q→Ambient n):BoundedFrequencySymbol n where
  value ξ:=∏j:Fin q,(actualDirectionalSign (u j)).value ξ
  measurable:=Finset.measurable_prod _ (fun j _=>(actualDirectionalSign (u j)).measurable)
  bound:=1
  bounded ξ:=by
    rw [norm_prod]
    calc _≤∏_:Fin q,(1:ℝ):=Finset.prod_le_prod₀ (fun _ _=> norm_nonneg _) (fun j _=> actualComplexSign_norm _)
         _=1:=by simp

end
end R604

-- Vocabulary from R604.HelperJointPsiSymbol
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000
def actualPsiArguments {n s:ℕ}(v:Fin s→Ambient n)(r:Fin s→ℝ)(ξ:Ambient n):Ambient s:=
  (formalLinear (fun i=> r i • v i)).adjoint ξ

def actualJointPsiSymbol {n s:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient n)(r:Fin s→ℝ):BoundedFrequencySymbol n where
  value ξ:=Ψ (actualPsiArguments v r ξ)
  measurable:=Ψ.continuous.measurable.comp ((formalLinear (fun i=> r i • v i)).adjoint.continuous.measurable)
  bound:=SchwartzMap.seminorm ℝ 0 0 Ψ
  bounded ξ:=SchwartzMap.norm_le_seminorm ℝ Ψ _

def actualAugmentedPsiSymbol {n s q:ℕ}(Ψ:AmbientPacket s)(v:Fin s→Ambient n)(u:Fin q→Ambient n)(r:Fin s→ℝ):
    BoundedFrequencySymbol n:=(actualJointPsiSymbol Ψ v r).mul (actualDirectionalSignProduct u)

end
end R604

-- Vocabulary from R604.HelperJointPsiSubstitution
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1000000
/-- A unit-box cutoff; every compactly supported smooth Ψ can be put
in this class by a single fixed dilation, independent of label/radius. -/
def JointPsiUnitSupport {s:ℕ}(Ψ:AmbientPacket s):Prop:=
  ∀y:Ambient s,Ψ y≠0→∀i:Fin s,|y i|≤1

end
end R604

-- Vocabulary from R604.HelperAugmentedPsiAllRadii
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal Topology InnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1400000
def augmentedPsiMaxRat {n s q:ℕ}{α:Type*}(Ψ:AmbientPacket s)(E:Finset α)
    (v:α→Fin s→Ambient n)(u:α→Fin q→Ambient n)(f:AmbientL2 n)(x:Ambient n):ℝ≥0∞:=
  ⨆z∈E,⨆r:Fin s→ℚ,⨆(_:∀i,0< r i),ENNReal.ofReal ‖actualBoundedMultiplier
    (actualAugmentedPsiSymbol Ψ (v z) (u z) (fun i=>(r i:ℝ))) f x‖

end
end R604

-- Vocabulary from R604.ActualWallL2OperatorNorm
@[expose] public section
namespace R604
open Set Filter MeasureTheory
open scoped Classical ENNReal
noncomputable section
/-- The full L² operator norm over all Hilbert-space elements; the
zero input is not used as a ratio. -/
def wallL2OperatorNorm {n:ℕ}(M:AmbientL2 n→Ambient n→ℝ≥0∞):ℝ≥0∞:=
  ⨆f:AmbientL2 n,⨆(_:f≠0),ennL2Size volume (M f)/ENNReal.ofReal ‖f‖

end
end R604

-- Vocabulary from R604.ActualJointPlaneFrameInvariant
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
def JointPsiRadial {d:ℕ}(Ψ:AmbientPacket d):Prop:=∀x y:Ambient d,‖x‖=‖y‖→Ψ x=Ψ y

end
end R604

-- Vocabulary from R604.HelperJointPsiUniformClass
@[expose] public section
namespace R604
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal ContDiff FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 1500000
def jointPsiDerivativeClass {s:ℕ}(Ψ:AmbientPacket s)(N:ℕ)(M:ℝ):Prop:=
  ∀j≤ N,∀y:Ambient s,‖iteratedFDeriv ℝ j Ψ y‖≤ M

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical ContDiff SchwartzMap Topology
theorem original_proposition10_1_augmented_maximal (a n s q k:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀(Ψ:Ambient s→ℂ)(hC:HasCompactSupport Ψ)(hS:ContDiff ℝ ∞ Ψ)(R M:ℝ),
      1≤ R→0≤ M→(∀y,Ψ y≠0→∀i,|y i|≤ R)→(∀j≤ L,∀y,‖iteratedFDeriv ℝ j Ψ y‖≤ M)→
      ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin (s+q)→Ambient (n+1)},
      GroupCarrier D k S V→∀{α:Type*}(E:Finset α)(y:α→Ambient a),(∀z∈E,y z∈S)→
      ∀N:ℕ,E.card≤ N→∀f:AmbientL2 (n+1),
      let ψ:=hC.toSchwartzMap hS
      let v:=fun (z:α) (i:Fin s)=> V (y z) (Fin.castAdd q i)
      let u:=fun (z:α) (i:Fin q)=> V (y z) (Fin.natAdd s i)
      ∃F:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀z r,(actualBoundedMultiplier (actualAugmentedPsiSymbol ψ (v z) (u z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]F z r)∧
        (∀ᵐx:Ambient (n+1)∂volume,(∀z∈E,Continuous (fun r=> F z r x))∧
          (⨆z∈E,⨆r:Fin s→ℝ,⨆(_:∀i,0< r i),ENNReal.ofReal ‖F z r x‖)=augmentedPsiMaxRat ψ E v u f x)∧
        (∫⁻x,(⨆z∈E,⨆r:Fin s→ℝ,⨆(_:∀i,0< r i),ENNReal.ofReal ‖F z r x‖)^2∂volume)≤
          C*(ENNReal.ofReal (M*R^L+1))^P*((p.eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N*ENNReal.ofReal ‖f‖^2:= by sorry
end

section
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
theorem original_augmented_maximal_square_sum (a n s q k:ℕ):
    ∃L P:ℕ,∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧
    ∀{β:Type*}(B:Finset β)(Ψ:β→AmbientPacket s)(R M:ℝ),1≤ R→0≤ M→
      (∀b∈B,∀y,Ψ b y≠0→∀i,|y i|≤ R)→(∀b∈B,jointPsiDerivativeClass (Ψ b) L M)→
      ∀{D:ℕ}{S:Set (Ambient a)}{V:Ambient a→Fin (s+q)→Ambient (n+1)},
      GroupCarrier D k S V→∀{α:Type*}(E:Finset α)(y:α→Ambient a),(∀z∈E,y z∈S)→
      ∀N:ℕ,E.card≤ N→∀(pCount:ℕ[X]),B.card≤ pCount.eval D→∀f:AmbientL2 (n+1),
      (∫⁻x,∑b∈B,(augmentedPsiMaxRat (Ψ b) E (fun z i=> V (y z) (Fin.castAdd q i))
        (fun z i=> V (y z) (Fin.natAdd s i)) f x)^2∂volume)≤
      C*(ENNReal.ofReal (M*R^L+1))^P*(((pCount*p).eval D:ℕ):ℝ≥0∞)*groupScaleSquared k N*ENNReal.ofReal ‖f‖^2:= by sorry
end

section
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
theorem paper_joint_theorem_9_1_uniform (m a n s q:ℕ)(Ψ:AmbientPacket s)(hΨ:JointPsiUnitSupport Ψ):
    ∃C:ℝ≥0∞,C≠⊤∧∀{D L:ℕ}
    (P:WallPreparedGraphData m a (n+1) s q D)
    (Q:MvPolynomial (Fin a) ℝ),Q.totalDegree≤ L→1≤ L→
    let K:=cadExistBlockBudget (m+1) a (D+L+3+2*(m+1)+2)
    let α:=P.offWallLabels Q
    let β:=actualTopologicalComponents (P.wallComplement Q)
    let v:=P.original∘P.offWallEmbed Q
    ∃B:SAExpr (m+2),B.size≤(wallEndpointBudgetPoly m).eval K∧B.degree≤(wallEndpointBudgetPoly m).eval K∧
    ∃W:Ambient (m+2)→Fin (curveFlatCount s q)→Ambient (n+1),
      GroupCarrier ((wallEndpointBudgetPoly m).eval K+
        (1+curveFlatCount s q*((wallFiberClosureBudgetPoly m (n+1)).eval D+1))+
        (wallEndpointBudgetPoly m).eval K+2) m
        B.denotation W∧
    ∃p:α→Ambient (m+2),(∀z,B.holds (p z))∧
    ∃I:Finset β,(∀i:β,i∈I)∧
    ∃hΓ:∀i:β,MeasurableSet (wallFrequencySet i.val P.X),
      (∀f:AmbientL2 (n+1),∑i∈I,‖actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f‖^2≤
        (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ)*‖f‖^2)∧
      ∃R:AmbientL2 (n+1)→P.labels→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀f z r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ (P.original z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume]R f z r)∧
      (∀f z,∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=> R f z r x))∧
      ∀(E:Finset P.labels)(U:P.labels→Set (Fin s→ℝ))(f:AmbientL2 (n+1)),
      let EStar:=P.offWallFinset Q E
      let g:=fun i:β=> actualFrequencyProjection (n+1) (wallFrequencySet i.val P.X) (hΓ i) f
      let w:=W∘p
      let ES:=fun i:β=> wallCellLabels EStar (P.cellOf Q) i
      let AF:=fun (i:β) (h:AmbientL2 (n+1))=> allowedRadiusMax (ES i) (U∘P.offWallEmbed Q) (R h∘P.offWallEmbed Q)
      let BF:=fun (i:β)(h:AmbientL2 (n+1))=> groupMaximal (ES i) w h
      let localSq:=(∑i∈I,(ennL2Size volume (AF i (g i))+
          C*ennL2Size volume (BF i (g i)))^2)^(1/2:ℝ)
      ennL2Size volume (allowedRadiusMax E U (R f))≤
        ennL2Size volume (allowedRadiusMax (E.filter (P.onWall Q)) U (R f))+
        C*ennL2Size volume (groupMaximal EStar w f)+localSq∧
      localSq≤ max 1 C*(⨆i∈I,wallL2OperatorNorm (AF i)+strongOperatorNorm 2 (groupMaximal (ES i) w))*
        (ENNReal.ofReal (((wallOverlapPoly a (n+1) P.d).eval D*L^m:ℕ):ℝ))^(1/2:ℝ)*ENNReal.ofReal ‖f‖:= by sorry
end

section
open Set MeasureTheory
open scoped InnerProductSpace ENNReal
theorem actual_joint_plane_frame_independent {n d:ℕ}(P:PlaneMatrix n)(hP:IsPlaneProjection d P)
    (v w:Fin d→Ambient n)(hv:Orthonormal ℝ v)(hw:Orthonormal ℝ w)
    (hV:∀i,v i∈planeRange P)(hW:∀i,w i∈planeRange P)(Ψ:AmbientPacket d)(hΨ:JointPsiRadial Ψ)(R:ℝ):
    ∀ξ:Ambient n,(actualJointPsiSymbol Ψ v (fun _=> R)).value ξ=(actualJointPsiSymbol Ψ w (fun _=> R)).value ξ:= by sorry
end

section
open Set Metric MeasureTheory FourierTransform
open scoped ENNReal ContDiff FourierTransform SchwartzMap InnerProductSpace Convolution
theorem actual_radial_disk_cutoff (d:ℕ):
    ∃Ψ:AmbientPacket d,∃c:ℝ,0< c∧JointPsiRadial Ψ∧JointPsiUnitSupport Ψ∧
      (∀x,1≤‖x‖→Ψ x=0)∧(∀x,((𝓕⁻ Ψ) x).im=0∧0≤((𝓕⁻ Ψ) x).re)∧
      (∀x,‖x‖≤1→c≤((𝓕⁻ Ψ) x).re):= by sorry
end

section
open Set MeasureTheory Filter
open scoped Classical ENNReal
theorem paper_radial_disk_all_radii (n d:ℕ):
    ∃Ψ:AmbientPacket d,∃c:ℝ,0< c∧JointPsiRadial Ψ∧JointPsiUnitSupport Ψ∧
      (∀P:PlaneMatrix (n+1),∀hP:IsPlaneProjection d P,∀v:Fin d→Ambient (n+1),
      Orthonormal ℝ v→(∀i,v i∈planeRange P)→∀f:AmbientL2 (n+1),
      ∃R:(Fin d→ℝ)→Ambient (n+1)→ℂ,
      (∀r,(actualBoundedMultiplier (actualJointPsiSymbol Ψ v r) (ambientAbsLp f):Ambient (n+1)→ℂ)=ᵐ[volume]R r)∧
      (∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=> R r x))∧
      (∀ᵐx:Ambient (n+1)∂volume,∀r:ℝ,0< r→c*planeAverage d P r f x≤‖R (fun _=> r) x‖)):= by sorry
end

end
end R604
