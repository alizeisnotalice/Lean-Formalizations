module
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

abbrev MaxOperator (n:ℕ) := (Ambient n→ℂ) → Ambient n→ℝ≥0∞

/-- Actual operator seminorm: all nonzero input functions with genuine
finite Lp norm, not just a discrete or finite Fourier family. -/
def strongOperatorNorm {n:ℕ} (p:ℝ≥0∞) (M:MaxOperator n):ℝ≥0∞ :=
  ⨆ f:Ambient n→ℂ, ⨆ (_:MemLp f p volume),
    ⨆ (_:eLpNorm f p volume ≠ 0), eLpNorm (M f) p volume / eLpNorm f p volume

end
end R604

-- Vocabulary from R604.ActualRealFourierL1L2
@[expose] public section
namespace R604
open Set MeasureTheory Filter Function FourierTransform
open scoped ENNReal NNReal FourierTransform SchwartzMap TemperedDistribution ContDiff
noncomputable section
abbrev LinePacket:=SchwartzMap ℝ ℂ

end
end R604

-- Vocabulary from R604.ActualFrequencyProjection
@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
abbrev AmbientL2 (n:ℕ):=Lp ℂ 2 (volume:Measure (Ambient n))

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

-- Vocabulary from R604.ActualSmoothCutoff
@[expose] public section
namespace R604
open MeasureTheory Set Metric Filter FourierTransform Complex
open scoped ENNReal NNReal FourierTransform SchwartzMap ContDiff Convolution
noncomputable section
def wideCutoffBump : ContDiffBump (0:ℝ):=
  ⟨1,2,by norm_num,by norm_num⟩

def smoothExtraCutoff : LinePacket:=
  (wideCutoffBump.hasCompactSupport.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (fun t:ℝ=>(wideCutoffBump t:ℂ)) from Complex.ofRealCLM.contDiff.comp wideCutoffBump.contDiff)

def smallCutoffBump : ContDiffBump (0:ℝ):=
  ⟨1/16,1/8,by norm_num,by norm_num⟩

def smoothSeed : LinePacket:=
  (smallCutoffBump.hasCompactSupport.comp_left (show Complex.ofRealCLM 0=0 by simp)).toSchwartzMap
    (show ContDiff ℝ ∞ (fun t:ℝ=>(smallCutoffBump t:ℂ)) from Complex.ofRealCLM.contDiff.comp smallCutoffBump.contDiff)

def smoothSeedSquareMass:ℝ:=∫t:ℝ,(smallCutoffBump t)^2

def rawSmoothMainCutoff:LinePacket:=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) smoothSeed smoothSeed

def smoothMainCutoff:LinePacket:=(smoothSeedSquareMass⁻¹:ℂ) • rawSmoothMainCutoff

end
end R604

-- Vocabulary from R604.ActualSubstitutionIdentity
@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
def BoundedFrequencySymbol.prod {n:ℕ} {ι:Type*} (I:Finset ι)
    (m:ι→BoundedFrequencySymbol n):BoundedFrequencySymbol n where
  value ξ:=∏i∈I,(m i).value ξ
  measurable:=Finset.measurable_prod _ (fun i hi=>(m i).measurable)
  bound:=∏i∈I,max (m i).bound 0
  bounded ξ:=by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _=> norm_nonneg _) (fun i hi=>(m i).bounded ξ |>.trans (le_max_left _ _))

def directionFrequency {n:ℕ} (v:Ambient n) (r:ℝ) (φ:ℝ→ℂ)
    (hφ:Measurable φ) (B:ℝ) (hB:∀x,‖φ x‖≤ B):BoundedFrequencySymbol n where
  value ξ:=φ (r*⟪ξ,v⟫_ℝ)
  measurable:=hφ.comp (by fun_prop)
  bound:=B
  bounded ξ:=hB _

def smoothDirectionSymbol {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ)
    (φ:ℝ→ℂ) (hφ:Measurable φ) (A:ℝ) (hA:∀x,‖φ x‖≤ A):BoundedFrequencySymbol n:=
  BoundedFrequencySymbol.prod Finset.univ (fun i=> directionFrequency (v i) (r i) φ hφ A hA)

end
end R604

-- Vocabulary from R604.ActualAlternativeGood
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
def actualSmoothGroupSymbol {n s:ℕ} (v:Fin s→Ambient n) (r:Fin s→ℝ):BoundedFrequencySymbol n:=
  smoothDirectionSymbol v r smoothMainCutoff smoothMainCutoff.continuous.measurable
    (SchwartzMap.seminorm ℝ 0 0 smoothMainCutoff) (SchwartzMap.norm_le_seminorm ℝ smoothMainCutoff)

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

-- Vocabulary from R604.ActualMarkerWeightComparison
@[expose] public section
namespace R604
open Set MeasureTheory Metric
noncomputable section
def markerDistance (l r t:ℝ):ℝ:=min (t-l) (r-t)

end
end R604

-- Vocabulary from R604.ActualSamplingMarkerDistance
@[expose] public section
namespace R604
open Set MeasureTheory Filter Metric
open scoped ENNReal InnerProductSpace Topology
noncomputable section
def actualFiberMarkers {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c) (ξ:Ambient n):Set ℝ:=
  {u|u∈Ioo a c ∧ ∃i:Fin s,∃j≤ min (D i).b 1,⟪ξ,chainExtended (D i) j u⟫_ℝ=0}

def actualFiberMarkBad {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (t ρ:ℝ):Set (Ambient n):=
  {ξ|∃u∈actualFiberMarkers D ξ,|u-t|<ρ}

def actualNearestMarkerDistance {n s:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (t:ℝ) (ξ:Ambient n):ℝ:=
  sInf ((fun u:ℝ=>|u-t|) '' insert a (insert c (actualFiberMarkers D ξ)))

end
end R604

-- Vocabulary from R604.ActualSamplingPhysicalProbability
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal FourierTransform
noncomputable section
def actualSampleRadius {n s r:ℕ} {a c:ℝ} (D:Fin s→FiberChainData n a c)
    (t:ℝ) (R:Fin r→Ambient n):ℝ:=
  sInf (insert (markerDistance a c t) (Set.range (fun i=> actualNearestMarkerDistance D t (R i))))

/-- The actual input spectral probability, normalized by Plancherel. -/
def actualSpectralProbability {n:ℕ} (f:AmbientL2 n):Measure (Ambient n):=
  (ENNReal.ofReal ‖f‖^2)⁻¹ • volume.withDensity (fun ξ=> ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) ξ‖^2))

end
end R604

-- Vocabulary from R604.ActualComparisonFamily
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace
noncomputable section
/-- Literal finite-alternative comparison data for each original
label and radius vector. Geometry supplies expansions and the
actual good-frequency condition, not an assumed norm bound. -/
structure ActualComparisonFamily (n s d K:ℕ) (α:Type*) (v:α→Fin s→Ambient n) where
  w:α→Fin d→Ambient n
  I:α→Fin K→Fin s→Finset (Fin d)
  J:α→Fin d→Fin K
  coeff:α→(Fin s→ℚ)→Fin d→ℝ
  B:ℝ
  hB:1≤ B
  bad:α→Set (Ambient n)
  bad_meas:∀z,MeasurableSet (bad z)
  part:∀z σ i j,j∈I z σ i→J z j=σ
  expansion:∀z (r:Fin s→ℚ) σ i,(r i:ℝ) • v z i=∑j∈I z σ i,coeff z r j • w z j
  good:∀z (r:Fin s→ℚ),∀ᵐξ:Ambient n∂volume,ξ∉bad z→
      ∃σ:Fin K,∀j:Fin d,J z j=σ→∃i:Fin s,
        |coeff z r j*⟪ξ,w z j⟫_ℝ|≤ B*|(r i:ℝ)*⟪ξ,v z i⟫_ℝ|

end
end R604

-- Vocabulary from R604.ActualSamplingDescent
@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section
def comparisonGroup {α β:Type*} [DecidableEq β] (g:α→β) (E:Finset α) (a:β):Finset α:=
  E.filter (fun z=> g z=a)

end
end R604

-- Vocabulary from R604.ActualConflictAdjacency
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
/-- A finite ordered list of the present marks, with orientations
encoded by strict ranks. Equal heights are resolved by the original
distinct priority labels before passing to the ranks. -/
def adjacentPairs {α:Type*}[DecidableEq α](A:Finset α)(r:α→ℕ):Finset (α×α):=
  (A.product A).filter (fun p=> r p.1< r p.2∧∀c∈A,¬(r p.1< r c∧r c< r p.2))

end
end R604

-- Vocabulary from R604.ActualConflictSegments
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
/-- An actual maximal consecutive column string for an ordered
adjacent edge. The column list runs from 0 through L. -/
structure AdjacentSegment (α:Type*) where
  l:ℕ
  u:ℕ
  edge:α×α
deriving DecidableEq

def IsAdjacentSegment {α:Type*}[DecidableEq α]
    (L:ℕ)(A:ℕ→Finset α)(r:ℕ→α→ℕ)(S:AdjacentSegment α):Prop:=
  S.l≤ S.u∧S.u≤ L∧
  (∀j∈Finset.Icc S.l S.u,S.edge∈adjacentPairs (A j) (r j))∧
  (S.l>0→S.edge∉adjacentPairs (A (S.l-1)) (r (S.l-1)))∧
  (S.u< L→S.edge∉adjacentPairs (A (S.u+1)) (r (S.u+1)))

end
end R604

-- Vocabulary from R604.ActualConflictHalfAverage
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
def adjacentSegmentRoster {α:Type*}[DecidableEq α](L:ℕ)(U:Finset α)(A:ℕ→Finset α)(r:ℕ→α→ℕ):Finset (AdjacentSegment α):=
  (((Finset.range (L+1)).product (Finset.range (L+1))).product (U.product U)).image
    (fun p=> AdjacentSegment.mk p.1.1 p.1.2 p.2) |>.filter (IsAdjacentSegment L A r)

end
end R604

-- Vocabulary from R604.ActualConflictKeyRank
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
def markOrderKey {α κ:Type*}[Fintype α] (key:α→κ)(a:α):Lex (κ×Fin (Fintype.card α)):=
  toLex (key a,Fintype.equivFin α a)

def markRank {α κ:Type*}[Fintype α][DecidableEq α][LinearOrder κ]
    (key:α→κ)(a:α):ℕ:=((Finset.univ:Finset α).filter (fun b=> markOrderKey key b< markOrderKey key a)).card

end
end R604

-- Vocabulary from R604.ActualConflictMarkModel
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
abbrev MarkName (β:Type*) (B:ℕ):=Fin 2⊕(β×Fin B)

abbrev MarkSegmentName (β:Type*) (L B:ℕ):=Fin (L+1)×Fin (L+1)×(MarkName β B×MarkName β B)

def markSegmentDecode {β:Type*}{L B:ℕ}(c:MarkSegmentName β L B):AdjacentSegment (MarkName β B):=
  ⟨c.1.val,c.2.1.val,c.2.2⟩

/-- B possible indexed marks per physical column, with two permanent
sentinels. The key contains actual height and independent priority;
a fixed mark-label tie breaker is supplied by markOrderKey. -/
structure FiniteMarkFamily (Ω κ:Type*) (B:ℕ) where
  default:Ω
  sentinel:ℕ→Fin 2→κ
  existsAt:Ω→ℕ→Fin B→Prop
  key:Ω→ℕ→Fin B→κ

def markInput {β Ω:Type*}[DecidableEq β] (d:Ω)(H:Finset β)(x:H→Ω)(i:β):Ω:=
  if h:i∈H then x ⟨i,h⟩ else d

def FiniteMarkFamily.sampleKey {β Ω κ:Type*}[DecidableEq β]{B:ℕ}(D:FiniteMarkFamily Ω κ B)
    (H:Finset β)(x:H→Ω)(j:ℕ):MarkName β B→κ
  | .inl s=> D.sentinel j s
  | .inr (i,a)=> D.key (markInput D.default H x i) j a

def FiniteMarkFamily.samplePresent {β Ω κ:Type*}[Fintype β][DecidableEq β]{B:ℕ}(D:FiniteMarkFamily Ω κ B)
    (H:Finset β)(x:H→Ω)(j:ℕ):Finset (MarkName β B):=
  Finset.univ.filter (fun a=> match a with
    | .inl _=> True
    | .inr (i,a)=> i∈H∧D.existsAt (markInput D.default H x i) j a)

def FiniteMarkFamily.segmentFamily {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω):Finset (MarkSegmentName β L B):=
  Finset.univ.filter (fun c=> IsAdjacentSegment L (D.samplePresent H x) (fun j=> markRank (D.sampleKey H x j)) (markSegmentDecode c))

def FiniteMarkFamily.conflictSet {β Ω κ:Type*}[DecidableEq β][LinearOrder κ]{B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(H:Finset β)(x:H→Ω)(c:MarkSegmentName β L B):Set Ω:=
  {z|∃j∈Finset.Icc c.1.val c.2.1.val,∃m:Fin B,D.existsAt z j m∧
      D.sampleKey H x j c.2.2.1< D.key z j m∧D.key z j m< D.sampleKey H x j c.2.2.2}

end
end R604

-- Vocabulary from R604.ActualConflictMarkWitnessModel
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
/-- Exact finite roster of possible marks for a retained object set,
including both sentinels and all B internal indices per object. -/
def markRoster {β:Type*}[DecidableEq β](B:ℕ)(H:Finset β):Finset (MarkName β B):=
  (Finset.univ:Finset (Fin 2)).disjSum (H.product Finset.univ)

end
end R604

-- Vocabulary from R604.ActualConflictMarkMoment
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
universe u v w
def conflictSegmentCountBound (B P n:ℕ):ℕ:=
  (2+n*B)+3*(2+n*B)*P+4*(2+n*B)^2*P

end
end R604

-- Vocabulary from R604.ActualConflictClippedChanges
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
def clippedMarks {α:Type*}[DecidableEq α](A:Finset α)(r:α→ℕ)(F:Finset α)(a b:α):Finset α:=
  insert a (insert b ((A∩F).filter (fun c=> r a< r c∧r c< r b)))

end
end R604

-- Vocabulary from R604.ActualConflictFreshGeometry
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
def oldMarkLift {β:Type*}{r B:ℕ}:MarkName β B→MarkName (β⊕Fin r) B
  | .inl a=>.inl a
  | .inr (i,m)=>.inr (.inl i,m)

def freshMarkLift {β:Type*}{r B:ℕ}(p:Fin r×Fin B):MarkName (β⊕Fin r) B:=
  .inr (.inr p.1,p.2)

def fullMarkSample {Ω β:Type*}{r:ℕ}(x:β→Ω)(y:Fin r→Ω):β⊕Fin r→Ω:=Sum.elim x y

def allFreshMarks (β:Type*)[DecidableEq β](r B:ℕ):Finset (MarkName (β⊕Fin r) B):=
  (Finset.univ:Finset (Fin r×Fin B)).image freshMarkLift

end
end R604

-- Vocabulary from R604.ActualConflictFreshCount
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
def FiniteMarkFamily.newSegmentRoster {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{r B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(c:MarkSegmentName β L B):Finset (AdjacentSegment (MarkName (β⊕Fin r) B)):=
  let A:=fun j=> D.samplePresent (Finset.univ:Finset (β⊕Fin r)) (fun i=> fullMarkSample x y i.val) (c.1.val+j)
  let q:=fun j=> markRank (D.sampleKey (Finset.univ:Finset (β⊕Fin r)) (fun i=> fullMarkSample x y i.val) (c.1.val+j))
  adjacentSegmentRoster (c.2.1.val-c.1.val) Finset.univ
    (fun j=> clippedMarks (A j) (q j) (allFreshMarks β r B) (oldMarkLift c.2.2.1) (oldMarkLift c.2.2.2)) q

def FiniteMarkFamily.newSegmentCount {β Ω κ:Type*}[Fintype β][DecidableEq β][LinearOrder κ]{r B L:ℕ}
    (D:FiniteMarkFamily Ω κ B)(x:β→Ω)(y:Fin r→Ω)(c:MarkSegmentName β L B):ℕ:=
  (D.newSegmentRoster x y c).card

end
end R604

-- Vocabulary from R604.ActualConflictContinuousPriority
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
abbrev ConflictPriorityKey:=Lex (ℝ×ℝ)

def conflictUniformPriority:Measure ℝ:=volume.restrict (Icc 0 1)

/-- Primitive physical height function (actual ordered roots plus the
two sentinels) with an independent continuous priority coordinate. -/
structure BorelHeightMarkFamily (Ω:Type*)[MeasurableSpace Ω](B:ℕ) where
  default:Ω
  sentinel:ℕ→Fin 2→ℝ
  existsAt:Ω→ℕ→Fin B→Prop
  height:Ω→ℕ→Fin B→ℝ
  exists_measurable:∀j m,Measurable (fun z=> existsAt z j m)
  height_measurable:∀j m,Measurable (fun z=> height z j m)

def BorelHeightMarkFamily.priorityFamily {Ω:Type*}[MeasurableSpace Ω]{B:ℕ}
    (D:BorelHeightMarkFamily Ω B):FiniteMarkFamily (Ω×ℝ) ConflictPriorityKey B where
  default:=(D.default,0)
  sentinel j s:=toLex (D.sentinel j s, if s.val=0 then -1 else 2)
  existsAt z j m:=D.existsAt z.1 j m
  key z j m:=toLex (D.height z.1 j m,z.2)

end
end R604

-- Vocabulary from R604.ActualConflictPriorityBudget
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped ENNReal Classical
noncomputable section
/-- Original pairwise change in height order or equality, recorded
only when both marks persist. Priority and internal tie breakers do
not increase this count because they are fixed across columns. -/
def heightPairChanged {α:Type*}[DecidableEq α](A A':Finset α)(h q:α→ℝ)(p:α×α):Prop:=
  p.1∈A∩A'∧p.2∈A∩A'∧
  (¬(h p.1< h p.2↔q p.1< q p.2)∨¬(h p.1=h p.2↔q p.1=q p.2))

def BorelHeightMarkFamily.heightChangeBudget {β Ω:Type*}[Fintype β][DecidableEq β][MeasurableSpace Ω]
    {B:ℕ}(D:BorelHeightMarkFamily Ω B)(H:Finset β)(x:H→Ω×ℝ)(L P:ℕ):Prop:=
  let A:=D.priorityFamily.samplePresent H x
  let h:=fun j a=>(ofLex (D.priorityFamily.sampleKey H x j a)).1
  (∀a∈markRoster B H,((Finset.range L).filter (fun j=> a∈A j\A (j+1))).card≤ P)∧
  (∀a∈markRoster B H,((Finset.range L).filter (fun j=> a∈A (j+1)\A j)).card≤ P)∧
  (∀p∈(markRoster B H).product (markRoster B H),((Finset.range L).filter (fun j=> heightPairChanged (A j) (A (j+1)) (h j) (h (j+1)) p)).card≤ P)

end
end R604

-- Vocabulary from R604.ActualSAGraphPolynomial
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Topology
noncomputable section
/-- A graph with single-valued last coordinate: fixing all preceding
coordinates fixes the entire point. -/
def lastCoordinateGraph {n:ℕ}(S:Set (Ambient (n+1))):Prop:=
    ∀x∈S,∀y∈S,(∀i:Fin n,x i.castSucc=y i.castSucc)→x=y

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

-- Vocabulary from R604.ActualCADTupleCoordinates
@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def cadTuplePoint {n k:ℕ}(y:Ambient n)(v:Fin k→ℝ):Ambient (n+k):=
  concatAmbient y (WithLp.toLp 2 v)

end
end R604

-- Vocabulary from R604.ActualSamplingPreparedCell
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
/-- The literal prepared cell data in Section 7: a fixed real base y,
a single open interval over each label, actual normalized columns
and positive derivative chains, fixed depths on this prepared cell,
and joint polynomial Boolean descriptions. No operator estimate,
sample-dependent comparison family or dimension descent is assumed. -/
structure SamplingPreparedCell (m n s E:ℕ)(α:Type*) where
  b:Fin s→ℕ
  V:Fin s→Set (Ambient m)
  S:Fin s→Ambient m→Set ℝ
  X:Fin s→ℕ→Ambient m→ℝ→Ambient n
  A:Fin s→ℕ→SAExpr ((m+1)+n)
  hAS:∀i j,(A i j).size≤ E
  hAD:∀i j,(A i j).degree≤ E
  hA:∀i j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
    (A i j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V i∧t∈S i y∧v=X i j y t
  y:α→Ambient m
  hy:∀z i,y z∈V i
  a:α→ℝ
  c:α→ℝ
  t:α→ℝ
  D:∀z,Fin s→FiberChainData n (a z) (c z)
  hac:∀z,a z< c z
  ht:∀z,t z∈Ioo (a z) (c z)
  hb:∀z i,(D z i).b=b i
  hDom:∀z i,S i (y z)=Ioo (a z) (c z)
  hX:∀z i j,j≤(D z i).b→∀u∈Ioo (a z) (c z),X i j (y z) u=(D z i).X j u
  Aleft:SAExpr (m+1)
  Aright:SAExpr (m+1)
  hLeft:lastCoordinateGraph Aleft.denotation
  hRight:lastCoordinateGraph Aright.denotation
  hLS:Aleft.size≤ E
  hLD:Aleft.degree≤ E
  hRS:Aright.size≤ E
  hRD:Aright.degree≤ E
  hLa:∀z,Aleft.holds (concatAmbient (y z) (scalarPoint (a z)))
  hRc:∀z,Aright.holds (concatAmbient (y z) (scalarPoint (c z)))
  K:ℝ
  hK:1≤ K
  dw:α→Fin s→ℕ→ℝ→ℝ
  hwDer:∀z i j,j<(D z i).b→∀u∈Ioo (a z) (c z),HasDerivAt ((D z i).w j) (dw z i j u) u
  hRel:∀z i j,j<(D z i).b→∀u∈Ioo (a z) (c z),|dw z i j u/(D z i).w j u|≤ K/markerDistance (a z) (c z) u

def SamplingPreparedCell.original {m n s E:ℕ}{α:Type*}(P:SamplingPreparedCell m n s E α)
    (z:α)(i:Fin s):Ambient n:=chainExtended (P.D z i) 0 (P.t z)

end
end R604

-- Vocabulary from R604.ActualSamplingPreparedGeometry
@[expose] public section
namespace R604
open Set Polynomial MeasureTheory
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
abbrev SamplingGroupLabel (m n s:ℕ):=Fin (s*n)→SAExpr (m+n)

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set Polynomial MeasureTheory Filter
open scoped Classical ENNReal
theorem paper_proposition_7_1_polynomial {m n s:ℕ}(b:Fin s→ℕ)(Q:ℕ[X]):
    ∃M:ℕ,∃C:ℝ≥0∞,∃C0:ℝ,∃pB pCount pComp:ℕ[X],C≠⊤∧1≤ C0∧(∀E,1≤ pB.eval E)∧∀{E r:ℕ}{α:Type*}[Finite α]
      (P:SamplingPreparedCell m (n+1) s E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (f:AmbientL2 (n+1))(hf:f≠0),
      letI:=Fintype.ofFinite α
      ∃A:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z u,(actualBoundedMultiplier (actualSmoothGroupSymbol (P.original z) u) f:Ambient (n+1)→ℂ)=ᵐ[volume] A z u)∧
      (∀ᵐx:Ambient (n+1)∂volume,∀z,Continuous (fun u=> A z u x))∧
      ∃F:(Fin r→Ambient (n+1))→ActualComparisonFamily (n+1) s (s*(n+1)) 1 α P.original,
      ∃g:(Fin r→Ambient (n+1))→α→SamplingGroupLabel m (n+1) s,
        (∀R,(F R).B=C0*(pB.eval E:ℕ))∧
        (∀R z,(F R).bad z=actualFiberMarkBad (P.D z) (P.t z) (actualSampleRadius (P.D z) (P.t z) R))∧
        (∀ᵐR∂Measure.pi (fun _=> actualSpectralProbability f),
          (Finset.univ.image (g R)).card≤ pCount.eval E*(r+1)∧
          ∀B∈Finset.univ.image (g R),∃S:Set (Ambient m),∃W:Ambient m→Fin (s*(n+1))→Ambient (n+1),
            GroupCarrier (pComp.eval E) m S W∧
            (↑((comparisonGroup (g R) Finset.univ B).image P.y):Set (Ambient m))⊆S∧
            groupMaximal (comparisonGroup (g R) Finset.univ B) (F R).w=
              groupMaximal ((comparisonGroup (g R) Finset.univ B).image P.y) W)∧
        (∫⁻x,(⨆z:α,⨆u:Fin s→ℝ,⨆(_:∀i,0< u i),ENNReal.ofReal ‖A z u x‖)^2∂volume)/ENNReal.ofReal ‖f‖^2≤
          C*((E+1:ℕ):ℝ≥0∞)^M*(
          (∫⁻ R:Fin r→Ambient (n+1),∑a∈Finset.univ.image (g R),
            (strongOperatorNorm 2 (groupMaximal (comparisonGroup (g R) Finset.univ a) (F R).w))^2
            ∂Measure.pi (fun _=> actualSpectralProbability f))+
          (Fintype.card α:ℝ≥0∞)*((r+1:ℕ):ℝ≥0∞)⁻¹):= by sorry
end

section
open Set MeasureTheory Filter
open scoped ENNReal Classical
theorem actual_lemma_8_1_complete (b:ℝ)(hb:0< b):
    ∃C:ℝ≥0∞,C≠⊤∧∀{Ω:Type u}[MeasurableSpace Ω]{r B L:ℕ}
      (D:BorelHeightMarkFamily Ω B)(μ:Measure Ω)[IsProbabilityMeasure μ]
      (hr:0< r)
      (hOld:∀H:Finset (Fin r),∀x:H→Ω×ℝ,D.heightChangeBudget H x L B)
      (hFull:∀x:Fin r→Ω×ℝ,∀y:Fin r→Ω×ℝ,
        D.heightChangeBudget (Finset.univ:Finset (Fin r⊕Fin r)) (fun i=> fullMarkSample x y i.val) L B),
      let D':=D.priorityFamily
      let ρ:=μ.prod conflictUniformPriority
      let ν:=Measure.pi (fun _:Fin r=>ρ)
      let p:=fun (x:Fin r→Ω×ℝ) (c:MarkSegmentName (Fin r) L B)=>ρ (D'.conflictSet (Finset.univ:Finset (Fin r)) (fun i=> x i.val) c)
      (∀x:Fin r→Ω×ℝ,
        (D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=> x i.val)).card≤
          conflictSegmentCountBound B B r)∧
      (∫⁻x:Fin r→Ω×ℝ,∑c∈D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=> x i.val),
        p x c^b∂ν)≤(conflictSegmentCountBound B B 1:ℝ≥0∞)*C*(r:ℝ≥0∞)^(2-b)∧
      (∫⁻z:(Fin r→Ω×ℝ)×(Fin r→Ω×ℝ),∑c∈D'.segmentFamily (L:=L) (Finset.univ:Finset (Fin r)) (fun i=> z.1 i.val),
        (D'.newSegmentCount z.1 z.2 c:ℝ≥0∞)*p z.1 c^b ∂ν.prod ν)≤
        (conflictSegmentCountBound B (3*B) 1:ℝ≥0∞)*(conflictSegmentCountBound B B 1:ℝ≥0∞)*C*(r:ℝ≥0∞)^(2-b):= by sorry
end

section
open Set MeasureTheory Filter
open scoped ENNReal Classical
theorem actual_lemma_8_1_count_polynomial (B r:ℕ):
    conflictSegmentCountBound B B r≤ conflictSegmentCountBound B B 1*(1+r)^2:= by sorry
end

end
end R604
