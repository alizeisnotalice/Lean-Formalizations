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

def WallPreparedGraphData.graphPoint {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (y:Ambient m)(t:ℝ):Ambient a:=P.J (concatAmbient y (scalarPoint t))

end
end R604

-- Vocabulary from R604.ActualWallPreparedGeometry
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
def WallPreparedGraphData.offWallLabels {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a n s q D)(Q:MvPolynomial (Fin a) ℝ):Type:=
  {z:Ambient m×ℝ|z.1∈P.Y∧z.2∈Ioo (P.l z.1) (P.r z.1)∧saEval Q (P.graphPoint z.1 z.2)≠0}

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

def WallPreparedGraphData.offWallFinset {m a n s q D:ℕ}(P:WallPreparedGraphData m a n s q D)
    (Q:MvPolynomial (Fin a) ℝ)(E:Finset P.labels):Finset (P.offWallLabels Q):=
  E.preimage (P.offWallEmbed Q) (P.offWallEmbed Q).injective.injOn

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set MvPolynomial Polynomial MeasureTheory Filter
open scoped Classical ENNReal Topology
theorem actual_remark_9_2_wall_contained {m a n s q D:ℕ}
    (P:WallPreparedGraphData m a (n+1) s q D)(Q:MvPolynomial (Fin a) ℝ)
    (hQ:∀z∈P.S,saEval Q z=0)(E:Finset P.labels):
    E.filter (P.onWall Q)=E∧P.offWallFinset Q E=∅:= by sorry
end

section
open Set MeasureTheory Filter
open scoped Classical ENNReal
theorem paper_remark_9_2_same_radii_mono {α:Type*}{n s:ℕ}
    {E F:Finset α}(hEF:E⊆F)(v:α→Fin s→Ambient (n+1))
    (U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    ∃R:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z r,(actualBoundedMultiplier (actualSmoothGroupSymbol (v z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
      (∀z,∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=> R z r x))∧
      allowedRadiusMax E U R≤ allowedRadiusMax F U R:= by sorry
end

section
open Set MeasureTheory Filter
open scoped Classical ENNReal
theorem paper_remark_9_2_square_sum {α β:Type*}{n s:ℕ}
    (I:Finset β)(E:Finset α)(F:β→Finset α)(hCover:∀z∈E,∃i∈I,z∈F i)
    (v:α→Fin s→Ambient (n+1))(U:α→Set (Fin s→ℝ))(f:AmbientL2 (n+1)):
    ∃R:α→(Fin s→ℝ)→Ambient (n+1)→ℂ,
      (∀z r,(actualBoundedMultiplier (actualSmoothGroupSymbol (v z) r) f:Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
      (∀z,∀ᵐx:Ambient (n+1)∂volume,Continuous (fun r=> R z r x))∧
      ennL2Size volume (allowedRadiusMax E U R)≤
      (∑i∈I,(ennL2Size volume (allowedRadiusMax (F i) U R))^2)^(1/2:ℝ)∧
      (∑i∈I,(ennL2Size volume (allowedRadiusMax (F i) U R))^2)^(1/2:ℝ)≤
      (I.card:ℝ≥0∞)^(1/2:ℝ)*(⨆i∈I,ennL2Size volume (allowedRadiusMax (F i) U R)):= by sorry
end

end
end R604
