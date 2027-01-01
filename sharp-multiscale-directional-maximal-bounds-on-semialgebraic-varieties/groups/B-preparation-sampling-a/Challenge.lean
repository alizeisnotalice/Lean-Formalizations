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

-- Vocabulary from R604.ActualAlternativeKernelTerms
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap
noncomputable section
def alternativeExtraProduct {n d K:ℕ} (J:Fin d→Fin K) (B:ℝ)
    (w:Fin d→Ambient n) (c:Fin d→ℝ) (σ:Fin K) (ξ:Ambient n):ℂ:=
  ∏j∈Finset.univ.filter (fun j:Fin d=> J j=σ),smoothExtraCutoff (B⁻¹*(c j*⟪ξ,w j⟫_ℝ))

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

-- Vocabulary from R604.ActualMarkerWeightComparison
@[expose] public section
namespace R604
open Set MeasureTheory Metric
noncomputable section
def markerDistance (l r t:ℝ):ℝ:=min (t-l) (r-t)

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

-- Vocabulary from R604.ActualLemma22ExactLengths
@[expose] public section
namespace R604
open Set MeasureTheory Metric Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform SchwartzMap Topology
noncomputable section
abbrev substitutionIndex {s K:ℕ}(L:Fin K→Fin s→ℕ):=Σσ:Fin K,Σi:Fin s,Fin (L σ i)

def exactSubstitutionCount {s K:ℕ}(L:Fin K→Fin s→ℕ):ℕ:=Fintype.card (substitutionIndex L)

def exactSubstitutionEquiv {s K:ℕ}(L:Fin K→Fin s→ℕ):
    Fin (exactSubstitutionCount L)≃substitutionIndex L:=
  (Fintype.equivFin (substitutionIndex L)).symm

def exactSubstitutionJ {s K:ℕ}(L:Fin K→Fin s→ℕ)(j:Fin (exactSubstitutionCount L)):Fin K:=
  (exactSubstitutionEquiv L j).1

def exactSubstitutionW {n s K:ℕ}(L:Fin K→Fin s→ℕ)
    (W:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient n)(j:Fin (exactSubstitutionCount L)):Ambient n:=
  let a:=exactSubstitutionEquiv L j
  W a.1 a.2.1 a.2.2

def exactSubstitutionC {s K:ℕ}(L:Fin K→Fin s→ℕ)
    (c:(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)(r:Fin s→ℝ)
    (j:Fin (exactSubstitutionCount L)):ℝ:=
  let a:=exactSubstitutionEquiv L j
  r a.2.1*c a.1 a.2.1 a.2.2

end
end R604

-- Vocabulary from R604.ActualLemma51Scalar
@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section
def scalarLogderConstant (D:ℕ):ℝ:=20*((D^2:ℝ)+1)^4

def ScalarLogderPrepared (g:ℝ→ℝ)(J:Set ℝ)(d:ℝ→ℝ)(D:ℕ):Prop:=
  (∀t∈J,AnalyticAt ℝ g t)∧
    ((∀t∈J,g t=0)∨
      ((∀t∈J,g t≠0)∧∀t∈J,|deriv g t/g t|≤ scalarLogderConstant D/d t))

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

def cadExistBlockBudgetPoly (n:ℕ):ℕ→ℕ[X]
  | 0=> X
  | m+1=>(cadExistBlockBudgetPoly n m).comp (cadQEBudgetPoly (n+m))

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

-- Vocabulary from R604.ActualFiberDerivativeOpenDomain
@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000
def parameterizedScalarGraphOn {n:ℕ}(V:Set (Ambient n))(S:Ambient n→Set ℝ)(g:Ambient n→ℝ→ℝ):Set (Ambient (n+2)):=
  {z|∃y∈V,∃t∈S y,z=cadTuplePoint y ![t,g y t]}

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set MeasureTheory Filter
open scoped ENNReal InnerProductSpace
theorem paper_lemma_2_2_exact_lengths (n s K:ℕ)(L:Fin K→Fin s→ℕ):
    ∃N:ℕ,∃C:ℝ,0< C∧∀{ι:Type*}(E:Finset ι)
      (V:ι→Fin s→Ambient (n+1))
      (W:ι→(σ:Fin K)→(i:Fin s)→Fin (L σ i)→Ambient (n+1))
      (c:ι→(σ:Fin K)→(i:Fin s)→Fin (L σ i)→ℝ)
      (B:ℝ)(hB:1≤ B)
      (hExp:∀z∈E,∀σ i,V z i=∑a:Fin (L σ i),c z σ i a • W z σ i a),
      ∃M:ι→(Fin s→ℝ)→BoundedFrequencySymbol (n+1),
      (∀z∈E,∀r ξ,(M z r).value ξ=
        (∏i:Fin s,smoothMainCutoff (r i*⟪ξ,V z i⟫_ℝ)) *
        (1-∏σ:Fin K,(1-alternativeExtraProduct (exactSubstitutionJ L) B (exactSubstitutionW L (W z)) (exactSubstitutionC L (c z) r) σ ξ)))∧
      (∀z∈E,∀ξ:Ambient (n+1),
        (∃σ:Fin K,∀i a,|c z σ i a*⟪ξ,W z σ i a⟫_ℝ|≤ B* |⟪ξ,V z i⟫_ℝ|)→
        ∀r:Fin s→ℝ,(M z r).value ξ=
          (actualSmoothGroupSymbol (V z) r).value ξ)∧
      ∀f:AmbientL2 (n+1),∃R:({z // z∈E})→(Fin s→ℝ)→Ambient (n+1)→ℂ,
        (∀(z:{z // z∈E}) r,(actualBoundedMultiplier (M z r) f:
          Ambient (n+1)→ℂ)=ᵐ[volume] R z r)∧
        ∀ᵐx:Ambient (n+1)∂volume,
          (⨆z:({z // z∈E}),⨆r:Fin s→ℝ,⨆(_ : ∀i,0< r i),ENNReal.ofReal ‖R z r x‖)≤
            ENNReal.ofReal (C*B^N)*groupMaximal E (fun z=> exactSubstitutionW L (W z)) f x:= by sorry
end

section
open Set Filter Polynomial
open scoped Classical Topology
theorem actual_general_mixed_branch_count {n D a L:ℕ}{Y:Set (Ambient n)}
    (hY:SemialgebraicComplexity D Y)(hDim:realDimensionLE Y a)
    (Q:MvPolynomial (Fin n) ℝ)(hL:Q.totalDegree≤ L)(hL1:1≤ L):
    Finite (actualTopologicalComponents {x∈Y|saEval Q x≠0})∧
    Nat.card (actualTopologicalComponents {x∈Y|saEval Q x≠0})≤(actualBranchCoefficientPoly n).eval D*L^a:= by sorry
end

section
open Set Polynomial
open scoped Classical
theorem paper_lemma_5_1_uniform_full (n:ℕ):
    ∃pFormula pCount:ℕ[X],∀{D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ},
      SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)→
    ∃B:SAExpr (n+1),B.size≤ pFormula.eval D∧B.degree≤ pFormula.eval D∧
      ∃T:Ambient n→Finset ℝ,
        (∀y:Ambient n,(T y).card≤ pCount.eval D∧0∈T y∧
          ∀t:ℝ,B.holds (concatAmbient y (scalarPoint t))↔t∈T y)∧
        ∀y∈V,
          (∀a c:ℝ,a< c→Ioo a c⊆S y→(∀t∈Ioo a c,t∉T y)→ScalarLogderPrepared (g y) (Ioo a c) (markerDistance a c) (D+1))∧
          (∀a:ℝ,Ioi a⊆S y→(∀t∈Ioi a,t∉T y)→ScalarLogderPrepared (g y) (Ioi a) (fun t=> t-a) (D+1))∧
          (∀c:ℝ,Iio c⊆S y→(∀t∈Iio c,t∉T y)→ScalarLogderPrepared (g y) (Iio c) (fun t=> c-t) (D+1)):= by sorry
end

section
open Set Polynomial
open scoped Classical
theorem paper_lemma_5_2_uniform_full (n:ℕ):
    ∃pFormula pCount pConst:ℕ[X],∀{D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ},
      SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)→
    ∃B:SAExpr (n+5),B.size≤ pFormula.eval D∧B.degree≤ pFormula.eval D∧
      ∃C:Ambient n→ℝ→ℝ→ℝ→ℝ→Finset ℝ,
        (∀y∈V,∀a c l r,(C y a c l r).card≤ pCount.eval D∧
          ∀q:ℝ,B.holds (cadTuplePoint y ![a,c,l,r,q])↔q∈C y a c l r)∧
        ∀y∈V,∀a c l r,a< c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→
          (∀t∈Ioo a c,DifferentiableAt ℝ (g y) t)→
          ∀t∈Ioo a c,∃q∈C y a c l r,|g y t-q| ≤ ((pConst.eval D:ℕ):ℝ)*markerDistance l r t * |deriv (g y) t|:= by sorry
end

end
end R604
