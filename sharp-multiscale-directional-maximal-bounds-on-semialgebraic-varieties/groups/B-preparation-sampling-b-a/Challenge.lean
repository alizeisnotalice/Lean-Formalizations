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

-- Vocabulary from R604.ActualSASubstitution
@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section
def saPolynomialSubst {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ):MvPolynomial (Fin n) ℝ→+*MvPolynomial (Fin m) ℝ:=
  MvPolynomial.eval₂Hom MvPolynomial.C F

def SAExpr.subst {n m:ℕ}(F:Fin n→MvPolynomial (Fin m) ℝ):SAExpr n→SAExpr m
  | .truth=>.truth
  | .falsity=>.falsity
  | .eqZero p=>.eqZero (saPolynomialSubst F p)
  | .gtZero p=>.gtZero (saPolynomialSubst F p)
  | .conj a b=>.conj (a.subst F) (b.subst F)
  | .disj a b=>.disj (a.subst F) (b.subst F)
  | .neg a=>.neg (a.subst F)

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

-- Vocabulary from R604.ActualParameterizedCutBranches
@[expose] public section
namespace R604
open Polynomial Set
noncomputable section
def SAExpr.andList {n:ℕ}(F:List (SAExpr n)):SAExpr n:=
  match F with | []=>.truth | a::as=>.conj a (SAExpr.andList as)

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

-- Vocabulary from R604.ActualUniformLogPolynomialBudgets
@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def cadDerivativeBudgetPoly (n:ℕ):ℕ[X]:=
  let b0:ℕ[X]:=X+12
  let b1:ℕ[X]:=(cadQEBudgetPoly (n+6)).comp (b0+1)+1
  let b2:ℕ[X]:=(cadQEBudgetPoly (n+5)).comp (b1+1)+1
  let b3:ℕ[X]:=(cadQEBudgetPoly (n+4)).comp (b2+2)
  let b4:ℕ[X]:=(cadQEBudgetPoly (n+3)).comp (b3+4)+1
  b4+X+1

def cadUniformLogQueryBudgetPoly (n:ℕ):ℕ[X]:=(cadQEBudgetPoly (n+1)).comp (X+(6*X+10)+1)

def cadUniformLogDiffBudgetPoly (n:ℕ):ℕ[X]:=(cadQEBudgetPoly (n+1)).comp ((cadQEBudgetPoly (n+2)).comp (cadDerivativeBudgetPoly n))

def cadUniformBooleanCutBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadQEBudgetPoly (n+1)).comp (2*(X+1)+6)
  1+X*(B+1)+B

def cadParameterizedCoefficientCutBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadQEBudgetPoly (n+1)).comp (2*(X+1)+6)
  1+(X+1)*(B+1)+B

def cadUniformLogRowCardBudgetPoly (n:ℕ):ℕ[X]:=(2*X+1)*(2*X)+5*(cadUniformLogQueryBudgetPoly n)^2

def cadUniformLogRowFormulaBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadUniformBooleanCutBudgetPoly n).comp (cadUniformLogQueryBudgetPoly n)
  (cadParameterizedCoefficientCutBudgetPoly n).comp (2*X)+5*(B+1)+2+B

def cadUniformLogFormulaBudgetPoly (n:ℕ):ℕ[X]:=
  6+(cadUniformBooleanCutBudgetPoly n).comp (cadUniformLogDiffBudgetPoly n)+
  (cadUniformBooleanCutBudgetPoly n).comp (cadUniformLogQueryBudgetPoly n)+X*(X+1)*(cadUniformLogRowFormulaBudgetPoly n+1)+cadUniformLogRowFormulaBudgetPoly n

end
end R604

-- Vocabulary from R604.ActualUniformTranslationBudgets
@[expose] public section
namespace R604
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def cadAffineInverseGraphBudgetPoly (n:ℕ):ℕ[X]:=X+(cadQEBudgetPoly (n+5)).comp (X+8)+6

def cadMonotoneTranslationComplexityPoly (n:ℕ):ℕ[X]:=
  let E:=cadAffineInverseGraphBudgetPoly n
  let M:=(cadQEBudgetPoly (n+4)).comp E
  2*(cadUniformLogFormulaBudgetPoly (n+3)).comp E+(cadUniformBooleanCutBudgetPoly (n+3)).comp M+4

def cadDerivativeSignQueryBudgetPoly (n:ℕ):ℕ[X]:=(cadQEBudgetPoly (n+1)).comp ((cadQEBudgetPoly (n+2)).comp (cadDerivativeBudgetPoly n+2))

def cadDerivativeSignCutComplexityPoly (n:ℕ):ℕ[X]:=2*(cadUniformBooleanCutBudgetPoly n).comp (cadDerivativeSignQueryBudgetPoly n)+1

def cadTranslationWitnessBudgetPoly (n:ℕ):ℕ[X]:=
  (cadQEBudgetPoly (n+5)).comp ((cadQEBudgetPoly (n+6)).comp (2*X+cadMonotoneTranslationComplexityPoly n+2*cadDerivativeSignCutComplexityPoly n+12))

def cadTranslationConstantPoly (n:ℕ):ℕ[X]:=20*((cadAffineInverseGraphBudgetPoly n+1)^2+1)^4

end
end R604

-- Vocabulary from R604.ActualQuantitativeFiniteFiberGraphs
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def cadFiniteFiberGraphBudgetPoly (n:ℕ):ℕ[X]:=
  let B:ℕ[X]:=(cadBudgetPoly n).comp cadProjectionBudgetPoly
  1+B*X*(X+1)*X+B+2+X*(X+1)*(2*X+2)+(2*X+1)

end
end R604

-- Vocabulary from R604.ActualQuantitativeFiniteVectorGraphs
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
def cadVectorFiberGraph {n m:ℕ}(A:SAExpr (n+m)):Prop:=
  ∀y:Ambient n,∀u v:Ambient m,A.holds (concatAmbient y u)→A.holds (concatAmbient y v)→u=v

def cadVectorGraphBudgetPoly (n:ℕ):ℕ→ℕ[X]
  | 0=> X+1
  | m+1=>
    let P:=(cadVectorGraphBudgetPoly n m).comp (cadQEBudgetPoly (n+m))
    let Q:=cadFiniteFiberGraphBudgetPoly (n+m)
    P*Q+P+Q+1

end
end R604

-- Vocabulary from R604.ActualUniversalAffineColumnGraph
@[expose] public section
namespace R604
open Set MvPolynomial Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
abbrev AffineColumnParameters (m n:ℕ):= (m+n)+1

end
end R604

-- Vocabulary from R604.ActualUniversalAffineQE
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def affineParamY {m n:ℕ}(P:Ambient (AffineColumnParameters m n)):Ambient m:=
  WithLp.toLp 2 (fun i=> P (Fin.castAdd 1 (Fin.castAdd n i)))

def cadUniversalAffineBudgetPoly (m n:ℕ):ℕ[X]:=
  (cadExistBlockBudgetPoly (AffineColumnParameters m n+2) n).comp (X+2)

end
end R604

-- Vocabulary from R604.ActualFixedFormulaAssembly
@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def SAExpr.fixedAll {n:ℕ}{ι:Type*}[Fintype ι](F:ι→SAExpr n):SAExpr n:=
  SAExpr.andList (Finset.univ.toList.map F)

def namedCoordinate {m:ℕ}{ι:Type*}[Fintype ι](i:ι):MvPolynomial (Fin (m+Fintype.card ι)) ℝ:=
  MvPolynomial.X (Fin.natAdd m ((Fintype.equivFin ι) i))

def namedPoint {ι:Type*}[Fintype ι](v:ι→ℝ):Ambient (Fintype.card ι):=
  WithLp.toLp 2 (fun k=> v ((Fintype.equivFin ι).symm k))

end
end R604

-- Vocabulary from R604.ActualLinearRepresentationFormula
@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
def cadLinearRepresentationFormula {M n p:ℕ}
    (X:Fin n→MvPolynomial (Fin M) ℝ)(U:Fin p→Fin n→MvPolynomial (Fin M) ℝ)
    (a:Fin p→MvPolynomial (Fin M) ℝ):SAExpr M:=
  SAExpr.fixedAll (fun i=>.eqZero (X i-∑j:Fin p,a j*U j i))

end
end R604

-- Vocabulary from R604.ActualFarUniformTranslation
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000
def cadFarUniformWitnessPoly (m n:ℕ):ℕ[X]:=
  (cadTranslationWitnessBudgetPoly (AffineColumnParameters m n)).comp (cadUniversalAffineBudgetPoly m n)

def cadFarUniformConstantPoly (m n:ℕ):ℕ[X]:=
  (cadTranslationConstantPoly (AffineColumnParameters m n)).comp (cadUniversalAffineBudgetPoly m n)

end
end R604

-- Vocabulary from R604.ActualColumnGraphSubstitution
@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def cadColumnSubst {M m n:ℕ}(Y:Fin m→MvPolynomial (Fin M) ℝ)
    (t:MvPolynomial (Fin M) ℝ)(V:Fin n→MvPolynomial (Fin M) ℝ):
    Fin ((m+1)+n)→MvPolynomial (Fin M) ℝ:=
  Fin.addCases (Fin.lastCases t Y) V

end
end R604

-- Vocabulary from R604.ActualFarStepFormula
@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
def cadVectorEqualFormula {M n:ℕ}(P Q:Fin n→MvPolynomial (Fin M) ℝ):SAExpr M:=
  SAExpr.fixedAll (fun i=>.eqZero (P i-Q i))

end
end R604

-- Vocabulary from R604.ActualFarWitnessSlots
@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
abbrev FarBasisSlots (n b:ℕ):=Σ k:Fin (b+1),Fin (k.val+1)×Fin n

abbrev FarDualSlots (n b:ℕ):=Σ k:Fin b,Fin (k.val+1)×Fin n

abbrev FarAlphaSlots (b:ℕ):=Σ k:Fin b,Fin (k.val+1)×Fin (k.val+1)

abbrev FarChoiceSlots (b:ℕ):=Σ k:Fin b,Fin (k.val+1)

abbrev FarWitnessSlots (n b:ℕ):=
  (Fin (b+1)×Fin n) ⊕ (FarBasisSlots n b ⊕ (FarDualSlots n b ⊕ (FarAlphaSlots b ⊕ FarChoiceSlots b)))

def farMidSlot {n b:ℕ}(k:Fin (b+1))(i:Fin n):FarWitnessSlots n b:=.inl (k,i)

def farBasisSlot {n b:ℕ}(k:Fin (b+1))(j:Fin (k.val+1))(i:Fin n):FarWitnessSlots n b:=.inr (.inl ⟨k,j,i⟩)

def farMidRead {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin (b+1)):Ambient n:=
  WithLp.toLp 2 (fun i=> w (farMidSlot k i))

def farBasisRead {n b:ℕ}(w:FarWitnessSlots n b→ℝ)(k:Fin (b+1))(j:Fin (k.val+1)):Ambient n:=
  WithLp.toLp 2 (fun i=> w (farBasisSlot k j i))

end
end R604

-- Vocabulary from R604.ActualFarWitnessFormula
@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000
abbrev FarWitnessDim (m n b:ℕ):=(m+2)+Fintype.card (FarWitnessSlots n b)

end
end R604

-- Vocabulary from R604.ActualFarWitnessBudget
@[expose] public section
namespace R604
open Set Polynomial MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def cadFarWitnessBudgetPoly (n b:ℕ):ℕ[X]:=
  10+Polynomial.C (b+1)*(Polynomial.X+1)+Polynomial.C (2*n+2)+
    Polynomial.C (b+1)*(Polynomial.C (10+(b+1)*(10+6*n+6*b))+Polynomial.C (2*(b+1))*Polynomial.X+1)+Polynomial.X

end
end R604

-- Vocabulary from R604.ActualFarMarkerJoint
@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 3000000
def cadFarMarkerJointBudgetPoly (m n b:ℕ):ℕ[X]:=
  (cadVectorGraphBudgetPoly (m+2) (Fintype.card (FarWitnessSlots n b))).comp
    ((cadFarWitnessBudgetPoly n b).comp (X+cadFarUniformWitnessPoly m n))

end
end R604

-- Vocabulary from R604.ActualNearMarkerFormula
@[expose] public section
namespace R604
open Set Filter Polynomial MvPolynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000
abbrev MarkerLinearSlots (n p:ℕ):=Fin n ⊕ ((Fin p×Fin n) ⊕ Fin p)

def markerReadX {n p:ℕ}(w:MarkerLinearSlots n p→ℝ):Ambient n:=
  WithLp.toLp 2 (fun i=> w (.inl i))

def markerReadU {n p:ℕ}(w:MarkerLinearSlots n p→ℝ)(j:Fin p):Ambient n:=
  WithLp.toLp 2 (fun i=> w (.inr (.inl (j,i))))

def markerReadA {n p:ℕ}(w:MarkerLinearSlots n p→ℝ)(j:Fin p):ℝ:=w (.inr (.inr j))

abbrev MarkerLinearDim (m n p:ℕ):=(m+2)+Fintype.card (MarkerLinearSlots n p)

def cadNearMarkerBudgetPoly (n p:ℕ):ℕ[X]:=
  Polynomial.C (6+3*n)+Polynomial.C (p+1)*(Polynomial.X+1)

end
end R604

-- Vocabulary from R604.ActualFarCoefficientFormula
@[expose] public section
namespace R604
open Set Filter Polynomial MvPolynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2000000
abbrev FarCoefficientSlots (n b:ℕ):=FarWitnessSlots n b ⊕ MarkerLinearSlots n (b+1)

abbrev FarCoefficientDim (m n b:ℕ):=(m+3)+Fintype.card (FarCoefficientSlots n b)

def farCoeffOld {n b:ℕ}(w:FarCoefficientSlots n b→ℝ):FarWitnessSlots n b→ℝ:=fun i=> w (.inl i)

def farCoeffLinear {n b:ℕ}(w:FarCoefficientSlots n b→ℝ):MarkerLinearSlots n (b+1)→ℝ:=fun i=> w (.inr i)

def farCoeffBaseY {m n b:ℕ}(i:Fin m):MvPolynomial (Fin (FarCoefficientDim m n b)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.castAdd 3 i))

def farCoeffBaseT {m n b:ℕ}:MvPolynomial (Fin (FarCoefficientDim m n b)) ℝ:=
  MvPolynomial.X (Fin.castAdd _ (Fin.natAdd m (2:Fin 3)))

def farCoeffNamedX {m n b:ℕ}(i:Fin n):MvPolynomial (Fin (FarCoefficientDim m n b)) ℝ:=
  namedCoordinate (.inr (.inl i):FarCoefficientSlots n b)

def farCoeffNamedU {m n b:ℕ}(j:Fin (b+1))(i:Fin n):MvPolynomial (Fin (FarCoefficientDim m n b)) ℝ:=
  namedCoordinate (.inr (.inr (.inl (j,i))):FarCoefficientSlots n b)

def farCoeffNamedA {m n b:ℕ}(j:Fin (b+1)):MvPolynomial (Fin (FarCoefficientDim m n b)) ℝ:=
  namedCoordinate (.inr (.inr (.inr j)):FarCoefficientSlots n b)

def farCoeffNamedOldU {m n b:ℕ}(j:Fin (b+1))(i:Fin n):MvPolynomial (Fin (FarCoefficientDim m n b)) ℝ:=
  namedCoordinate (.inl (farBasisSlot (Fin.last b) j i):FarCoefficientSlots n b)

def cadFarCoeffOldSubst (m n b:ℕ):Fin (FarWitnessDim m n b)→MvPolynomial (Fin (FarCoefficientDim m n b)) ℝ:=
  Fin.addCases
    (fun i=> MvPolynomial.X (Fin.castAdd _ i.castSucc))
    (fun i=> namedCoordinate (.inl ((Fintype.equivFin (FarWitnessSlots n b)).symm i):FarCoefficientSlots n b))

def cadFarCoefficientFormula {m n b:ℕ}(G:SAExpr (FarWitnessDim m n b))(A0:SAExpr ((m+1)+n)):SAExpr (FarCoefficientDim m n b):=
  .conj (G.subst (cadFarCoeffOldSubst m n b))
    (.conj (A0.subst (cadColumnSubst farCoeffBaseY farCoeffBaseT farCoeffNamedX))
      (.conj (SAExpr.fixedAll (fun j:Fin (b+1)=> cadVectorEqualFormula (farCoeffNamedU j) (farCoeffNamedOldU j)))
        (cadLinearRepresentationFormula farCoeffNamedX farCoeffNamedU farCoeffNamedA)))

end
end R604

-- Vocabulary from R604.ActualFarCoefficientJoint
@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Classical InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1500000
def cadFarCoefficientBudgetPoly (m n b:ℕ):ℕ[X]:=
  cadFarMarkerJointBudgetPoly m n b+X+Polynomial.C (10+3*n+(b+1)*(3+2*n))

end
end R604

-- Vocabulary from R604.ActualLemma61Uniform
@[expose] public section
namespace R604
open Set Polynomial
open scoped Classical InnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
def cadMarkerFullBudgetPoly (m n b:ℕ):ℕ[X]:=
  1+cadNearMarkerBudgetPoly n (b+1)+cadFarMarkerJointBudgetPoly m n b+cadFarCoefficientBudgetPoly m n b

def markerMonotone {n:ℕ}{a c:ℝ}(D:FiberChainData n a c)(t e:ℝ)(ξ:Ambient n):Prop:=
  MonotoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))∨
  AntitoneOn (fun s=>|⟪ξ,chainExtended D 0 s⟫_ℝ|) (Ioo (t-|e-t|) (t+|e-t|))

def markerFullConstant {m n b E:ℕ}(C K:ℝ):ℝ:=
  (1+((b:ℝ)+1)*(((cadFarUniformConstantPoly m n).eval E:ℕ):ℝ))^b*(20*K)^b*C

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set Polynomial
open scoped Classical
theorem paper_lemma_5_2_single_valued_choices (n:ℕ):
    ∃pGraph pConst:ℕ[X],∀{D:ℕ}{V:Set (Ambient n)}{S:Ambient n→Set ℝ}{g:Ambient n→ℝ→ℝ},
      SemialgebraicComplexity D (parameterizedScalarGraphOn V S g)→
    ∃L:Finset (SAExpr (n+5)),L.card≤ pGraph.eval D∧
      (∀B∈L,lastCoordinateGraph B.denotation∧B.size≤ pGraph.eval D∧B.degree≤ pGraph.eval D)∧
      ∀y∈V,∀a c l r,a< c→Ioo a c⊆S y→Ioo a c⊆Ioo l r→(∀t∈Ioo a c,DifferentiableAt ℝ (g y) t)→
        ∀t∈Ioo a c,∃B∈L,∃q:ℝ,B.holds (cadTuplePoint y ![a,c,l,r,q])∧
          |g y t-q| ≤ ((pConst.eval D:ℕ):ℝ)*markerDistance l r t * |deriv (g y) t|:= by sorry
end

section
open Set Polynomial
open scoped Classical InnerProductSpace
theorem actual_lemma_6_1_fixed_dim_full (m n b:ℕ):
    ∃C:ℝ,0< C∧∀{E:ℕ}
    (V:Set (Ambient m))(S:Ambient m→Set ℝ)(X:ℕ→Ambient m→ℝ→Ambient n)
    (A:ℕ→SAExpr ((m+1)+n))
    (hAS:∀j,(A j).size≤ E)(hAD:∀j,(A j).degree≤ E)
    (hA:∀j,∀y:Ambient m,∀t:ℝ,∀v:Ambient n,
      (A j).holds (concatAmbient (cadTuplePoint y ![t]) v)↔y∈V∧t∈S y∧v=X j y t),
    ∃G:SAExpr (MarkerLinearDim m n (b+1)),
      ∃L:Finset (SAExpr (FarWitnessDim m n b)),
      L.card+1≤(cadMarkerFullBudgetPoly m n b).eval E∧
      G.size≤(cadMarkerFullBudgetPoly m n b).eval E∧G.degree≤(cadMarkerFullBudgetPoly m n b).eval E∧
      (∀B∈L,cadVectorFiberGraph (n:=m+2) (m:=Fintype.card (FarWitnessSlots n b)) B∧
        B.size≤(cadMarkerFullBudgetPoly m n b).eval E∧B.degree≤(cadMarkerFullBudgetPoly m n b).eval E∧
        (cadFarCoefficientFormula B (A 0)).size≤(cadMarkerFullBudgetPoly m n b).eval E∧
        (cadFarCoefficientFormula B (A 0)).degree≤(cadMarkerFullBudgetPoly m n b).eval E)∧
      ∀y∈V,∀{a c:ℝ}(D:FiberChainData n a c)(hac:a< c)(hb:D.b=b)
        (hDom:Ioo a c⊆S y)(hX:∀j≤ D.b,∀t∈Ioo a c,X j y t=D.X j t)
        {K:ℝ}(hK:1≤ K)(dw:ℕ→ℝ→ℝ)
        (hwDer:∀j< D.b,∀x∈Ioo a c,HasDerivAt (D.w j) (dw j x) x)
        (hRel:∀j< D.b,∀x∈Ioo a c,|dw j x/D.w j x|≤ K/markerDistance a c x),
        ∀t∈Ioo a c,∀e∈Icc a c,0< |e-t| → |e-t|≤ markerDistance a c t→
          (∃w:MarkerLinearSlots n (b+1)→ℝ,
            G.holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint w))∧
            (∀u:MarkerLinearSlots n (b+1)→ℝ,G.holds (concatAmbient (cadTuplePoint y ![t,e]) (namedPoint u))→u=w)∧
            (∀j:Fin (b+1),markerReadU w j=X j.val y e)∧
            D.X 0 t=∑j:Fin (b+1),markerReadA w j • markerReadU w j∧
            ∀ξ:Ambient n,markerMonotone D t e ξ→∀j:Fin (b+1),
              |markerReadA w j*⟪ξ,markerReadU w j⟫_ℝ|≤ markerFullConstant (m:=m) (n:=n) (b:=b) (E:=E) C K*|⟪ξ,D.X 0 t⟫_ℝ|)∨
          (∃B∈L,∃w:FarWitnessSlots n b→ℝ,
            B.holds (concatAmbient (cadTuplePoint y ![a,c]) (namedPoint w))∧
            ∃v:FarCoefficientSlots n b→ℝ,
              (cadFarCoefficientFormula B (A 0)).holds (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint v))∧
              (∀u:FarCoefficientSlots n b→ℝ,(cadFarCoefficientFormula B (A 0)).holds
                (concatAmbient (cadTuplePoint y ![a,c,t]) (namedPoint u))→u=v)∧
              farCoeffOld v=w∧markerReadU (farCoeffLinear v)=farBasisRead w (Fin.last b)∧
              D.X 0 t=∑j:Fin (b+1),markerReadA (farCoeffLinear v) j • markerReadU (farCoeffLinear v) j∧
              ∀ξ:Ambient n,markerMonotone D t e ξ→∀j:Fin (b+1),
                |markerReadA (farCoeffLinear v) j*⟪ξ,markerReadU (farCoeffLinear v) j⟫_ℝ|≤
                  markerFullConstant (m:=m) (n:=n) (b:=b) (E:=E) C K*|⟪ξ,D.X 0 t⟫_ℝ|):= by sorry
end

end
end R604
