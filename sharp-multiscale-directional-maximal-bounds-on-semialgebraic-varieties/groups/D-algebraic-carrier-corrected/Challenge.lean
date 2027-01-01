module
public import Mathlib.LinearAlgebra.Matrix.Rank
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
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.Analysis.Polynomial.Sturm
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Set.Card.Arithmetic
public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Algebra.MvPolynomial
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

def realDimensionEq {n:ℕ} (S:Set (Ambient n)) (k:ℕ):Prop :=
  hasCoordinateInterior S k ∧ realDimensionLE S k

/-- Exact cardinal scale from the original paper for N≥1, including
the constant and logarithmic dimensions without any artificial cutoff. -/
def directionalPhi (k N:ℕ):ℝ :=
  if k=0 then 1 else if k=1 then Real.log (2+(N:ℝ))
  else (N:ℝ)^(((k:ℝ)-1)/(2*(k:ℝ)))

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

abbrev PlaneMatrix (n:ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Real Grassmannian represented by its actual orthogonal projection
matrices, precisely rank d, symmetric and idempotent. -/
def IsPlaneProjection {n:ℕ} (d:ℕ) (P:PlaneMatrix n):Prop :=
  P.transpose=P ∧ P*P=P ∧ P.rank=d

def flattenPlane {n:ℕ} (P:PlaneMatrix n):Ambient (n*n) :=
  WithLp.toLp 2 (fun j=> P (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

def PlaneCarrier {n:ℕ} (d k D:ℕ) (Z:Set (PlaneMatrix n)):Prop :=
  (∀P∈Z,IsPlaneProjection d P) ∧ SemialgebraicComplexity D (flattenPlane '' Z) ∧
    realDimensionEq (flattenPlane '' Z) k

def planeRange {n:ℕ} (P:PlaneMatrix n):Set (Ambient n) :=
  {x | ∀i:Fin n, (P.mulVec (fun j=> x j)) i=x i}

/-- Actual normalized Euclidean Hausdorff measure (Mathlib μHE[d],
not the unnormalized diameter gauge μH[d]). -/
def planeAverage {n:ℕ} (d:ℕ) (P:PlaneMatrix n) (R:ℝ)
    (f:Ambient n→ℂ) (x:Ambient n):ℝ :=
  (R^d)⁻¹ * ∫ h in planeRange P ∩ Metric.ball (0:Ambient n) R,
    ‖f (x-h)‖ ∂Measure.euclideanHausdorffMeasure d

def planeMaximal {n:ℕ} (d:ℕ) (planes:Finset (PlaneMatrix n))
    (f:Ambient n→ℂ) (x:Ambient n):ℝ≥0∞ :=
  ⨆ P∈planes, ⨆ R:ℝ, ⨆ (_:0< R), ENNReal.ofReal (planeAverage d P R f x)

abbrev MaxOperator (n:ℕ) := (Ambient n→ℂ) → Ambient n→ℝ≥0∞

/-- Actual operator seminorm: all nonzero input functions with genuine
finite Lp norm, not just a discrete or finite Fourier family. -/
def strongOperatorNorm {n:ℕ} (p:ℝ≥0∞) (M:MaxOperator n):ℝ≥0∞ :=
  ⨆ f:Ambient n→ℂ, ⨆ (_:MemLp f p volume),
    ⨆ (_:eLpNorm f p volume ≠ 0), eLpNorm (M f) p volume / eLpNorm f p volume

/-- Worst finite subset, cardinality at most N, never restricted to
separated sets or to sets of exactly N points. -/
def worstSubsetNorm {n:ℕ} {α:Type*} (Z:Set α) (N:ℕ)
    (build:Finset α→MaxOperator n) (p:ℝ≥0∞):ℝ≥0∞ :=
  ⨆ E:Finset α, ⨆ (_:(E:Set α)⊆Z), ⨆ (_:E.card≤ N), strongOperatorNorm p (build E)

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

-- Vocabulary from R604.ActualPlaneGraphChart
@[expose] public section
namespace R604
open Set Matrix MeasureTheory
open scoped Classical InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000
/-- A genuine graph chart whose selected coordinates are the
identity. The uniform entry bound is from the maximal-minor
construction, not a condition-number assumption. -/
def ActualPlaneGraphChart {n d:ℕ}(P:PlaneMatrix n)(e:Fin d↪Fin n)
    (J:Matrix (Fin n) (Fin d) ℝ):Prop:=
  P*J=J∧J.submatrix e id=1∧∀i j,|J i j|≤1

end
end R604

-- Vocabulary from R604.ActualPlaneSlopeParam
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def actualSlopeCube (k:ℕ):Set (Ambient k):={z|∀i:Fin k,|z i|<1}

def actualSlopeMatrix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)(z:Ambient k):
    Matrix (Fin n) (Fin d) ℝ:=
  fun i j=> if i=e j then 1 else if h:∃l:Fin k,s l=(j,i) then z (Classical.choose h) else 0

end
end R604

-- Vocabulary from R604.ActualPlaneSlopeCarrierGraph
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def actualPlaneSlopeCarrier {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):Set (PlaneMatrix n):=
  {P | ∃z∈actualSlopeCube k,IsPlaneProjection d P∧ActualPlaneGraphChart P e (actualSlopeMatrix e s z)}

end
end R604

-- Vocabulary from R604.ActualPlaneSlopeSlots
@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
theorem paperPlanePivotBound (a c:ℕ):a+1≤a+(1+c):=Nat.add_le_add_left (Nat.le_add_right 1 c) a
theorem paperPlaneFreeRowBound (a c:ℕ)(i:Fin c):a+1+i.val<a+(1+c):=by
  rw [←Nat.add_assoc]
  exact Nat.add_lt_add_left i.isLt (a+1)
def actualPlanePivot (a c:ℕ):Fin (a+1)↪Fin (a+(1+c)):=Fin.castLEEmb (paperPlanePivotBound a c)

def actualPlaneFreeRow (a c:ℕ):Fin c↪Fin (a+(1+c)):=⟨fun i=>⟨a+1+i.val,paperPlaneFreeRowBound a c i⟩,
  fun i j h=> Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

def actualPlaneFreeSlots (a c k:ℕ)(h:k≤(a+1)*c):Fin k↪Fin (a+1)×Fin (a+(1+c)):=
  (Fin.castLEEmb h).trans (finProdFinEquiv.symm.toEmbedding.trans
    ((Fin.revPerm.toEmbedding).prodMap (actualPlaneFreeRow a c)))

end
end R604

-- Vocabulary from R604.ActualPlaneLowerLift
@[expose] public section
namespace R604
open Set Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def actualPlaneSharpCarrier (a c k:ℕ)(h:k≤(a+1)*c):Set (PlaneMatrix (a+(1+c))):=
  actualPlaneSlopeCarrier (actualPlanePivot a c) (actualPlaneFreeSlots a c k h)

end
end R604

-- Vocabulary from R604.HelperPlanePluckerCoordinates
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def actualPlucker {n d:ℕ} (J:Matrix (Fin n) (Fin d) ℝ) (b:Fin d→Fin n):ℝ :=
  (J.submatrix b id).det

end
end R604

-- Vocabulary from R604.HelperPlaneZariskiCone
@[expose] public section
namespace R604
open Set MvPolynomial
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1000000
def actualProjectiveZariskiCone {n:ℕ}(S:Set (Ambient n)):Set (Ambient n):=
  {x|∀(p:MvPolynomial (Fin n) ℝ)(d:ℕ),p.IsHomogeneous d→
    (∀y∈S,saEval p y=0)→saEval p x=0}

end
end R604

-- Vocabulary from R604.HelperPlaneProjectiveSlice
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section
set_option maxHeartbeats 1000000
def actualConeSlice {n:ℕ}(S:Set (Ambient n))(p:Fin n):Set (Ambient n):={x∈S|x p=1}

end
end R604

-- Vocabulary from R604.HelperPlanePluckerCone
@[expose] public section
namespace R604
open Set MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
abbrev pluckerCount (n d:ℕ):ℕ:=Fintype.card (Fin d→Fin n)

def pluckerIndex (n d:ℕ):(Fin d→Fin n)≃Fin (pluckerCount n d):=Fintype.equivFin _

def actualPluckerVector {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ):Ambient (pluckerCount n d):=
  WithLp.toLp 2 (fun q=> actualPlucker J ((pluckerIndex n d).symm q))

def actualSlopePluckerCone {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):Set (Ambient (pluckerCount n d)):=
  {p|∃z∈actualSlopeCube k,∃r:ℝ,p=r•actualPluckerVector (actualSlopeMatrix e s z)}

def actualSlopeProjectiveZariski {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):Set (Ambient (pluckerCount n d)):=
  actualProjectiveZariskiCone (actualSlopePluckerCone e s)

end
end R604

-- Vocabulary from R604.HelperPlanePluckerReconstruction
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
def pluckerChartMatrix {n d:ℕ}(b:Fin d↪Fin n)(q:Ambient (pluckerCount n d)):Matrix (Fin n) (Fin d) ℝ:=
  fun i j=> q (pluckerIndex n d (Function.update b j i))

end
end R604

-- Vocabulary from R604.HelperPlaneZariskiChart
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1100000
def actualPlanePluckerChartCarrier {n d:ℕ}(Z:Set (Ambient (pluckerCount n d)))(b:Fin d↪Fin n):
    Set (PlaneMatrix n):=
  {P|∃q∈actualConeSlice Z (pluckerIndex n d b),
    q=actualPluckerVector (pluckerChartMatrix b q) ∧
    IsPlaneProjection d P ∧ ActualPlaneGraphChart P b (pluckerChartMatrix b q)}

end
end R604

-- Vocabulary from R604.HelperPlaneSharpZariskiCarrier
@[expose] public section
namespace R604
open Set Matrix MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
def actualPlaneSlopeZariskiCarrier {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n):Set (PlaneMatrix n):=
  ⋃ b:Fin d↪Fin n, actualPlanePluckerChartCarrier (actualSlopeProjectiveZariski e s) b

def actualPlaneSharpZariskiCarrier (a c k:ℕ)(h:k≤(a+1)*c):Set (PlaneMatrix (a+(1+c))):=
  actualPlaneSlopeZariskiCarrier (actualPlanePivot a c) (actualPlaneFreeSlots a c k h)

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set Matrix MeasureTheory
open scoped ENNReal
theorem actual_section12_algebraic_sharp_carrier (a c k:ℕ)(h:k≤(a+1)*c):
    ∃D:ℕ,∃C:ℝ≥0∞,0< C∧C≠⊤∧
      PlaneCarrier (a+1) k D (actualPlaneSharpZariskiCarrier a c k h)∧
      actualPlaneSharpCarrier a c k h⊆actualPlaneSharpZariskiCarrier a c k h∧
      ∀N:ℕ,1≤ N→C*ENNReal.ofReal (directionalPhi (min k c) N)≤
        worstSubsetNorm (actualPlaneSharpZariskiCarrier a c k h) N (planeMaximal (a+1)) 2:= by sorry
end

section
open Set Matrix MeasureTheory
open scoped Classical ENNReal
theorem actualPlaneSlopeZariskiCarrier_exact {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)(P:PlaneMatrix n):
    P∈actualPlaneSlopeZariskiCarrier e s↔IsPlaneProjection d P ∧
    ∃b:Fin d↪Fin n,∃J:Matrix (Fin n) (Fin d) ℝ,
      ActualPlaneGraphChart P b J∧ actualPluckerVector J∈actualSlopeProjectiveZariski e s:= by sorry
end

section
open Set Matrix MeasureTheory
open scoped Classical ENNReal
theorem actualPlaneSlopeZariskiCarrier_real_point {n d k:ℕ}(hd:0< d)(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {q:Ambient (pluckerCount n d)}(hq:q∈actualSlopeProjectiveZariski e s)(hq0:q≠0):
    ∃P∈actualPlaneSlopeZariskiCarrier e s,∃ b:Fin d↪Fin n,∃J:Matrix (Fin n) (Fin d) ℝ,
      ActualPlaneGraphChart P b J∧∃r:ℝ,r≠0∧q=r•actualPluckerVector J:= by sorry
end

section
open Set Matrix
open scoped Classical
theorem actualPlucker_zariski_basis_invariant {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {P:PlaneMatrix n}(hP:IsPlaneProjection d P)
    {b c:Fin d↪Fin n}{J K:Matrix (Fin n) (Fin d) ℝ}
    (hJ:ActualPlaneGraphChart P b J)(hK:ActualPlaneGraphChart P c K):
    actualPluckerVector J∈actualSlopeProjectiveZariski e s↔
    actualPluckerVector K∈actualSlopeProjectiveZariski e s:= by sorry
end

section
open Set Matrix
open scoped Classical
theorem actualPlucker_basis_change {n d:ℕ}{P:PlaneMatrix n}(hP:IsPlaneProjection d P)
    {b c:Fin d↪Fin n}{J K:Matrix (Fin n) (Fin d) ℝ}
    (hJ:ActualPlaneGraphChart P b J)(hK:ActualPlaneGraphChart P c K):
    ∃r:ℝ,r≠0∧actualPluckerVector K=r•actualPluckerVector J:= by sorry
end

end
end R604
