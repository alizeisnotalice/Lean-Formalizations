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

/-- Canonical projective representative: divide by the first
greatest-magnitude coordinate, including its sign, so that coordinate
equals one. This encodes each unoriented nonzero line uniquely. -/
def IsProjectiveRep {n:ℕ} (v:Ambient n):Prop :=
  ∃i:Fin n,v i=1 ∧ (∀j:Fin n, |v j|≤1) ∧ (∀j:Fin n,j < i → |v j| < 1)

def ProjectiveCarrier {n:ℕ} (D k:ℕ) (Z:Set (Ambient n)):Prop :=
  Z.Nonempty ∧ (∀v∈Z,IsProjectiveRep v) ∧ SemialgebraicComplexity D Z ∧ realDimensionEq Z k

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

def lineMaximal {n:ℕ} (V:Finset (Ambient n))
    (f:Ambient n→ℂ) (x:Ambient n):ℝ≥0∞ :=
  ⨆ v∈V, ⨆ R:ℝ, ⨆ (_:0< R), ENNReal.ofReal (lineAverage v R f x)

/-- Actual signed, absolutely truncated physical Hilbert integral
with the manuscript's exact normalization and both half-lines. -/
def lineHilbertTruncation {n:ℕ} (v:Ambient n) (ε:ℝ)
    (f:Ambient n→ℂ) (x:Ambient n):ℂ :=
  ∫ t in {t:ℝ | ε < |t|}, ((Real.pi*t:ℝ)⁻¹:ℝ) • f (x - t • v)

def lineHilbertMaximal {n:ℕ} (V:Finset (Ambient n))
    (f:Ambient n→ℂ) (x:Ambient n):ℝ≥0∞ :=
  ⨆ v∈V, ⨆ ε:ℝ, ⨆ (_:0<ε), ENNReal.ofReal ‖lineHilbertTruncation v ε f x‖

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

def weakOneSeminorm {n:ℕ} (g:Ambient n→ℝ≥0∞):ℝ≥0∞ :=
  ⨆ a:ℝ, ⨆ (_:0< a), ENNReal.ofReal a * volume {x:Ambient n|ENNReal.ofReal a< g x}

def weakOneOperatorNorm {n:ℕ} (M:MaxOperator n):ℝ≥0∞ :=
  ⨆ f:Ambient n→ℂ, ⨆ (_:MemLp f 1 volume),
    ⨆ (_:eLpNorm f 1 volume≠0), weakOneSeminorm (M f) / eLpNorm f 1 volume

/-- Worst finite subset, cardinality at most N, never restricted to
separated sets or to sets of exactly N points. -/
def worstSubsetNorm {n:ℕ} {α:Type*} (Z:Set α) (N:ℕ)
    (build:Finset α→MaxOperator n) (p:ℝ≥0∞):ℝ≥0∞ :=
  ⨆ E:Finset α, ⨆ (_:(E:Set α)⊆Z), ⨆ (_:E.card≤ N), strongOperatorNorm p (build E)

def worstSubsetWeakOne {n:ℕ} {α:Type*} (Z:Set α) (N:ℕ)
    (build:Finset α→MaxOperator n):ℝ≥0∞ :=
  ⨆ E:Finset α, ⨆ (_:(E:Set α)⊆Z), ⨆ (_:E.card≤ N), weakOneOperatorNorm (build E)

end
end R604

-- Vocabulary from R604.ActualHLCore
@[expose] public section
namespace R604.HL
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
abbrev X (d:ℕ):=EuclideanSpace ℝ (Fin d)

def unitVolume (d:ℕ):ℝ≥0∞:=volume (ball (0:X d) 1)

end
end R604.HL
end

-- Vocabulary from R604.ActualInterpolationCoefficients
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1000000
def actualInterpPowerConstant (p:ℝ):ℝ:=2*p/(p-1)+4*p/(2-p)

end
end R604

-- Vocabulary from R604.ActualDirectionalInterpolation
@[expose] public section
namespace R604
open Set MeasureTheory Filter
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
def actualPlaneWeakConstant (d:ℕ):ℝ:=(HL.unitVolume d).toReal*3^d

end
end R604

-- Vocabulary from R604.ActualInterpolationRates
@[expose] public section
namespace R604
open Set MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1200000
def actualInterpolationRateConstant (p A B:ℝ):ℝ:=
  (actualInterpPowerConstant p)^(1/p:ℝ)*A^(2/p-1:ℝ)*B^(2-2/p:ℝ)

end
end R604

-- Vocabulary from R604.ActualSection13LogEndpoint
@[expose] public section
namespace R604
open MeasureTheory Set
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
def actualLogInterpolationRate (p:ℝ)(N:ℕ):ℝ:=
  (N:ℝ)^(2/p-1:ℝ)*(Real.log (2+(N:ℝ)))^(2-2/p:ℝ)

end
end R604

@[expose] public section
namespace R604
noncomputable section
section
open Set MeasureTheory
open scoped ENNReal
theorem actual_theorem_1_1 (n:ℕ):
    ∃c:ℝ,∃M:ℕ,0< c∧1≤ M∧∀D k N:ℕ,2≤ D→1≤ N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*directionalPhi k N)≤ worstSubsetNorm Z N lineMaximal 2∧
      worstSubsetNorm Z N lineMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N)∧
      ENNReal.ofReal (c*directionalPhi k N)≤ worstSubsetNorm Z N lineHilbertMaximal 2∧
      worstSubsetNorm Z N lineHilbertMaximal 2≤(M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):= by sorry
end

section
open Set MeasureTheory
open scoped ENNReal
theorem actual_main_strong_below_two (n k:ℕ)(hk:2≤ k){p:ℝ}(hp:1< p)(hp2:p<2):
    ∃c:ℝ,∃L H:ℕ,0< c∧1≤ L∧1≤ H∧∀D N:ℕ,2≤ D→1≤ N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      let R:=((N:ℝ)^((((k:ℝ)+1)/p-1)/k))
      ENNReal.ofReal (c*R)≤ worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p) ∧
      worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 3 ((L:ℝ)*(D:ℝ)^L))*ENNReal.ofReal R ∧
      ENNReal.ofReal (c*R)≤ worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p) ∧
      worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 400000 ((H:ℝ)*(D:ℝ)^H))*ENNReal.ofReal R:= by sorry
end

section
open Set MeasureTheory
open scoped ENNReal
theorem actual_main_weak_linear (n k:ℕ)(hk:0< k):
    ∃c:ℝ,0< c∧∀D N:ℕ,1≤ N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*(N:ℝ))≤ worstSubsetWeakOne Z N lineMaximal∧
      worstSubsetWeakOne Z N lineMaximal≤(N:ℝ≥0∞)*3∧
      ENNReal.ofReal (c*(N:ℝ))≤ worstSubsetWeakOne Z N lineHilbertMaximal∧
      worstSubsetWeakOne Z N lineHilbertMaximal≤(N:ℝ≥0∞)*400000:= by sorry
end

section
open Set MeasureTheory Polynomial
open scoped Classical ENNReal
theorem actual_theorem_1_2 (n:ℕ):
    (∃M:ℕ,1≤ M∧∀d k D N:ℕ,0< d→d< n→2≤ D→1≤ N→∀Z:Set (PlaneMatrix n),
      PlaneCarrier d k D Z→worstSubsetNorm Z N (planeMaximal d) 2≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi (Min.min k (n-d)) N)) ∧
    (∀d k:ℕ,0< d→d< n→k≤ d*(n-d)→∃D:ℕ,∃Z:Set (PlaneMatrix n),∃C:ℝ≥0∞,
      0< C∧C≠⊤∧PlaneCarrier d k D Z∧∀N:ℕ,1≤ N→C*ENNReal.ofReal (directionalPhi (Min.min k (n-d)) N)≤
        worstSubsetNorm Z N (planeMaximal d) 2):= by sorry
end

section
open Set MeasureTheory Polynomial
open scoped Classical ENNReal
theorem actual_theorem_2_1 (a n s k:ℕ):
    ∃M:ℕ,1≤ M∧∀{D N:ℕ},2≤ D→1≤ N→∀{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient (n+1)},
      GroupCarrier D k S V→∀E:Finset (Ambient a),(∀z∈E,z∈S)→E.card≤ N→
      strongOperatorNorm 2 (groupMaximal E V)≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal (directionalPhi k N):= by sorry
end

section
open Set MeasureTheory Polynomial
open scoped Classical ENNReal
theorem actual_proposition_8_2 (a n s:ℕ):
    ∃M:ℕ,1≤ M∧∀{D N:ℕ},2≤ D→1≤ N→∀{S:Set (Ambient a)}{V:Ambient a→Fin s→Ambient (n+1)},
      GroupCarrier D 2 S V→∀E:Finset (Ambient a),(∀z∈E,z∈S)→E.card≤ N→
      strongOperatorNorm 2 (groupMaximal E V)≤
        (M:ℝ≥0∞)*(D:ℝ≥0∞)^M*ENNReal.ofReal ((N:ℝ)^(1/4:ℝ)):= by sorry
end

section
open Set MeasureTheory
open scoped ENNReal
theorem actual_section11_sharp_lower (n:ℕ):
    ∃c:ℝ,0< c∧∀D k N:ℕ,1≤ N→∀Z:Set (Ambient (n+1)),
      ProjectiveCarrier D k Z→
      ENNReal.ofReal (c*directionalPhi k N)≤ worstSubsetNorm Z N lineMaximal 2∧
      ENNReal.ofReal (c*directionalPhi k N)≤ worstSubsetNorm Z N lineHilbertMaximal 2:= by sorry
end

section
open MeasureTheory Set
open scoped ENNReal
theorem actual_plane_strong_p_upper (n:ℕ){p:ℝ}(hp:1< p)(hp2:p<2):
    ∃M:ℕ,1≤ M∧∀d k D N:ℕ,0< d→d< n→2≤ D→1≤ N→2≤ Min.min k (n-d)→∀Z:Set (PlaneMatrix n),PlaneCarrier d k D Z→
      worstSubsetNorm Z N (planeMaximal d) (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p (actualPlaneWeakConstant d) ((M:ℝ)*(D:ℝ)^M))*
          ENNReal.ofReal ((N:ℝ)^((((↑(Min.min k (n-d):ℕ):ℝ)+1)/p-1)/(↑(Min.min k (n-d):ℕ):ℝ))):= by sorry
end

section
open MeasureTheory Set
open scoped ENNReal
theorem actual_plane_weak_upper {n d k D N:ℕ}(hd:0< d){Z:Set (PlaneMatrix n)}(hZ:PlaneCarrier d k D Z):
    worstSubsetWeakOne Z N (planeMaximal d)≤(N:ℝ≥0∞)*(HL.unitVolume d*(3:ℝ≥0∞)^d):= by sorry
end

section
open Set MeasureTheory
open scoped ENNReal
theorem actual_plane_section13_lower (n d k:ℕ)(hd:0< d)(hdn:d< n)(hk:k≤ d*(n-d))
    (hj:0< Min.min k (n-d)) :
    let j:=Min.min k (n-d)
    ∃D:ℕ,∃Z:Set (PlaneMatrix n),PlaneCarrier d k D Z∧
      (∀p:ℝ,0< p→p≤((j:ℝ)+1)→∃C:ℝ≥0∞,0< C∧C≠⊤∧∀N:ℕ,1≤ N→
        C*ENNReal.ofReal ((N:ℝ)^((((j:ℝ)+1)/p-1)/j))≤ worstSubsetNorm Z N (planeMaximal d) (ENNReal.ofReal p)) ∧
      (∃C:ℝ≥0∞,0< C∧C≠⊤∧∀N:ℕ,1≤ N→C*(N:ℝ≥0∞)≤ worstSubsetWeakOne Z N (planeMaximal d)):= by sorry
end

section
open MeasureTheory Set
open scoped ENNReal
theorem actual_line_hilbert_log_interpolation (n:ℕ){p:ℝ}(hp:1< p)(hp2:p<2):
    ∃M:ℕ,1≤ M∧∀D N:ℕ,2≤ D→1≤ N→∀Z:Set (Ambient (n+1)),ProjectiveCarrier D 1 Z→
      worstSubsetNorm Z N lineMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 3 ((M:ℝ)*(D:ℝ)^M))*ENNReal.ofReal (actualLogInterpolationRate p N)∧
      worstSubsetNorm Z N lineHilbertMaximal (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p 400000 ((M:ℝ)*(D:ℝ)^M))*ENNReal.ofReal (actualLogInterpolationRate p N):= by sorry
end

section
open MeasureTheory Set
open scoped ENNReal
theorem actual_plane_log_interpolation (n:ℕ){p:ℝ}(hp:1< p)(hp2:p<2):
    ∃M:ℕ,1≤ M∧∀d k D N:ℕ,0< d→d< n→2≤ D→1≤ N→Min.min k (n-d)=1→∀Z:Set (PlaneMatrix n),PlaneCarrier d k D Z→
      worstSubsetNorm Z N (planeMaximal d) (ENNReal.ofReal p)≤
        ENNReal.ofReal (actualInterpolationRateConstant p (actualPlaneWeakConstant d) ((M:ℝ)*(D:ℝ)^M))*
          ENNReal.ofReal (actualLogInterpolationRate p N):= by sorry
end

end
end R604
