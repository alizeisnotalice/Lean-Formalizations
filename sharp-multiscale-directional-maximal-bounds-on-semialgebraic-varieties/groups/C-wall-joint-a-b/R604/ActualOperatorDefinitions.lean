module
public import R604.ActualProjectiveDefinitions
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Complex.Basic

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
  ⨆ v∈V, ⨆ R:ℝ, ⨆ (_:0<R), ENNReal.ofReal (lineAverage v R f x)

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
  ⨆ z∈E, ⨆ r:Fin s→ℝ, ⨆ (_:∀i:Fin s,0<r i),
    ENNReal.ofReal (groupAverage (V z) r f x)

def groupGraphPoint {a n s:ℕ} (V:Ambient a→Fin s→Ambient n)
    (z:Ambient a):Ambient (a+s*n) :=
  WithLp.toLp 2 (Fin.addCases (fun i=>z i)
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
  WithLp.toLp 2 (fun j=>P (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

def PlaneCarrier {n:ℕ} (d k D:ℕ) (Z:Set (PlaneMatrix n)):Prop :=
  (∀P∈Z,IsPlaneProjection d P) ∧ SemialgebraicComplexity D (flattenPlane '' Z) ∧
    realDimensionEq (flattenPlane '' Z) k

def planeRange {n:ℕ} (P:PlaneMatrix n):Set (Ambient n) :=
  {x | ∀i:Fin n, (P.mulVec (fun j=>x j)) i=x i}

/-- Actual normalized Euclidean Hausdorff measure (Mathlib μHE[d],
not the unnormalized diameter gauge μH[d]). -/
def planeAverage {n:ℕ} (d:ℕ) (P:PlaneMatrix n) (R:ℝ)
    (f:Ambient n→ℂ) (x:Ambient n):ℝ :=
  (R^d)⁻¹ * ∫ h in planeRange P ∩ Metric.ball (0:Ambient n) R,
    ‖f (x-h)‖ ∂Measure.euclideanHausdorffMeasure d

def planeMaximal {n:ℕ} (d:ℕ) (planes:Finset (PlaneMatrix n))
    (f:Ambient n→ℂ) (x:Ambient n):ℝ≥0∞ :=
  ⨆ P∈planes, ⨆ R:ℝ, ⨆ (_:0<R), ENNReal.ofReal (planeAverage d P R f x)

abbrev MaxOperator (n:ℕ) := (Ambient n→ℂ) → Ambient n→ℝ≥0∞

/-- Actual operator seminorm: all nonzero input functions with genuine
finite Lp norm, not just a discrete or finite Fourier family. -/
def strongOperatorNorm {n:ℕ} (p:ℝ≥0∞) (M:MaxOperator n):ℝ≥0∞ :=
  ⨆ f:Ambient n→ℂ, ⨆ (_:MemLp f p volume),
    ⨆ (_:eLpNorm f p volume ≠ 0), eLpNorm (M f) p volume / eLpNorm f p volume

def weakOneSeminorm {n:ℕ} (g:Ambient n→ℝ≥0∞):ℝ≥0∞ :=
  ⨆ a:ℝ, ⨆ (_:0<a), ENNReal.ofReal a * volume {x:Ambient n|ENNReal.ofReal a<g x}

def weakOneOperatorNorm {n:ℕ} (M:MaxOperator n):ℝ≥0∞ :=
  ⨆ f:Ambient n→ℂ, ⨆ (_:MemLp f 1 volume),
    ⨆ (_:eLpNorm f 1 volume≠0), weakOneSeminorm (M f) / eLpNorm f 1 volume

/-- Worst finite subset, cardinality at most N, never restricted to
separated sets or to sets of exactly N points. -/
def worstSubsetNorm {n:ℕ} {α:Type*} (Z:Set α) (N:ℕ)
    (build:Finset α→MaxOperator n) (p:ℝ≥0∞):ℝ≥0∞ :=
  ⨆ E:Finset α, ⨆ (_:(E:Set α)⊆Z), ⨆ (_:E.card≤N), strongOperatorNorm p (build E)

def worstSubsetWeakOne {n:ℕ} {α:Type*} (Z:Set α) (N:ℕ)
    (build:Finset α→MaxOperator n):ℝ≥0∞ :=
  ⨆ E:Finset α, ⨆ (_:(E:Set α)⊆Z), ⨆ (_:E.card≤N), weakOneOperatorNorm (build E)

end
end R604
