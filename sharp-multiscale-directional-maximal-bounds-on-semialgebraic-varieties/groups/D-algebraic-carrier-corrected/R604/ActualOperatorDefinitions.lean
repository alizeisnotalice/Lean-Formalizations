module
public import R604.PublicPaperVocabulary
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

-- Source declaration relocated unchanged to PublicPaperVocabulary: lineAverage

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

-- Source declaration relocated unchanged to PublicPaperVocabulary: groupAverage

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

-- Source declaration relocated unchanged to PublicPaperVocabulary: PlaneMatrix

-- Source declaration relocated unchanged to PublicPaperVocabulary: IsPlaneProjection

-- Source declaration relocated unchanged to PublicPaperVocabulary: flattenPlane

-- Source declaration relocated unchanged to PublicPaperVocabulary: PlaneCarrier

-- Source declaration relocated unchanged to PublicPaperVocabulary: planeRange

-- Source declaration relocated unchanged to PublicPaperVocabulary: planeAverage

-- Source declaration relocated unchanged to PublicPaperVocabulary: planeMaximal

-- Source declaration relocated unchanged to PublicPaperVocabulary: MaxOperator

-- Source declaration relocated unchanged to PublicPaperVocabulary: strongOperatorNorm

def weakOneSeminorm {n:ℕ} (g:Ambient n→ℝ≥0∞):ℝ≥0∞ :=
  ⨆ a:ℝ, ⨆ (_:0<a), ENNReal.ofReal a * volume {x:Ambient n|ENNReal.ofReal a<g x}

def weakOneOperatorNorm {n:ℕ} (M:MaxOperator n):ℝ≥0∞ :=
  ⨆ f:Ambient n→ℂ, ⨆ (_:MemLp f 1 volume),
    ⨆ (_:eLpNorm f 1 volume≠0), weakOneSeminorm (M f) / eLpNorm f 1 volume

-- Source declaration relocated unchanged to PublicPaperVocabulary: worstSubsetNorm

def worstSubsetWeakOne {n:ℕ} {α:Type*} (Z:Set α) (N:ℕ)
    (build:Finset α→MaxOperator n):ℝ≥0∞ :=
  ⨆ E:Finset α, ⨆ (_:(E:Set α)⊆Z), ⨆ (_:E.card≤N), weakOneOperatorNorm (build E)

end
end R604
