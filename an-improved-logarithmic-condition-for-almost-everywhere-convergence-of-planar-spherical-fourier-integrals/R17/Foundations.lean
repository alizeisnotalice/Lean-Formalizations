module

public import R136.ActualBV
public import R136.ActualMaximal
public import R136.ActualWeakAperture
public import R136.BVTranslation
public import R136.BVStrongApproximation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

@[expose] public section
namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
abbrev X := R136.BVSpace
end
end R17

