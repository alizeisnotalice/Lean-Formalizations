module
public import R587.PublicPaperVocabulary
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Complex
open scoped ENNReal
instance circleProbability_isProbability: IsProbabilityMeasure circleProbability:=by
  constructor
  unfold circleProbability
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply Circle.exp.continuous.measurable MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,←ENNReal.ofReal_mul (by positivity)]
  rw [inv_mul_cancel₀ (show 2*Real.pi≠0 by positivity),ENNReal.ofReal_one]

end R587
