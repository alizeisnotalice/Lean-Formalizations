module
public import R604.ActualCurveComparisonGood

@[expose] public section
namespace R604
open Set MeasureTheory Filter FourierTransform
open scoped ENNReal FourierTransform InnerProductSpace
noncomputable section

theorem actualProjection_nested {n:ℕ} {S T:Set (Ambient n)} (hS:MeasurableSet S) (hT:MeasurableSet T)
    (hST:S⊆T) (f:AmbientL2 n):
    actualFrequencyProjection n S hS (actualFrequencyProjection n T hT f)=actualFrequencyProjection n S hS f:=by
  apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
  change 𝓕 (actualFrequencyProjection n S hS (actualFrequencyProjection n T hT f))=𝓕 (actualFrequencyProjection n S hS f)
  rw [actualFrequencyProjection_fourier,actualFrequencyProjection_fourier,actualFrequencyProjection_fourier]
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (frequencyRestriction n T hT (𝓕 f)),
    frequencyRestriction_ae n S hS (𝓕 f),frequencyRestriction_ae n T hT (𝓕 f)] with ξ h hS' hT'
  rw [h,hS']
  by_cases hx:ξ∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx,hT',indicator_of_mem (hST hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem actualProjection_univ {n:ℕ} (f:AmbientL2 n):
    actualFrequencyProjection n univ MeasurableSet.univ f=f:=by
  apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
  change 𝓕 (actualFrequencyProjection n univ MeasurableSet.univ f)=𝓕 f
  rw [actualFrequencyProjection_fourier]
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n univ MeasurableSet.univ (𝓕 f)] with ξ h
  simpa using h

theorem actualProjection_empty {n:ℕ} (f:AmbientL2 n):
    actualFrequencyProjection n ∅ MeasurableSet.empty f=0:=by
  apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
  change 𝓕 (actualFrequencyProjection n ∅ MeasurableSet.empty f)=𝓕 (0:AmbientL2 n)
  rw [actualFrequencyProjection_fourier]
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n ∅ MeasurableSet.empty (𝓕 f),
    Lp.coeFn_zero ℂ 2 (volume:Measure (Ambient n))] with ξ h h0
  rw [h]
  simp

theorem actualProjection_residual_norm {n:ℕ} (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    ‖f-actualFrequencyProjection n S hS f‖≤‖f‖:=by
  rw [←Lp.norm_fourier_eq (f-actualFrequencyProjection n S hS f),←Lp.norm_fourier_eq f]
  change ‖(Lp.fourierTransformₗᵢ (Ambient n) ℂ) (f-actualFrequencyProjection n S hS f)‖≤‖(𝓕 f:AmbientL2 n)‖
  rw [map_sub]
  change ‖(𝓕 f:AmbientL2 n)-𝓕 (actualFrequencyProjection n S hS f)‖≤_
  rw [actualFrequencyProjection_fourier]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (𝓕 f:AmbientL2 n) (frequencyRestriction n S hS (𝓕 f)),
    frequencyRestriction_ae n S hS (𝓕 f)] with ξ h hS'
  rw [h,Pi.sub_apply,hS']
  by_cases hx:ξ∈S
  · rw [indicator_of_mem hx,sub_self,norm_zero]
    exact norm_nonneg _
  · rw [indicator_of_notMem hx,sub_zero]

theorem actualProjection_nested_residual {n:ℕ} {S T:Set (Ambient n)}
    (hS:MeasurableSet S) (hT:MeasurableSet T) (hST:S⊆T) (f:AmbientL2 n):
    actualFrequencyProjection n S hS (actualFrequencyProjection n T hT f-actualFrequencyProjection n S hS f)=0∧
    ‖actualFrequencyProjection n T hT f-actualFrequencyProjection n S hS f‖≤‖actualFrequencyProjection n T hT f‖:=by
  constructor
  · rw [map_sub,actualProjection_nested hS hT hST,actualFrequencyProjection_idempotent,sub_self]
  · simpa [actualProjection_nested hS hT hST] using actualProjection_residual_norm S hS (actualFrequencyProjection n T hT f)

end
end R604
