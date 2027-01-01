module
public import R604.PublicPaperVocabulary
public import R604.ActualGroupNorm
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section
namespace R604
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal InnerProductSpace FourierTransform
noncomputable section

-- Source declaration relocated unchanged to PublicPaperVocabulary: AmbientL2

def frequencyRestriction (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):AmbientL2 n:=
  ((Lp.memLp f).indicator hS.nullMeasurableSet).toLp (S.indicator (f:Ambient n→ℂ))

theorem frequencyRestriction_ae (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    (frequencyRestriction n S hS f :Ambient n→ℂ)=ᵐ[volume] S.indicator (f:Ambient n→ℂ):=
  MemLp.coeFn_toLp _

theorem frequencyRestriction_add (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f g:AmbientL2 n):
    frequencyRestriction n S hS (f+g)=frequencyRestriction n S hS f+frequencyRestriction n S hS g:=by
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (f+g),frequencyRestriction_ae n S hS f,frequencyRestriction_ae n S hS g,
    Lp.coeFn_add f g,Lp.coeFn_add (frequencyRestriction n S hS f) (frequencyRestriction n S hS g)] with x h hF hG hA hB
  rw [h,hB,Pi.add_apply,hF,hG]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx,indicator_of_mem hx];exact hA
  · simp [hx]

theorem frequencyRestriction_smul (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (c:ℂ) (f:AmbientL2 n):
    frequencyRestriction n S hS (c • f)=c • frequencyRestriction n S hS f:=by
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (c • f),frequencyRestriction_ae n S hS f,
    Lp.coeFn_smul c f,Lp.coeFn_smul c (frequencyRestriction n S hS f)] with x h hF hA hB
  rw [h,hB,Pi.smul_apply,hF]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx];exact hA
  · simp [hx]

theorem frequencyRestriction_idempotent (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    frequencyRestriction n S hS (frequencyRestriction n S hS f)=frequencyRestriction n S hS f:=by
  apply Lp.ext
  filter_upwards [frequencyRestriction_ae n S hS (frequencyRestriction n S hS f),frequencyRestriction_ae n S hS f] with x h hF
  rw [h,hF]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx]
    exact hF
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

theorem frequencyRestriction_selfAdjoint (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f g:AmbientL2 n):
    ⟪frequencyRestriction n S hS f,g⟫_ℂ=⟪f,frequencyRestriction n S hS g⟫_ℂ:=by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frequencyRestriction_ae n S hS f,frequencyRestriction_ae n S hS g] with x hF hG
  rw [hF,hG]
  by_cases hx:x∈S
  · rw [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx,inner_zero_left,inner_zero_right]

/-- The actual orthogonal Fourier restriction on a measurable frequency
set, conjugated by the genuine unitary Plancherel transform. -/
def actualFrequencyProjection (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) :
    AmbientL2 n→ₗ[ℂ] AmbientL2 n where
  toFun f:= (Lp.fourierTransformₗᵢ (Ambient n) ℂ).symm (frequencyRestriction n S hS ((Lp.fourierTransformₗᵢ (Ambient n) ℂ) f))
  map_add' f g:=by rw [map_add,frequencyRestriction_add,map_add]
  map_smul' c f:=by rw [map_smul,frequencyRestriction_smul,map_smul];rfl

theorem actualFrequencyProjection_fourier (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    𝓕 (actualFrequencyProjection n S hS f)=frequencyRestriction n S hS (𝓕 f):=by
  change (Lp.fourierTransformₗᵢ (Ambient n) ℂ) ((Lp.fourierTransformₗᵢ (Ambient n) ℂ).symm _) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

theorem actualFrequencyProjection_idempotent (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    actualFrequencyProjection n S hS (actualFrequencyProjection n S hS f)=actualFrequencyProjection n S hS f:=by
  apply (Lp.fourierTransformₗᵢ (Ambient n) ℂ).injective
  change 𝓕 (actualFrequencyProjection n S hS (actualFrequencyProjection n S hS f))=𝓕 (actualFrequencyProjection n S hS f)
  rw [actualFrequencyProjection_fourier,actualFrequencyProjection_fourier,frequencyRestriction_idempotent]

theorem actualFrequencyProjection_selfAdjoint (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f g:AmbientL2 n):
    ⟪actualFrequencyProjection n S hS f,g⟫_ℂ=⟪f,actualFrequencyProjection n S hS g⟫_ℂ:=by
  rw [←Lp.inner_fourier_eq (actualFrequencyProjection n S hS f) g,
    ←Lp.inner_fourier_eq f (actualFrequencyProjection n S hS g),
    actualFrequencyProjection_fourier,actualFrequencyProjection_fourier]
  exact frequencyRestriction_selfAdjoint n S hS (𝓕 f) (𝓕 g)

theorem ambientL2_square (n:ℕ) (f:AmbientL2 n):
    ENNReal.ofReal ‖f‖^2=∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume:=by
  rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f),eLpNorm_two_power (Lp.memLp f).aestronglyMeasurable,
    ←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
  norm_num

theorem projection_square_integral (n:ℕ) (S:Set (Ambient n)) (hS:MeasurableSet S) (f:AmbientL2 n):
    ENNReal.ofReal ‖actualFrequencyProjection n S hS f‖^2=
      ∫⁻x in S,ENNReal.ofReal (‖(𝓕 f:AmbientL2 n) x‖^2) ∂volume:=by
  rw [←Lp.norm_fourier_eq (actualFrequencyProjection n S hS f),actualFrequencyProjection_fourier,ambientL2_square,
    ←lintegral_indicator hS]
  apply lintegral_congr_ae
  filter_upwards [frequencyRestriction_ae n S hS (𝓕 f)] with x hx
  rw [hx]
  by_cases h:x∈S
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h,norm_zero];norm_num

end
end R604
