module
public import R587.PublicPaperVocabulary
public import Mathlib
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder ENNReal Topology CompactlySupported

-- R587.RealTracialState is defined in the literal public mathematical vocabulary.

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.instCoeFunRealTracialState is defined in the literal public mathematical vocabulary.

theorem RealTracialState.map_add (τ:RealTracialState A)(a b:A):τ (a+b)=τ a+τ b:=_root_.map_add τ.toPositiveLinearMap a b
theorem RealTracialState.map_sub (τ:RealTracialState A)(a b:A):τ (a-b)=τ a-τ b:=_root_.map_sub τ.toPositiveLinearMap a b
theorem RealTracialState.map_smul (τ:RealTracialState A)(c:ℝ)(a:A):τ (c•a)=c*τ a:=_root_.map_smul τ.toPositiveLinearMap c a
theorem RealTracialState.map_zero (τ:RealTracialState A):τ 0=0:=_root_.map_zero τ.toPositiveLinearMap
theorem RealTracialState.monotone (τ:RealTracialState A):Monotone τ:=τ.toPositiveLinearMap.monotone
-- R587.RealTracialState.nonneg is defined in the literal public mathematical vocabulary.

/-- The Riesz–Markov spectral measure of a genuine CFC positive
functional on the compact real spectrum. -/
def tracialSpectralFunctional (τ:RealTracialState A)(a:A)(ha:IsSelfAdjoint a):
    C_c(spectrum ℝ a,ℝ)→ₚ[ℝ]ℝ where
  toFun f:=τ (cfcHom ha f.toContinuousMap)
  map_add' f g:=by change τ (cfcHom ha (f.toContinuousMap+g.toContinuousMap))=_;rw [map_add,τ.map_add] <;> rfl
  map_smul' r f:=by change τ (cfcHom ha (r•f.toContinuousMap))=_;rw [map_smul,τ.map_smul] <;> rfl
  monotone' f g hfg:=τ.monotone (cfcHom_mono ha (fun x=>hfg x))

def tracialSpectralMeasure (τ:RealTracialState A)(a:A)(ha:IsSelfAdjoint a):Measure (spectrum ℝ a):=
  RealRMK.rieszMeasure (tracialSpectralFunctional τ a ha)

instance tracialSpectralMeasure_finite (τ:RealTracialState A)(a:A)(ha:IsSelfAdjoint a):
    IsFiniteMeasure (tracialSpectralMeasure τ a ha):=by
  unfold tracialSpectralMeasure
  infer_instance

def spectrumCompactFunction (a:A)(f:ℝ→ℝ)(hf:ContinuousOn f (spectrum ℝ a)):
    C_c(spectrum ℝ a,ℝ) where
  toFun x:=f x
  continuous_toFun:=continuousOn_iff_continuous_restrict.mp hf
  hasCompactSupport':=HasCompactSupport.of_compactSpace _

theorem tracialSpectral_integral (τ:RealTracialState A)(a:A)(ha:IsSelfAdjoint a)
    (f:ℝ→ℝ)(hf:ContinuousOn f (spectrum ℝ a)):
    (∫ x:spectrum ℝ a,f x ∂tracialSpectralMeasure τ a ha)=τ (cfc f a):=by
  have H:=RealRMK.integral_rieszMeasure (tracialSpectralFunctional τ a ha) (spectrumCompactFunction a f hf)
  change (∫ x:spectrum ℝ a,f x ∂tracialSpectralMeasure τ a ha)=
    τ (cfcHom ha (spectrumCompactFunction a f hf).toContinuousMap) at H
  rw [cfc_apply f a ha hf]
  have he:(spectrumCompactFunction a f hf).toContinuousMap =
      (⟨(spectrum ℝ a).domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩:C(spectrum ℝ a,ℝ)):=by
    ext x
    rfl
  rw [he] at H
  exact H

instance tracialSpectralMeasure_probability (τ:RealTracialState A)(a:A)(ha:IsSelfAdjoint a):
    IsProbabilityMeasure (tracialSpectralMeasure τ a ha):=by
  constructor
  have H:=tracialSpectral_integral τ a ha (fun _=>1) continuousOn_const
  rw [cfc_const_one ℝ a,integral_const,smul_eq_mul,mul_one,τ.normalized] at H
  have H':(tracialSpectralMeasure τ a ha Set.univ).toReal=1:=H
  have H'':=congrArg ENNReal.ofReal H'
  rwa [ENNReal.ofReal_toReal (measure_ne_top _ _),ENNReal.ofReal_one] at H''

theorem tracialSpectral_nonneg (τ:RealTracialState A)(a:A)(ha:0≤a)(x:spectrum ℝ a):0≤(x:ℝ):=
  spectrum_nonneg_of_nonneg ha x.property

end R587
