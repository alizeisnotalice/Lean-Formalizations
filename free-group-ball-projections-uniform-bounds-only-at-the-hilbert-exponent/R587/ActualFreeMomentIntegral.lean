module
public import R587.PublicPaperVocabulary
public import R587.ActualFreeResolventDerivative
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder ENNReal Topology

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.freeMoment is defined in the literal public mathematical vocabulary.

def freeMomentConstant (a:ℝ):ℝ:=(∫ t in Ioi 0,Real.rpowIntegrand₀₁ a t 1)⁻¹

theorem freeMomentConstant_pos {a:ℝ}(ha:a∈Ioo 0 1):0<freeMomentConstant a:=
  inv_pos.mpr (Real.integral_rpowIntegrand₀₁_one_pos ha)

theorem freeMoment_spectral (τ:RealTracialState A){D:A}(hD:0≤D){a:ℝ}(ha:0≤a):
    freeMoment τ D a=∫ x:spectrum ℝ D,(x:ℝ)^a ∂tracialSpectralMeasure τ D hD.isSelfAdjoint:=
  (tracialSpectral_integral τ D hD.isSelfAdjoint _ (Real.continuous_rpow_const ha).continuousOn).symm

/-- Actual scalar spectral Fubini for the fractional moment and the
reciprocally parametrized resolvent. The constant is the proven
positive beta integral normalization; its numerical value is not
needed in the variance asymptotics. -/
theorem freeMoment_integral (τ:RealTracialState A){D:A}(hD:0≤D){a:ℝ}(ha:a∈Ioo 0 1):
    IntegrableOn (fun t:ℝ=>t^(a-1)*freeResolventDeficit τ D t) (Ioi 0) ∧
    freeMoment τ D a=freeMomentConstant a*∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t:=by
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  let F:spectrum ℝ D×ℝ→ℝ:=fun z=>Real.rpowIntegrand₀₁ a z.2 z.1
  have hX:∀x:spectrum ℝ D,0≤(x:ℝ):=fun x=>spectrum_nonneg_of_nonneg hD x.property
  have hB:∀x:spectrum ℝ D,(x:ℝ)≤‖D‖:=fun x=>(le_abs_self _).trans (by
    simpa [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem x.property)
  have hf:Measurable F:=by
    unfold F Real.rpowIntegrand₀₁
    fun_prop
  have hM:Measurable (fun z:spectrum ℝ D×ℝ=>Real.rpowIntegrand₀₁ a z.2 ‖D‖):=by
    unfold Real.rpowIntegrand₀₁
    fun_prop
  have hMaj:Integrable (fun z:spectrum ℝ D×ℝ=>Real.rpowIntegrand₀₁ a z.2 ‖D‖) (μ.prod ν):=by
    have H:Integrable (fun t:ℝ=>Real.rpowIntegrand₀₁ a t ‖D‖) ν:=
      Real.integrableOn_rpowIntegrand₀₁_Ioi ha (norm_nonneg _)
    have I:Integrable (fun _x:spectrum ℝ D=>(1:ℝ)) μ:=integrable_const _
    simpa only [one_mul] using I.mul_prod H
  have hbound:∀ᵐ z ∂μ.prod ν,‖F z‖≤‖Real.rpowIntegrand₀₁ a z.2 ‖D‖‖:=by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hf.norm hM.norm)]
    refine ae_of_all _ (fun x=>?_)
    change ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioi 0),_
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ (fun t ht=>?_)
    have htp:0<t:=ht
    unfold F
    rw [Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (Real.rpowIntegrand₀₁_nonneg ha.1 htp.le (hX x)),
      abs_of_nonneg (Real.rpowIntegrand₀₁_nonneg ha.1 htp.le (norm_nonneg _))]
    exact Real.rpowIntegrand₀₁_monotoneOn ha htp.le (hX x) (norm_nonneg _) (hB x)
  have hInt:Integrable F (μ.prod ν):=hMaj.mono hf.aestronglyMeasurable hbound
  have hFubini: (∫ x,∫ t,F (x,t) ∂ν ∂μ)=(∫ t,∫ x,F (x,t) ∂μ ∂ν):=
    (integral_prod _ hInt).symm.trans (integral_prod_symm _ hInt)
  have hEq:∀t∈Ioi (0:ℝ),(∫ x,F (x,t) ∂μ)=t^(a-1)*freeResolventDeficit τ D t:=by
    intro t ht
    unfold F
    rw [freeResolventDeficit_integral τ hD ht,←integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun x=>by
      change Real.rpowIntegrand₀₁ a t x=t^(a-1)*((x:ℝ)/(t+x))
      rw [Real.rpowIntegrand₀₁_eq_pow_div ha (le_of_lt ht) (hX x)]
      ring)
  have hOuter:Integrable (fun t=>∫ x,F (x,t) ∂μ) ν:=hInt.integral_prod_right
  have heqAE:(fun t=>∫ x,F (x,t) ∂μ)=ᵐ[ν] (fun t=>t^(a-1)*freeResolventDeficit τ D t):=by
    change ∀ᵐ t ∂(volume:Measure ℝ).restrict (Ioi 0),_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ hEq
  refine ⟨hOuter.congr heqAE,?_⟩
  rw [freeMoment_spectral τ hD ha.1.le]
  have he:∀x:spectrum ℝ D,(x:ℝ)^a=freeMomentConstant a*∫t,F (x,t) ∂ν:=fun x=>
    Real.rpow_eq_const_mul_integral ha (hX x)
  simp_rw [he]
  rw [integral_const_mul,hFubini,integral_congr_ae heqAE]

end R587
