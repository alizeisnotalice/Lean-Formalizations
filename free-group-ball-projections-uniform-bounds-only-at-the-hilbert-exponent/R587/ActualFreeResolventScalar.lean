module
public import R587.ActualFreeResolventTrace
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter
open scoped CStarAlgebra ComplexOrder ENNReal Topology

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def freeResolventDeficit (τ:RealTracialState A)(D:A)(t:ℝ):ℝ:=1-τ (freeResolvent D t⁻¹)

theorem freeResolventDeficit_integral (τ:RealTracialState A){D:A}(hD:0≤D){t:ℝ}(ht:0<t):
    freeResolventDeficit τ D t=
      ∫ x:spectrum ℝ D,(x:ℝ)/(t+x) ∂tracialSpectralMeasure τ D hD.isSelfAdjoint:=by
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  have hC:ContinuousOn (fun x:ℝ=>(1+t⁻¹*x)⁻¹) (spectrum ℝ D):=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun x hx=>(by positivity [spectrum_nonneg_of_nonneg hD hx]:0<1+t⁻¹*x).ne'))
  unfold freeResolventDeficit
  rw [freeResolvent_cfc hD (inv_nonneg.mpr ht.le),←tracialSpectral_integral τ D hD.isSelfAdjoint _ hC]
  have hI:Integrable (fun x:spectrum ℝ D=>(1+t⁻¹*(x:ℝ))⁻¹) μ:=
    (continuousOn_iff_continuous_domRestrict.mp hC).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change 1-(∫ x:spectrum ℝ D,(1+t⁻¹*(x:ℝ))⁻¹ ∂μ)=_
  calc
    _=(∫ _x:spectrum ℝ D,(1:ℝ) ∂μ)-(∫ x:spectrum ℝ D,(1+t⁻¹*(x:ℝ))⁻¹ ∂μ):=by simp
    _=(∫ x:spectrum ℝ D,1-(1+t⁻¹*(x:ℝ))⁻¹ ∂μ):=(integral_sub (integrable_const _) hI).symm
    _=_:=?_
  apply integral_congr_ae
  exact ae_of_all _ (fun x=>by
    have hx:0≤(x:ℝ):=spectrum_nonneg_of_nonneg hD x.property
    have hden:0<t+(x:ℝ):=by linarith
    field_simp [ht.ne',hden.ne']
    <;> ring)

theorem freeResolventDeficit_value (τ:RealTracialState A){D:A}(hD:0≤D){t:ℝ}(ht:0<t):
    freeResolventDeficit τ D t=τ (t⁻¹•(D*freeResolvent D t⁻¹)):=by
  have hR:=freeResolvent_mul_cancel hD (inv_nonneg.mpr ht.le)
  have hEq:t⁻¹•(D*freeResolvent D t⁻¹)=1-freeResolvent D t⁻¹:=by
    rw [←smul_mul_assoc]
    have H:=hR.2
    rw [add_mul,one_mul] at H
    exact eq_sub_of_add_eq' H
  rw [hEq,τ.map_sub,τ.normalized,freeResolventDeficit]

theorem freeResolventDeficit_bounds (τ:RealTracialState A){D:A}(hD:0≤D)(hm:τ D=1)
    {t:ℝ}(ht:0<t):
    0≤freeResolventDeficit τ D t ∧ freeResolventDeficit τ D t≤1 ∧ freeResolventDeficit τ D t≤t⁻¹:=by
  let μ:=tracialSpectralMeasure τ D hD.isSelfAdjoint
  have hX:Continuous (fun x:spectrum ℝ D=>(x:ℝ)):=continuous_subtype_val
  have hC:Continuous (fun x:spectrum ℝ D=>(x:ℝ)/(t+x)):=hX.div (continuous_const.add hX)
    (fun x=>(by positivity [spectrum_nonneg_of_nonneg hD x.property]:0<t+(x:ℝ)).ne')
  have hInt:Integrable (fun x:spectrum ℝ D=>(x:ℝ)/(t+x)) μ:=hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hXInt:Integrable (fun x:spectrum ℝ D=>(x:ℝ)) μ:=hX.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean:(∫ x:spectrum ℝ D,(x:ℝ) ∂μ)=1:=by
    have H:=tracialSpectral_integral τ D hD.isSelfAdjoint (fun x:ℝ=>x) continuous_id.continuousOn
    rw [cfc_id' ℝ D hD.isSelfAdjoint,hm] at H
    exact H
  rw [freeResolventDeficit_integral τ hD ht]
  refine ⟨integral_nonneg (fun x=>div_nonneg (spectrum_nonneg_of_nonneg hD x.property) (by linarith [spectrum_nonneg_of_nonneg hD x.property])),?_,?_⟩
  · have H:=integral_mono hInt (integrable_const (1:ℝ)) (fun x=>
      (div_le_iff₀ (by linarith [spectrum_nonneg_of_nonneg hD x.property])).mpr (by linarith))
    simpa using H
  · have H:=integral_mono hInt (hXInt.div_const t) (fun x=>
      div_le_div_of_nonneg_left (spectrum_nonneg_of_nonneg hD x.property) ht
        (by linarith [spectrum_nonneg_of_nonneg hD x.property]))
    rw [integral_div,hmean,one_div] at H
    exact H

/-- The literal integrand for the derivative of the resolvent deficit,
after the harmless reciprocal change of the positive variable. -/
theorem freeResolventDeficit_derivative_value (τ:RealTracialState A){D:A}(hD:0≤D)
    {t:ℝ}(ht:0<t):
    τ (t⁻¹•(D*(freeResolvent D t⁻¹)^2))=
      t*(∫ x:spectrum ℝ D,(x:ℝ)/(t+x)^2 ∂tracialSpectralMeasure τ D hD.isSelfAdjoint):=by
  have hC:ContinuousOn (fun x:ℝ=>(1+t⁻¹*x)⁻¹) (spectrum ℝ D):=
    ((continuous_const.add (continuous_const.mul continuous_id)).continuousOn.inv₀
      (fun x hx=>(by positivity [spectrum_nonneg_of_nonneg hD hx]:0<1+t⁻¹*x).ne'))
  rw [freeResolvent_cfc hD (inv_nonneg.mpr ht.le),←cfc_pow _ 2 D]
  have hProd:D*cfc (fun x:ℝ=>((1+t⁻¹*x)⁻¹)^2) D=
      cfc (fun x:ℝ=>x*((1+t⁻¹*x)⁻¹)^2) D:=by
    rw [cfc_mul (fun x:ℝ=>x) (fun x:ℝ=>((1+t⁻¹*x)⁻¹)^2) D continuous_id.continuousOn (hC.pow 2),
      cfc_id' ℝ D hD.isSelfAdjoint]
  rw [hProd]
  rw [←cfc_smul t⁻¹ _ D]
  have hc:ContinuousOn (fun x:ℝ=>t*(x/(t+x)^2)) (spectrum ℝ D):=
    continuousOn_const.mul (continuous_id.continuousOn.div
      ((continuous_const.add continuous_id).continuousOn.pow 2)
      (fun x hx=>pow_ne_zero 2 (by linarith [spectrum_nonneg_of_nonneg hD hx])))
  have hEq:cfc (fun x:ℝ=>t⁻¹ • (x*((1+t⁻¹*x)⁻¹)^2)) D=cfc (fun x:ℝ=>t*(x/(t+x)^2)) D:=by
    apply cfc_congr
    intro x hx
    have hden:0<t+x:=by linarith [spectrum_nonneg_of_nonneg hD hx]
    change t⁻¹*(x*((1+t⁻¹*x)⁻¹)^2)=_
    field_simp [ht.ne',hden.ne']
    <;> ring
  rw [hEq,←tracialSpectral_integral τ D hD.isSelfAdjoint _ hc,integral_const_mul]

end R587
