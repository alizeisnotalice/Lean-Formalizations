module
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem shortInterior_holder_three {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    {F G H:Ω→ℝ≥0∞}(hF:Measurable F)(hG:Measurable G)(hH:Measurable H)
    {a b c:ℝ}(ha:0≤a)(hb:0≤b)(hc:0≤c)(hab:0<a+b)(hs:a+b+c=1):
    (∫⁻x,F x^a*G x^b*H x^c ∂μ)≤
      (∫⁻x,F x ∂μ)^a*(∫⁻x,G x ∂μ)^b*(∫⁻x,H x ∂μ)^c:=by
  let V:=fun x=>F x^(a/(a+b))*G x^(b/(a+b))
  have hV:Measurable V:=(hF.pow_const _).mul (hG.pow_const _)
  have hAb:0≤a+b:=hab.le
  have h1:=ENNReal.lintegral_mul_norm_pow_le (μ:=μ) hV.aemeasurable hH.aemeasurable hAb hc hs
  have hE:∀x,V x^(a+b)=F x^a*G x^b:=by
    intro x
    unfold V
    rw [ENNReal.mul_rpow_of_nonneg _ _ hAb,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
      div_mul_cancel₀ _ hab.ne',div_mul_cancel₀ _ hab.ne']
  change (∫⁻x,V x^(a+b)*H x^c ∂μ)≤_ at h1
  simp_rw [hE] at h1
  have h2:=ENNReal.lintegral_mul_norm_pow_le (μ:=μ) hF.aemeasurable hG.aemeasurable
    (show 0≤a/(a+b) by positivity) (show 0≤b/(a+b) by positivity)
    (show a/(a+b)+b/(a+b)=1 by rw [←add_div,div_self hab.ne'])
  change (∫⁻x,V x ∂μ)≤_ at h2
  refine h1.trans ?_
  have hh:=ENNReal.rpow_le_rpow h2 hAb
  rw [ENNReal.mul_rpow_of_nonneg _ _ hAb,←ENNReal.rpow_mul,←ENNReal.rpow_mul,
    div_mul_cancel₀ _ hab.ne',div_mul_cancel₀ _ hab.ne'] at hh
  gcongr

end
end R532
